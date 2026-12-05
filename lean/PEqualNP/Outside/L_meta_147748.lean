import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147748_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def fullMask : Nat := 0xffffffffffffffff

abbrev Masked (mask w : Nat) : Prop := w &&& mask = w

def bsel {α : Type} (c : Bool) (t f : α) : α := Bool.rec f t c

theorem bsel_true {α : Type} (t f : α) : bsel true t f = t := rfl
theorem bsel_false {α : Type} (t f : α) : bsel false t f = f := rfl

theorem beq_false_ne {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h

theorem ne_of_beq_false {a b : Nat} (h : Nat.beq a b = false) : a ≠ b := by
  intro e; subst e; rw [Nat.beq_refl] at h; exact Bool.noConfusion h

theorem masked_zero (mask : Nat) : Masked mask 0 := by
  unfold Masked; simp

theorem masked_self (mask : Nat) : Masked mask mask := by
  unfold Masked; simp

theorem masked_land_right (mask w : Nat) : Masked mask (w &&& mask) := by
  unfold Masked; apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and]

theorem masked_xor {mask a b : Nat} (ha : Masked mask a) (hb : Masked mask b) :
    Masked mask (a ^^^ b) := by
  unfold Masked at ha hb ⊢
  apply Nat.eq_of_testBit_eq; intro i
  have ea := congrArg (fun x => x.testBit i) ha
  have eb := congrArg (fun x => x.testBit i) hb
  simp only [Nat.testBit_and, Nat.testBit_xor] at ea eb ⊢
  cases hm : mask.testBit i <;> simp_all

theorem xor_cancel_left (mask v : Nat) : mask ^^^ (mask ^^^ v) = v := by
  apply Nat.eq_of_testBit_eq; intro i; simp

theorem masked_sub_and {mask cut w : Nat} (sub : mask &&& cut = cut) :
    (w &&& mask) &&& cut = w &&& cut := by
  apply Nat.eq_of_testBit_eq; intro i
  have es := congrArg (fun x => x.testBit i) sub
  simp only [Nat.testBit_and] at es ⊢
  cases hc : cut.testBit i <;> simp_all

theorem masked_sub_xor {mask cut w : Nat} (sub : mask &&& cut = cut) :
    (mask ^^^ w) &&& cut = cut ^^^ (w &&& cut) := by
  apply Nat.eq_of_testBit_eq; intro i
  have es := congrArg (fun x => x.testBit i) sub
  simp only [Nat.testBit_and, Nat.testBit_xor] at es ⊢
  cases hc : cut.testBit i <;> simp_all

def canon (mask w : Nat) : Nat :=
  let v := w &&& mask
  bsel (Nat.beq v 0 || Nat.beq v mask) 0
    (let iv := mask ^^^ v; bsel (Nat.blt v iv) v iv)

theorem canon_zero (mask : Nat) : canon mask 0 = 0 := by
  unfold canon; simp [bsel]

theorem canon_self (mask : Nat) : canon mask mask = 0 := by
  unfold canon; simp [bsel]

theorem canon_land (mask w : Nat) : canon mask (w &&& mask) = canon mask w := by
  unfold canon; dsimp only; rw [masked_land_right mask w]

theorem canon_cases (mask w : Nat) :
    (canon mask w = 0 ∧ (w &&& mask = 0 ∨ w &&& mask = mask)) ∨
    (canon mask w ≠ 0 ∧ (canon mask w = w &&& mask ∨ canon mask w = mask ^^^ (w &&& mask))) := by
  unfold canon; dsimp only
  set v := w &&& mask
  by_cases hv0 : v = 0
  · left; rw [hv0]; simp [bsel]
  · by_cases hvm : v = mask
    · left; rw [hvm]; simp [bsel]
    · right
      rw [beq_false_ne hv0, beq_false_ne hvm]
      simp only [Bool.or_false, bsel_false]
      cases hlt : Nat.blt v (mask ^^^ v)
      · rw [bsel_false]
        refine ⟨?_, Or.inr rfl⟩
        intro hz
        have e := congrArg (fun x => mask ^^^ x) hz
        rw [xor_cancel_left] at e
        exact hvm (by simpa using e)
      · rw [bsel_true]; exact ⟨hv0, Or.inl rfl⟩

theorem canon_masked (mask w : Nat) : Masked mask (canon mask w) := by
  rcases canon_cases mask w with ⟨h0, _⟩ | ⟨_, h1 | h2⟩
  · rw [h0]; exact masked_zero mask
  · rw [h1]; exact masked_land_right mask w
  · rw [h2]; exact masked_xor (masked_self mask) (masked_land_right mask w)

theorem canon_xor_mask (mask w : Nat) : canon mask (mask ^^^ w) = canon mask w := by
  have hsub : (mask ^^^ w) &&& mask = mask ^^^ (w &&& mask) := masked_sub_xor (masked_self mask)
  unfold canon; dsimp only
  rw [hsub]
  generalize hv : w &&& mask = v
  set iv := mask ^^^ v
  have hiv : mask ^^^ iv = v := xor_cancel_left mask v
  rw [hiv]
  by_cases hv0 : v = 0
  · have hivm : iv = mask := by simp [iv, hv0]
    rw [hv0, hivm]; simp [bsel]
  · by_cases hvm : v = mask
    · have hiv0 : iv = 0 := by simp [iv, hvm]
      rw [hvm, hiv0]; simp [bsel]
    · have hiv0 : iv ≠ 0 := by
        intro h; apply hvm
        have e := congrArg (fun x => mask ^^^ x) h
        rw [hiv] at e; simpa using e
      have hivm : iv ≠ mask := by
        intro h; apply hv0
        have e := congrArg (fun x => mask ^^^ x) h
        rw [hiv] at e; simpa using e
      rw [beq_false_ne hv0, beq_false_ne hvm, beq_false_ne hiv0, beq_false_ne hivm]
      simp only [Bool.or_false, bsel_false]
      have hne : v ≠ iv := by
        intro h
        have hm0 : mask = 0 := by
          apply Nat.eq_of_testBit_eq; intro i
          have ei := congrArg (fun x => x.testBit i) h
          simp only [iv, Nat.testBit_xor] at ei
          cases hv' : v.testBit i <;> cases hm' : mask.testBit i <;> simp_all
        have : v = 0 := by rw [← hv, hm0]; simp
        exact hv0 this
      by_cases hlt : v < iv
      · have h1 : Nat.blt v iv = true := Nat.blt_eq.mpr hlt
        have h2 : Nat.blt iv v = false := by cases h : Nat.blt iv v; rfl; have := Nat.blt_eq.mp h; omega
        rw [h1, h2, bsel_true, bsel_false]
      · have hgt : iv < v := by omega
        have h1 : Nat.blt v iv = false := by cases h : Nat.blt v iv; rfl; have := Nat.blt_eq.mp h; omega
        have h2 : Nat.blt iv v = true := Nat.blt_eq.mpr hgt
        rw [h1, h2, bsel_false, bsel_true]

theorem canon_idem (mask w : Nat) : canon mask (canon mask w) = canon mask w := by
  rcases canon_cases mask w with ⟨h0, _⟩ | ⟨_, h1 | h2⟩
  · rw [h0, canon_zero]
  · calc canon mask (canon mask w) = canon mask (w &&& mask) := by rw [h1]
      _ = canon mask w := canon_land mask w
  · calc canon mask (canon mask w) = canon mask (mask ^^^ (w &&& mask)) := by rw [h2]
      _ = canon mask (w &&& mask) := canon_xor_mask mask (w &&& mask)
      _ = canon mask w := canon_land mask w

theorem canon_submask {mask cut w : Nat} (sub : mask &&& cut = cut) (hc : canon mask w ≠ 0) :
    canon cut (canon mask w) = canon cut w := by
  rcases canon_cases mask w with ⟨h0, _⟩ | ⟨_, h1 | h2⟩
  · exact absurd h0 hc
  · rw [h1, ← canon_land cut (w &&& mask), masked_sub_and sub, canon_land]
  · rw [h2, ← canon_land cut (mask ^^^ (w &&& mask)), masked_sub_xor sub, masked_sub_and sub]
    rw [← masked_sub_xor (masked_self cut), canon_land, canon_xor_mask]

theorem canon_submask_zero {mask cut w : Nat} (sub : mask &&& cut = cut) (hc : canon mask w = 0) :
    canon cut w = 0 := by
  rcases canon_cases mask w with ⟨_, h0 | hm⟩ | ⟨hne, _⟩
  · rw [← canon_land cut w, ← masked_sub_and sub, h0]; simp [canon_zero]
  · rw [← canon_land cut w, ← masked_sub_and sub, hm, sub, canon_self]
  · exact absurd hc hne

theorem canon_testBit_eq {mask w p n : Nat} (hp : mask.testBit p = true) (hn : mask.testBit n = true) :
    ((canon mask w).testBit p = (canon mask w).testBit n) ↔ (w.testBit p = w.testBit n) := by
  rcases canon_cases mask w with ⟨h0, h1 | h2⟩ | ⟨_, h1 | h2⟩
  · rw [h0]
    have e1 := congrArg (fun x => x.testBit p) h1
    have e2 := congrArg (fun x => x.testBit n) h1
    simp [Nat.testBit_and, hp, hn] at e1 e2 ⊢; simp [e1, e2]
  · rw [h0]
    have e1 := congrArg (fun x => x.testBit p) h2
    have e2 := congrArg (fun x => x.testBit n) h2
    simp [Nat.testBit_and, hp, hn] at e1 e2 ⊢; simp [e1, e2]
  · rw [h1]; simp [Nat.testBit_and, hp, hn]
  · rw [h2]; simp [Nat.testBit_xor, Nat.testBit_and, hp, hn]

def binOp (mask op a b : Nat) : Nat :=
  bsel (Nat.beq op 0) (canon mask (a &&& b))
    (bsel (Nat.beq op 1) (canon mask (a ||| b))
      (bsel (Nat.beq op 2) (canon mask (a &&& (mask ^^^ b)))
        (canon mask ((mask ^^^ a) &&& b))))

theorem binOp_canon (mask op a b : Nat) : canon mask (binOp mask op a b) = binOp mask op a b := by
  unfold binOp
  cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp only [bsel_true, bsel_false] <;> exact canon_idem mask _

theorem binOp_comm (mask op a b : Nat) (hop : op < 4) :
    ∃ op' < 4, binOp mask op a b = binOp mask op' b a := by
  have hland : a &&& b = b &&& a := by
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and, Bool.and_comm]
  have hlor : a ||| b = b ||| a := by
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_or, Bool.or_comm]
  have h23 : a &&& (mask ^^^ b) = (mask ^^^ b) &&& a := by
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and, Bool.and_comm]
  have h32 : (mask ^^^ a) &&& b = b &&& (mask ^^^ a) := by
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and, Bool.and_comm]
  rcases (show op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 by omega) with rfl | rfl | rfl | rfl
  · exact ⟨0, by omega, by change canon mask (a &&& b) = canon mask (b &&& a); rw [hland]⟩
  · exact ⟨1, by omega, by change canon mask (a ||| b) = canon mask (b ||| a); rw [hlor]⟩
  · exact ⟨3, by omega, by change canon mask (a &&& (mask ^^^ b)) = canon mask ((mask ^^^ b) &&& a); rw [h23]⟩
  · exact ⟨2, by omega, by change canon mask ((mask ^^^ a) &&& b) = canon mask (b &&& (mask ^^^ a)); rw [h32]⟩

theorem binOp_zero_left (mask op b : Nat) : binOp mask op 0 b = 0 ∨ binOp mask op 0 b = canon mask b := by
  unfold binOp
  have hmb : (mask ^^^ 0) &&& b = b &&& mask := by
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and, Bool.and_comm]
  cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp only [bsel_true, bsel_false]
  · right; rw [hmb, canon_land]
  · left; simp [canon_zero]
  · right; simp
  · right; simp
  · left; simp [canon_zero]
  · left; simp [canon_zero]
  · left; simp [canon_zero]
  · left; simp [canon_zero]

theorem binOp_zero_right (mask op a : Nat) : binOp mask op a 0 = 0 ∨ binOp mask op a 0 = canon mask a := by
  unfold binOp
  have hma : a &&& (mask ^^^ 0) = a &&& mask := by simp
  cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp only [bsel_true, bsel_false]
  · left; simp [canon_zero]
  · right; rw [hma, canon_land]
  · right; simp
  · right; simp
  · left; simp [canon_zero]
  · left; simp [canon_zero]
  · left; simp [canon_zero]
  · left; simp [canon_zero]

theorem binOp_self (mask op a : Nat) : binOp mask op a a = 0 ∨ binOp mask op a a = canon mask a := by
  have h2 : canon mask (a &&& (mask ^^^ a)) = 0 := by
    rw [← canon_land]
    have : (a &&& (mask ^^^ a)) &&& mask = 0 := by
      apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
      cases a.testBit i <;> cases mask.testBit i <;> rfl
    rw [this, canon_zero]
  have h3 : canon mask ((mask ^^^ a) &&& a) = 0 := by
    rw [← canon_land]
    have : ((mask ^^^ a) &&& a) &&& mask = 0 := by
      apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
      cases a.testBit i <;> cases mask.testBit i <;> rfl
    rw [this, canon_zero]
  unfold binOp
  cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp only [bsel_true, bsel_false]
  · left; exact h3
  · left; exact h2
  · right; simp
  · right; simp
  · right; simp
  · right; simp
  · right; simp
  · right; simp

theorem deMorgan_or_mask {mask a b : Nat} (ha : Masked mask a) (hb : Masked mask b) :
    mask ^^^ (a &&& b) = (mask ^^^ a) ||| (mask ^^^ b) := by
  unfold Masked at ha hb
  apply Nat.eq_of_testBit_eq; intro i
  have ea := congrArg (fun x => x.testBit i) ha
  have eb := congrArg (fun x => x.testBit i) hb
  simp only [Nat.testBit_and] at ea eb
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor]
  cases hm : mask.testBit i <;> cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> simp_all

theorem canon_and_in_binOp (mask x y : Nat) :
    canon mask (x &&& y) = 0 ∨
    canon mask (x &&& y) = canon mask x ∨
    canon mask (x &&& y) = canon mask y ∨
    ∃ op < 4, canon mask (x &&& y) = binOp mask op (canon mask x) (canon mask y) := by
  have hxy : canon mask (x &&& y) = canon mask ((x &&& mask) &&& (y &&& mask)) := by
    rw [← canon_land mask (x &&& y), ← canon_land mask ((x &&& mask) &&& (y &&& mask))]
    congr 1; apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and]
    cases x.testBit i <;> cases y.testBit i <;> cases mask.testBit i <;> rfl
  rw [hxy]
  have hvxm : Masked mask (x &&& mask) := masked_land_right mask x
  have hvym : Masked mask (y &&& mask) := masked_land_right mask y
  rcases canon_cases mask x with ⟨hx0, hx1 | hx2⟩ | ⟨_, hx1 | hx2⟩
  · left; rw [hx1]; simp [canon_zero]
  · right; right; left; rw [hx2]
    have : mask &&& (y &&& mask) = y &&& mask := by
      apply Nat.eq_of_testBit_eq; intro i
      have e := congrArg (fun t => t.testBit i) hvym
      simp only [Nat.testBit_and] at e ⊢; rw [Bool.and_comm]; exact e
    rw [this, canon_land]
  · rcases canon_cases mask y with ⟨hy0, hy1 | hy2⟩ | ⟨_, hy1 | hy2⟩
    · left; rw [hy1]; simp [canon_zero]
    · right; left; rw [hy2, hvxm, canon_land]
    · right; right; right; refine ⟨0, by omega, ?_⟩
      change canon mask ((x &&& mask) &&& (y &&& mask)) = canon mask (canon mask x &&& canon mask y)
      rw [hx1, hy1]
    · right; right; right; refine ⟨2, by omega, ?_⟩
      change canon mask ((x &&& mask) &&& (y &&& mask)) = canon mask (canon mask x &&& (mask ^^^ canon mask y))
      rw [hx1, hy2, xor_cancel_left]
  · rcases canon_cases mask y with ⟨hy0, hy1 | hy2⟩ | ⟨_, hy1 | hy2⟩
    · left; rw [hy1]; simp [canon_zero]
    · right; left; rw [hy2, hvxm, canon_land]
    · right; right; right; refine ⟨3, by omega, ?_⟩
      change canon mask ((x &&& mask) &&& (y &&& mask)) = canon mask ((mask ^^^ canon mask x) &&& canon mask y)
      rw [hx2, hy1, xor_cancel_left]
    · right; right; right; refine ⟨1, by omega, ?_⟩
      change canon mask ((x &&& mask) &&& (y &&& mask)) = canon mask (canon mask x ||| canon mask y)
      rw [hx2, hy2, ← deMorgan_or_mask hvxm hvym, canon_xor_mask]

theorem canon_or_in_binOp (mask x y : Nat) :
    canon mask (x ||| y) = 0 ∨
    canon mask (x ||| y) = canon mask x ∨
    canon mask (x ||| y) = canon mask y ∨
    ∃ op < 4, canon mask (x ||| y) = binOp mask op (canon mask x) (canon mask y) := by
  have hxy : canon mask (x ||| y) = canon mask ((mask ^^^ x) &&& (mask ^^^ y)) := by
    rw [← canon_xor_mask mask (x ||| y), ← canon_land mask (mask ^^^ (x ||| y))]
    rw [← canon_land mask ((mask ^^^ x) &&& (mask ^^^ y))]
    congr 1; apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor]
    cases mask.testBit i <;> cases x.testBit i <;> cases y.testBit i <;> rfl
  rw [hxy]
  have h := canon_and_in_binOp mask (mask ^^^ x) (mask ^^^ y)
  rwa [canon_xor_mask, canon_xor_mask] at h

theorem canon_sub_binOp {mask cut op a b : Nat} (sub : mask &&& cut = cut) :
    canon cut (binOp mask op a b) = 0 ∨
    canon cut (binOp mask op a b) = canon cut a ∨
    canon cut (binOp mask op a b) = canon cut b ∨
    ∃ op' < 4, canon cut (binOp mask op a b) = binOp cut op' (canon cut a) (canon cut b) := by
  have go (u : Nat) : canon cut (canon mask u) = canon cut u := by
    by_cases h : canon mask u = 0
    · rw [h, canon_zero, (canon_submask_zero sub h).symm]
    · exact canon_submask sub h
  have hmx1 : canon cut ((mask ^^^ a) &&& b) = canon cut ((cut ^^^ a) &&& b) := by
    rw [← canon_land cut ((mask ^^^ a) &&& b), ← canon_land cut ((cut ^^^ a) &&& b)]
    congr 1; apply Nat.eq_of_testBit_eq; intro i
    have es := congrArg (fun t => t.testBit i) sub
    simp only [Nat.testBit_and] at es
    simp only [Nat.testBit_and, Nat.testBit_xor]
    cases hc : cut.testBit i
    · simp
    · simp only [hc, Bool.and_true] at es ⊢; rw [es]
  have hmx2 : canon cut (a &&& (mask ^^^ b)) = canon cut (a &&& (cut ^^^ b)) := by
    rw [← canon_land cut (a &&& (mask ^^^ b)), ← canon_land cut (a &&& (cut ^^^ b))]
    congr 1; apply Nat.eq_of_testBit_eq; intro i
    have es := congrArg (fun t => t.testBit i) sub
    simp only [Nat.testBit_and] at es
    simp only [Nat.testBit_and, Nat.testBit_xor]
    cases hc : cut.testBit i
    · simp
    · simp only [hc, Bool.and_true] at es ⊢; rw [es]
  have hsub_case1 : canon cut ((cut ^^^ a) &&& b) = 0 ∨ canon cut ((cut ^^^ a) &&& b) = canon cut a ∨
      canon cut ((cut ^^^ a) &&& b) = canon cut b ∨
      ∃ op' < 4, canon cut ((cut ^^^ a) &&& b) = binOp cut op' (canon cut a) (canon cut b) := by
    have h := canon_and_in_binOp cut (cut ^^^ a) b
    rwa [canon_xor_mask] at h
  have hsub_case2 : canon cut (a &&& (cut ^^^ b)) = 0 ∨ canon cut (a &&& (cut ^^^ b)) = canon cut a ∨
      canon cut (a &&& (cut ^^^ b)) = canon cut b ∨
      ∃ op' < 4, canon cut (a &&& (cut ^^^ b)) = binOp cut op' (canon cut a) (canon cut b) := by
    have h := canon_and_in_binOp cut a (cut ^^^ b)
    rwa [canon_xor_mask] at h
  have hbin_eq : binOp mask op a b = canon mask (a &&& b) ∨ binOp mask op a b = canon mask (a ||| b) ∨
      binOp mask op a b = canon mask (a &&& (mask ^^^ b)) ∨ binOp mask op a b = canon mask ((mask ^^^ a) &&& b) := by
    unfold binOp
    cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp [bsel]
  rcases hbin_eq with h | h | h | h <;> rw [h, go]
  · exact canon_and_in_binOp cut a b
  · exact canon_or_in_binOp cut a b
  · rw [hmx2]; exact hsub_case2
  · rw [hmx1]; exact hsub_case1

def Avail (bank : List Nat) (w : Nat) : Prop := w = 0 ∨ w ∈ bank

def GateBin (mask : Nat) (bank : List Nat) (v : Nat) : Prop :=
  ∃ a b op, op < 4 ∧ Avail bank a ∧ Avail bank b ∧ v = binOp mask op a b

def BuildsBin (mask : Nat) (bank : List Nat) : List Nat → Prop
  | [] => True
  | v :: vs => GateBin mask bank v ∧ BuildsBin mask (v :: bank) vs

def LowerBin (mask : Nat) (stock : List Nat) (goal m : Nat) : Prop :=
  ∀ vs, BuildsBin mask stock vs → Avail (vs ++ stock) goal → m ≤ vs.length

theorem avail_weaken {b1 b2 : List Nat} (sub : ∀ w ∈ b1, w ∈ b2) {w : Nat} (h : Avail b1 w) :
    Avail b2 w := by
  rcases h with rfl | h
  · exact Or.inl rfl
  · exact Or.inr (sub w h)

theorem gate_weaken {mask : Nat} {b1 b2 : List Nat} (sub : ∀ w ∈ b1, w ∈ b2) {v : Nat}
    (h : GateBin mask b1 v) : GateBin mask b2 v := by
  obtain ⟨a, b, op, hop, ha, hb, hv⟩ := h
  exact ⟨a, b, op, hop, avail_weaken sub ha, avail_weaken sub hb, hv⟩

theorem builds_weaken {mask : Nat} {b1 b2 vs : List Nat} (sub : ∀ w ∈ b1, w ∈ b2)
    (h : BuildsBin mask b1 vs) : BuildsBin mask b2 vs := by
  induction vs generalizing b1 b2 with
  | nil => trivial
  | cons v vs ih =>
    refine ⟨gate_weaken sub h.1, ih ?_ h.2⟩
    intro w hw; rcases List.mem_cons.mp hw with rfl | hw
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (sub w hw)

theorem builds_append {mask : Nat} {roots first second : List Nat}
    (h1 : BuildsBin mask roots first) (h2 : BuildsBin mask (first ++ roots) second) :
    BuildsBin mask roots (first ++ second) := by
  induction first generalizing roots with
  | nil => exact h2
  | cons v vs ih =>
    refine ⟨h1.1, ih h1.2 ?_⟩
    exact builds_weaken (fun w hw => by simp only [List.mem_append, List.mem_cons] at hw ⊢; tauto) h2

def dropIf (drop : Bool) (x : Nat) (S : Finset Nat) : Finset Nat :=
  if drop then S.erase x else S

theorem dropIf_subset (drop : Bool) (x : Nat) (S : Finset Nat) : dropIf drop x S ⊆ S := by
  unfold dropIf; split; exact Finset.erase_subset _ _; exact Finset.Subset.refl _

theorem dropIf_card_le (drop : Bool) (x : Nat) (S : Finset Nat) :
    S.card ≤ (dropIf drop x S).card + 1 := by
  unfold dropIf; split
  · by_cases hx : x ∈ S
    · have := Finset.card_erase_add_one hx; omega
    · rw [Finset.erase_eq_of_notMem hx]; omega
  · omega

inductive LiveBin (mask goal : Nat) : Nat → Finset Nat → Prop
  | done : LiveBin mask goal 0 {goal}
  | step {k : Nat} {S : Finset Nat} {a b op : Nat}
      (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hop : op < 4)
      (hz : binOp mask op a b ≠ 0) (hf : binOp mask op a b ∉ S)
      (keepA keepB : Bool) :
      LiveBin mask goal k (insert (binOp mask op a b) (dropIf (!keepA) a (dropIf (!keepB) b S))) →
      LiveBin mask goal (k + 1) S

theorem liveBin_zero_not_mem {mask goal k : Nat} {S : Finset Nat} (hg : goal ≠ 0)
    (h : LiveBin mask goal k S) : 0 ∉ S := by
  induction h with
  | done => simp [hg.symm]
  | @step k S a b op ha hb hab ha0 hb0 hop hz hf keepA keepB _ ih =>
    intro h0; apply ih
    apply Finset.mem_insert_of_mem
    unfold dropIf
    split
    · apply Finset.mem_erase.mpr; refine ⟨ha0.symm, ?_⟩
      split
      · exact Finset.mem_erase.mpr ⟨hb0.symm, h0⟩
      · exact h0
    · split
      · exact Finset.mem_erase.mpr ⟨hb0.symm, h0⟩
      · exact h0

theorem liveBin_card_le {mask goal k : Nat} {S : Finset Nat} (h : LiveBin mask goal k S) :
    S.card ≤ k + 1 := by
  induction h with
  | done => simp
  | @step k S a b op ha hb hab ha0 hb0 hop hz hf keepA keepB _ ih =>
    set z := binOp mask op a b
    have h1 := dropIf_card_le (!keepB) b S
    have h2 := dropIf_card_le (!keepA) a (dropIf (!keepB) b S)
    have hz' : z ∉ dropIf (!keepA) a (dropIf (!keepB) b S) := fun hm =>
      hf (dropIf_subset _ _ _ (dropIf_subset _ _ _ hm))
    have h3 : (insert z (dropIf (!keepA) a (dropIf (!keepB) b S))).card =
        (dropIf (!keepA) a (dropIf (!keepB) b S)).card + 1 := Finset.card_insert_of_notMem hz'
    omega

theorem extractLiveBin_aux {mask goal : Nat} (hg : goal ≠ 0) :
    ∀ (vs bank : List Nat) (k : Nat) (L : Finset Nat),
      BuildsBin mask bank vs → (∀ w ∈ bank, canon mask w = w) →
      L ⊆ (vs ++ bank).toFinset → LiveBin mask goal k L →
      ∃ k' S, k' ≤ k + vs.length ∧ S ⊆ bank.toFinset ∧ LiveBin mask goal k' S
  | [], bank, k, L, _, _, hsub, hlive => ⟨k, L, by simp, hsub, hlive⟩
  | v :: vs, bank, k, L, hbuild, hcb, hsub, hlive => by
    have hcv : canon mask v = v := by
      obtain ⟨a, b, op, _, _, _, rfl⟩ := hbuild.1; exact binOp_canon mask op a b
    have hcb' : ∀ w ∈ v :: bank, canon mask w = w := by
      intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hcv; exact hcb w hw
    have hsub' : L ⊆ (vs ++ (v :: bank)).toFinset := by
      intro w hw
      have := hsub hw
      simp only [List.toFinset_append, List.toFinset_cons, Finset.mem_union, Finset.mem_insert] at this ⊢
      tauto
    obtain ⟨k1, L1, hk1, hL1sub, hlive1⟩ := extractLiveBin_aux hg vs (v :: bank) k L hbuild.2 hcb' hsub' hlive
    by_cases hv : v ∈ L1 ∧ v ∉ bank
    · obtain ⟨hvL, hvb⟩ := hv
      have hv0 : v ≠ 0 := fun h0 => liveBin_zero_not_mem hg hlive1 (h0 ▸ hvL)
      obtain ⟨a, b, op, hop, haA, hbA, hvEq⟩ := hbuild.1
      have ha0 : a ≠ 0 := by
        intro h0; subst h0
        rcases binOp_zero_left mask op b with h | h
        · exact hv0 (hvEq.trans h)
        · rcases hbA with rfl | hbM
          · rw [canon_zero] at h; exact hv0 (hvEq.trans h)
          · rw [hcb b hbM] at h; exact hvb ((hvEq.trans h) ▸ hbM)
      have hb0 : b ≠ 0 := by
        intro h0; subst h0
        rcases binOp_zero_right mask op a with h | h
        · exact hv0 (hvEq.trans h)
        · rcases haA with rfl | haM
          · rw [canon_zero] at h; exact hv0 (hvEq.trans h)
          · rw [hcb a haM] at h; exact hvb ((hvEq.trans h) ▸ haM)
      have haM : a ∈ bank := haA.resolve_left ha0
      have hbM : b ∈ bank := hbA.resolve_left hb0
      have hab : a ≠ b := by
        intro h; subst h
        rcases binOp_self mask op a with h0 | ha'
        · exact hv0 (hvEq.trans h0)
        · rw [hcb a haM] at ha'; exact hvb ((hvEq.trans ha') ▸ haM)
      set R := L1.erase v
      set S := insert a (insert b R)
      have hSsub : S ⊆ bank.toFinset := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact List.mem_toFinset.mpr haM
        · rcases Finset.mem_insert.mp hw with rfl | hw
          · exact List.mem_toFinset.mpr hbM
          · have h1 := hL1sub (Finset.mem_of_mem_erase hw)
            simp only [List.toFinset_cons, Finset.mem_insert] at h1
            exact h1.resolve_left (Finset.ne_of_mem_erase hw)
      have hvNotS : v ∉ S := by
        intro hm
        rcases Finset.mem_insert.mp hm with rfl | hm
        · exact hvb haM
        · rcases Finset.mem_insert.mp hm with rfl | hm
          · exact hvb hbM
          · exact (Finset.notMem_erase v L1) hm
      have hL1eq : insert v (dropIf (!(decide (a ∈ R))) a (dropIf (!(decide (b ∈ R))) b S)) = L1 := by
        ext w
        by_cases haR : a ∈ R <;> by_cases hbR : b ∈ R
        · simp only [haR, hbR, decide_true, Bool.not_true, Bool.false_eq_true, dropIf, ite_false, S, R, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | rfl | rfl | ⟨_, hw⟩); exact hvL; exact (Finset.mem_erase.mp haR).2; exact (Finset.mem_erase.mp hbR).2; exact hw
          · intro hw; by_cases h : w = v; exact Or.inl h; exact Or.inr (Or.inr (Or.inr ⟨h, hw⟩))
        · simp only [haR, hbR, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, dropIf, ite_true, ite_false, S, R, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | ⟨hwb, rfl | rfl | ⟨_, hw⟩⟩); exact hvL; exact (Finset.mem_erase.mp haR).2; exact absurd rfl hwb; exact hw
          · intro hw; by_cases h : w = v; exact Or.inl h
            refine Or.inr ⟨?_, Or.inr (Or.inr ⟨h, hw⟩)⟩
            intro hwb; subst hwb; exact hbR (Finset.mem_erase.mpr ⟨h, hw⟩)
        · simp only [haR, hbR, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, dropIf, ite_true, ite_false, S, R, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | ⟨hwa, rfl | rfl | ⟨_, hw⟩⟩); exact hvL; exact absurd rfl hwa; exact (Finset.mem_erase.mp hbR).2; exact hw
          · intro hw; by_cases h : w = v; exact Or.inl h
            refine Or.inr ⟨?_, Or.inr (Or.inr ⟨h, hw⟩)⟩
            intro hwa; subst hwa; exact haR (Finset.mem_erase.mpr ⟨h, hw⟩)
        · simp only [haR, hbR, decide_false, Bool.not_false, dropIf, ite_true, S, R, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | ⟨hwa, hwb, rfl | rfl | ⟨_, hw⟩⟩); exact hvL; exact absurd rfl hwa; exact absurd rfl hwb; exact hw
          · intro hw; by_cases h : w = v; exact Or.inl h
            refine Or.inr ⟨?_, ?_, Or.inr (Or.inr ⟨h, hw⟩)⟩
            · intro hwa; subst hwa; exact haR (Finset.mem_erase.mpr ⟨h, hw⟩)
            · intro hwb; subst hwb; exact hbR (Finset.mem_erase.mpr ⟨h, hw⟩)
      refine ⟨k1 + 1, S, by simp only [List.length_cons]; omega, hSsub, ?_⟩
      apply LiveBin.step (a := a) (b := b) (op := op)
        (Finset.mem_insert_self a _) (Finset.mem_insert_of_mem (Finset.mem_insert_self b _))
        hab ha0 hb0 hop (hvEq ▸ hv0) (hvEq ▸ hvNotS) (decide (a ∈ R)) (decide (b ∈ R))
      rw [← hvEq, hL1eq]; exact hlive1
    · refine ⟨k1, L1, by simp only [List.length_cons]; omega, ?_, hlive1⟩
      intro w hw
      have h1 := hL1sub hw
      simp only [List.toFinset_cons, Finset.mem_insert] at h1
      rcases h1 with rfl | h1
      · have hvb : w ∈ bank := by by_contra hnb; exact hv ⟨hw, hnb⟩
        exact List.mem_toFinset.mpr hvb
      · exact h1

theorem extractLiveBin {mask goal : Nat} {stock vs : List Nat}
    (hg : goal ≠ 0) (hcs : ∀ w ∈ stock, canon mask w = w)
    (hbuild : BuildsBin mask stock vs) (hhit : Avail (vs ++ stock) goal) :
    ∃ k S, k ≤ vs.length ∧ S ⊆ stock.toFinset ∧ LiveBin mask goal k S := by
  have hmem : goal ∈ vs ++ stock := hhit.resolve_left hg
  have hsub : ({goal} : Finset Nat) ⊆ (vs ++ stock).toFinset := by
    intro w hw; rw [Finset.mem_singleton.mp hw]; exact List.mem_toFinset.mpr hmem
  obtain ⟨k, S, hk, hS, hL⟩ := extractLiveBin_aux hg vs stock 0 {goal} hbuild hcs hsub LiveBin.done
  exact ⟨k, S, by omega, hS, hL⟩

theorem liveBin_agrees {mask goal k p n : Nat} {S : Finset Nat}
    (hp : mask.testBit p = true) (hn : mask.testBit n = true)
    (h : LiveBin mask goal k S) (hag : ∀ w ∈ S, w.testBit p = w.testBit n) :
    goal.testBit p = goal.testBit n := by
  induction h with
  | done => exact hag goal (Finset.mem_singleton_self goal)
  | @step k S a b op ha hb hab ha0 hb0 hop hz hf keepA keepB _ ih =>
    apply ih; intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · have ea := hag a ha
      have eb := hag b hb
      unfold binOp
      cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp only [bsel_true, bsel_false]
      all_goals rw [canon_testBit_eq hp hn]
      all_goals simp [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, hp, hn, ea, eb]
    · exact hag w (dropIf_subset _ _ _ (dropIf_subset _ _ _ hw))

def forceW {α : Type} (w : Nat) (k : Nat → α) : α :=
  Nat.rec (k 0) (fun m _ => k (m + 1)) w

theorem forceW_eq {α : Type} (w : Nat) (k : Nat → α) : forceW w k = k w := by
  cases w <;> rfl

def forceWs (ws : List Nat) (k : List Nat → Bool) : Bool :=
  (List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k [])
    (fun w _ next k => forceW w (fun v => next (fun rest => k (v :: rest)))) ws) k

theorem forceWs_eq (ws : List Nat) (k : List Nat → Bool) : forceWs ws k = k ws := by
  induction ws generalizing k with
  | nil => rfl
  | cons w ws ih =>
    change forceW w (fun v => forceWs ws (fun rest => k (v :: rest))) = _
    rw [forceW_eq, ih]

def dagPart (ws : List Nat) : Nat → Nat → Bool :=
  List.rec
    (fun p n => Nat.beq p 0 || Nat.beq n 0)
    (fun w _ rest p n =>
      (Nat.beq p 0 || Nat.beq n 0) ||
        forceW (p &&& w) (fun up =>
          forceW (n &&& w) (fun down =>
            rest up down &&
              forceW (p ^^^ up) (fun offP =>
                forceW (n ^^^ down) (rest offP))))) ws

theorem offBits {v w i : Nat} (h : (v ^^^ (v &&& w)).testBit i = true) :
    v.testBit i = true ∧ w.testBit i = false := by
  rw [Nat.testBit_xor, Nat.testBit_and] at h
  cases hv : v.testBit i <;> cases hw : w.testBit i <;> simp [hv, hw] at h ⊢

theorem dagPart_sound {ws : List Nat} {pos neg : Nat} (fail : dagPart ws pos neg = false) :
    ∃ p n, pos.testBit p = true ∧ neg.testBit n = true ∧ ∀ w ∈ ws, w.testBit p = w.testBit n := by
  have nonempty {w : Nat} (hn : w ≠ 0) : ∃ j, w.testBit j = true := by
    by_contra! all; apply hn; apply Nat.eq_of_testBit_eq; intro i; simp [all i]
  induction ws generalizing pos neg with
  | nil =>
    change (Nat.beq pos 0 || Nat.beq neg 0) = false at fail
    simp only [Bool.or_eq_false_iff] at fail
    obtain ⟨p, hp⟩ := nonempty (ne_of_beq_false fail.1)
    obtain ⟨n, hn⟩ := nonempty (ne_of_beq_false fail.2)
    exact ⟨p, n, hp, hn, by simp⟩
  | cons w ws ih =>
    change ((Nat.beq pos 0 || Nat.beq neg 0) ||
      forceW (pos &&& w) (fun up =>
        forceW (neg &&& w) (fun down =>
          dagPart ws up down &&
            forceW (pos ^^^ up) (fun offP =>
              forceW (neg ^^^ down) (dagPart ws offP))))) = false at fail
    simp only [forceW_eq, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at fail
    rcases fail.2 with on | off
    · obtain ⟨p, n, hp, hn, ag⟩ := ih on
      rw [Nat.testBit_and, Bool.and_eq_true] at hp hn
      refine ⟨p, n, hp.1, hn.1, fun a ha => ?_⟩
      rcases List.mem_cons.mp ha with rfl | ha
      · rw [hp.2, hn.2]
      · exact ag a ha
    · obtain ⟨p, n, hp, hn, ag⟩ := ih off
      have hp' := offBits hp
      have hn' := offBits hn
      refine ⟨p, n, hp'.1, hn'.1, fun a ha => ?_⟩
      rcases List.mem_cons.mp ha with rfl | ha
      · rw [hp'.2, hn'.2]
      · exact ag a ha

theorem dagPart_live {mask goal k : Nat} {ws : List Nat}
    (hgm : Masked mask goal) (hlive : LiveBin mask goal k ws.toFinset) :
    dagPart ws goal (mask ^^^ goal) = true := by
  by_contra hf
  have hfalse : dagPart ws goal (mask ^^^ goal) = false := by
    cases h : dagPart ws goal (mask ^^^ goal) <;> simp_all
  obtain ⟨p, n, hp, hn, ag⟩ := dagPart_sound hfalse
  have hpm : mask.testBit p = true := by
    have e := congrArg (fun x => x.testBit p) hgm
    simp only [Nat.testBit_and, hp, Bool.true_and] at e; exact e
  have hnm : mask.testBit n = true ∧ goal.testBit n = false := by
    rw [Nat.testBit_xor] at hn
    have imp : goal.testBit n = true → mask.testBit n = true := by
      intro hg
      have e := congrArg (fun x => x.testBit n) hgm
      simp only [Nat.testBit_and, hg, Bool.true_and] at e; exact e
    cases hm : mask.testBit n <;> cases hg : goal.testBit n <;> simp_all
  have eq := liveBin_agrees hpm hnm.1 hlive (fun w hw => ag w (List.mem_toFinset.mp hw))
  rw [hp, hnm.2] at eq; exact Bool.noConfusion eq

def flatSet (cut : Nat) (S : Finset Nat) : Finset Nat :=
  S.filter (fun w => Nat.beq (canon cut w) 0)

theorem flatSet_insert_notMem {cut w : Nat} {S : Finset Nat} (hw : w ∉ S) :
    (flatSet cut (insert w S)).card =
      if canon cut w = 0 then (flatSet cut S).card + 1 else (flatSet cut S).card := by
  unfold flatSet
  rw [Finset.filter_insert]
  by_cases hc : canon cut w = 0
  · simp only [hc, Nat.beq_refl, ite_true]
    exact Finset.card_insert_of_notMem (fun h => hw (Finset.mem_filter.mp h).1)
  · simp only [beq_false_ne hc, Bool.false_eq_true, ite_false, hc]

theorem flatSet_erase {cut w : Nat} {S : Finset Nat} :
    (flatSet cut S).card ≤ (flatSet cut (S.erase w)).card + (if canon cut w = 0 then 1 else 0) := by
  unfold flatSet
  rw [Finset.filter_erase]
  by_cases hm : w ∈ S.filter (fun x => Nat.beq (canon cut x) 0)
  · have hcw : canon cut w = 0 := Nat.eq_of_beq_eq_true (Finset.mem_filter.mp hm).2
    have hcard := Finset.card_erase_add_one hm
    simp only [hcw, ite_true]; omega
  · rw [Finset.erase_eq_of_notMem hm]; omega

theorem maskedBuildBin {mask cut goal k : Nat} {S : Finset Nat}
    (sub : mask &&& cut = cut) (hgnf : canon cut goal ≠ 0)
    (h : LiveBin mask goal k S) :
    ∀ (bank : List Nat), (∀ w ∈ S, Avail bank (canon cut w)) →
      ∃ vs, vs.length + (flatSet cut S).card ≤ k ∧ BuildsBin cut bank vs ∧
        Avail (vs ++ bank) (canon cut goal) := by
  induction h with
  | done =>
    intro bank hsup
    have hfl : (flatSet cut {goal}).card = 0 := by
      unfold flatSet
      simp [hgnf]
    exact ⟨[], by simp [hfl], trivial, hsup goal (Finset.mem_singleton_self goal)⟩
  | @step k S a b op ha hb hab ha0 hb0 hop hz hf keepA keepB tail ih =>
    intro bank hsup
    set z := binOp mask op a b
    set S1 := dropIf (!keepB) b S
    set S2 := dropIf (!keepA) a S1
    set S' := insert z S2
    have hS2sub : S2 ⊆ S := Finset.Subset.trans (dropIf_subset _ _ _) (dropIf_subset _ _ _)
    have hzNotS2 : z ∉ S2 := fun hm => hf (hS2sub hm)
    have hfl1 : (flatSet cut S).card ≤ (flatSet cut S1).card + (if canon cut b = 0 then 1 else 0) := by
      unfold S1 dropIf; split; exact flatSet_erase; omega
    have hfl2 : (flatSet cut S1).card ≤ (flatSet cut S2).card + (if canon cut a = 0 then 1 else 0) := by
      unfold S2 dropIf; split; exact flatSet_erase; omega
    have hfl3 : (flatSet cut S').card =
        if canon cut z = 0 then (flatSet cut S2).card + 1 else (flatSet cut S2).card :=
      flatSet_insert_notMem hzNotS2
    have hcz : canon cut z = 0 ∨ canon cut z = canon cut a ∨ canon cut z = canon cut b ∨
        ∃ op' < 4, canon cut z = binOp cut op' (canon cut a) (canon cut b) :=
      canon_sub_binOp sub
    by_cases hfa : canon cut a = 0
    · by_cases hfb : canon cut b = 0
      · have hfz : canon cut z = 0 := by
          rcases hcz with h | h | h | ⟨op', _, h⟩
          · exact h
          · exact h.trans hfa
          · exact h.trans hfb
          · rw [hfa, hfb] at h
            rcases binOp_zero_left cut op' 0 with h0 | h0
            · exact h.trans h0
            · exact h.trans (h0.trans (canon_zero cut))
        have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw
          · exact Or.inl hfz
          · exact hsup w (hS2sub hw)
        obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
        simp only [hfa, hfb, hfz, ite_true] at hfl1 hfl2 hfl3
        exact ⟨vs, by omega, hbd, hhit⟩
      · have hfz : canon cut z = 0 ∨ canon cut z = canon cut b := by
          rcases hcz with h | h | h | ⟨op', _, h⟩
          · exact Or.inl h
          · exact Or.inl (h.trans hfa)
          · exact Or.inr h
          · rw [hfa] at h
            rcases binOp_zero_left cut op' (canon cut b) with h0 | h0
            · exact Or.inl (h.trans h0)
            · exact Or.inr (h.trans (h0.trans (canon_idem cut b)))
        have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw
          · rcases hfz with h0 | hb'
            · exact Or.inl h0
            · rw [hb']; exact hsup b hb
          · exact hsup w (hS2sub hw)
        obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
        simp only [hfa, hfb, ite_true, ite_false] at hfl1 hfl2
        have : (flatSet cut S2).card ≤ (flatSet cut S').card := by split at hfl3 <;> omega
        exact ⟨vs, by omega, hbd, hhit⟩
    · by_cases hfb : canon cut b = 0
      · have hfz : canon cut z = 0 ∨ canon cut z = canon cut a := by
          rcases hcz with h | h | h | ⟨op', _, h⟩
          · exact Or.inl h
          · exact Or.inr h
          · exact Or.inl (h.trans hfb)
          · rw [hfb] at h
            rcases binOp_zero_right cut op' (canon cut a) with h0 | h0
            · exact Or.inl (h.trans h0)
            · exact Or.inr (h.trans (h0.trans (canon_idem cut a)))
        have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw
          · rcases hfz with h0 | ha'
            · exact Or.inl h0
            · rw [ha']; exact hsup a ha
          · exact hsup w (hS2sub hw)
        obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
        simp only [hfa, hfb, ite_true, ite_false] at hfl1 hfl2
        have : (flatSet cut S2).card ≤ (flatSet cut S').card := by split at hfl3 <;> omega
        exact ⟨vs, by omega, hbd, hhit⟩
      · simp only [hfa, hfb, ite_false] at hfl1 hfl2
        have hfl_le : (flatSet cut S).card ≤ (flatSet cut S').card := by split at hfl3 <;> omega
        rcases hcz with h0 | ha' | hb' | ⟨op', hop', hbin⟩
        · have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
            · exact Or.inl h0
            · exact hsup w (hS2sub hw)
          obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
          exact ⟨vs, by omega, hbd, hhit⟩
        · have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
            · rw [ha']; exact hsup a ha
            · exact hsup w (hS2sub hw)
          obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
          exact ⟨vs, by omega, hbd, hhit⟩
        · have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
            · rw [hb']; exact hsup b hb
            · exact hsup w (hS2sub hw)
          obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
          exact ⟨vs, by omega, hbd, hhit⟩
        · set cz := canon cut z
          have hgate : GateBin cut bank cz := ⟨canon cut a, canon cut b, op', hop', hsup a ha, hsup b hb, hbin⟩
          have hsup' : ∀ w ∈ S', Avail (cz :: bank) (canon cut w) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
            · exact Or.inr List.mem_cons_self
            · exact avail_weaken (fun u hu => List.mem_cons_of_mem _ hu) (hsup w (hS2sub hw))
          obtain ⟨vs, hlen, hbd, hhit⟩ := ih (cz :: bank) hsup'
          refine ⟨cz :: vs, by simp only [List.length_cons]; omega, ⟨hgate, hbd⟩, ?_⟩
          exact avail_weaken (fun u hu => by simp only [List.mem_append, List.mem_cons] at hu ⊢; tauto) hhit

def flatCount (cut : Nat) (ws : List Nat) : Nat :=
  List.rec 0 (fun w _ cnt => bsel (Nat.beq (canon cut w) 0) (cnt + 1) cnt) ws

theorem flatCount_card (cut : Nat) {ws : List Nat} (nd : ws.Nodup) :
    flatCount cut ws = (flatSet cut ws.toFinset).card := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have hnd := List.nodup_cons.mp nd
    have fresh : w ∉ ws.toFinset := by simpa using hnd.1
    change bsel (Nat.beq (canon cut w) 0) (flatCount cut ws + 1) (flatCount cut ws) = _
    rw [List.toFinset_cons, flatSet_insert_notMem fresh, ih hnd.2]
    by_cases hc : canon cut w = 0
    · simp [hc, bsel]
    · rw [beq_false_ne hc, bsel_false]; simp [hc]

def availB (bank : List Nat) (w : Nat) : Bool :=
  Nat.beq w 0 || bank.contains w

theorem availB_spec {bank : List Nat} {w : Nat} : availB bank w = true ↔ Avail bank w := by
  unfold availB Avail; simp [Nat.beq_eq]

def recipeGateBin (cut : Nat) (bank : List Nat) (vc ac bc : Nat) : Bool :=
  availB bank ac && availB bank bc &&
    (Nat.beq vc (binOp cut 0 ac bc) || Nat.beq vc (binOp cut 1 ac bc) ||
     Nat.beq vc (binOp cut 2 ac bc) || Nat.beq vc (binOp cut 3 ac bc))

theorem recipeGateBin_spec {cut : Nat} {bank : List Nat} {vc ac bc : Nat}
    (h : recipeGateBin cut bank vc ac bc = true) : GateBin cut bank vc := by
  unfold recipeGateBin at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, availB_spec] at h
  obtain ⟨⟨ha, hb⟩, ((h0 | h1) | h2) | h3⟩ := h
  · exact ⟨ac, bc, 0, by omega, ha, hb, h0⟩
  · exact ⟨ac, bc, 1, by omega, ha, hb, h1⟩
  · exact ⟨ac, bc, 2, by omega, ha, hb, h2⟩
  · exact ⟨ac, bc, 3, by omega, ha, hb, h3⟩

def addUniq (w : Nat) (l : List Nat) : List Nat :=
  if l.contains w then l else w :: l

def recipeStart (cut : Nat) (stock ws : List Nat) : List Nat :=
  List.rec [] (fun w _ acc =>
    let v := canon cut w
    if availB stock v then acc else addUniq v acc) ws

def recipeClose (cut : Nat) (stock : List Nat) (hist : List (Nat × Nat × Nat)) (needed : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun acc => acc)
    (fun (w, a, b) _ next acc =>
      let v := canon cut w
      if acc.contains v then
        let va := canon cut a
        let vb := canon cut b
        let acc1 := if availB stock va then acc else addUniq va acc
        let acc2 := if availB stock vb then acc1 else addUniq vb acc1
        next acc2
      else next acc) hist needed

def replayRec (cut : Nat) (needed : List Nat) (hist : List (Nat × Nat × Nat)) (bank : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun _ => [])
    (fun (w, a, b) _ next bank =>
      let v := canon cut w
      if needed.contains v && !(availB bank v) && recipeGateBin cut bank v (canon cut a) (canon cut b) then
        v :: next (v :: bank)
      else next bank) hist bank

theorem replayRec_builds (cut : Nat) (needed : List Nat) (hist : List (Nat × Nat × Nat)) (bank : List Nat) :
    BuildsBin cut bank (replayRec cut needed hist bank) := by
  induction hist generalizing bank with
  | nil => trivial
  | cons rec hist ih =>
    obtain ⟨w, a, b⟩ := rec
    change BuildsBin cut bank
      (if needed.contains (canon cut w) && !(availB bank (canon cut w)) &&
          recipeGateBin cut bank (canon cut w) (canon cut a) (canon cut b) then
        canon cut w :: replayRec cut needed hist (canon cut w :: bank)
      else replayRec cut needed hist bank)
    split
    · rename_i hyes
      exact ⟨recipeGateBin_spec (Bool.and_eq_true_iff.mp hyes).2, ih _⟩
    · exact ih _

def boundCloses (target : Nat) (state : Nat × List Nat × List (Nat × Nat × Nat))
    (bound : Nat × List Nat × Nat × Nat) : Bool :=
  let (cut, stock, lower, goal) := bound
  let (fuel, ws, hist) := state
  Nat.beq (canon cut target) goal && !(Nat.beq goal 0) &&
    forceW (fuel - flatCount cut ws) (fun rem =>
      if Nat.blt rem lower then
        forceWs (recipeStart cut stock ws) (fun start =>
          if Nat.blt (start.length + rem) lower then
            forceWs (recipeClose cut stock hist start) (fun needed =>
              if Nat.blt (needed.length + rem) lower then
                forceWs (replayRec cut needed hist.reverse stock) (fun replay =>
                  Nat.blt (replay.length + rem) lower &&
                    ws.all (fun w => availB (replay ++ stock) (canon cut w)))
              else false)
          else false)
      else false)

def knownCloses (target : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  List.rec false (fun b _ rest => boundCloses target state b || rest) bounds

def KnownBin (bounds : List (Nat × List Nat × Nat × Nat)) : Prop :=
  ∀ b ∈ bounds, LowerBin b.1 b.2.1 b.2.2.2 b.2.2.1

theorem boundCloses_sound {mask goal : Nat} {state : Nat × List Nat × List (Nat × Nat × Nat)}
    {bound : Nat × List Nat × Nat × Nat}
    (hlow : LowerBin bound.1 bound.2.1 bound.2.2.2 bound.2.2.1)
    (sub : mask &&& bound.1 = bound.1)
    (nd : state.2.1.Nodup) {k : Nat} (hk : k ≤ state.1)
    (hlive : LiveBin mask goal k state.2.1.toFinset) :
    boundCloses goal state bound = false := by
  obtain ⟨fuel, ws, hist⟩ := state
  obtain ⟨cut, stock, lower, bgoal⟩ := bound
  dsimp only at hlow sub nd hk hlive
  apply Bool.eq_false_iff.mpr
  intro hc
  unfold boundCloses at hc
  simp only [forceW_eq, forceWs_eq, Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true'] at hc
  obtain ⟨⟨hgeq, hgnz⟩, scan⟩ := hc
  have hgnz' : bgoal ≠ 0 := ne_of_beq_false hgnz
  split at scan <;> try contradiction
  split at scan <;> try contradiction
  split at scan <;> try contradiction
  simp only [Bool.and_eq_true, Nat.blt_eq] at scan
  obtain ⟨hlen, hsrc⟩ := scan
  set replay := replayRec cut (recipeClose cut stock hist (recipeStart cut stock ws)) hist.reverse stock
  have hgnf : canon cut goal ≠ 0 := hgeq.symm ▸ hgnz'
  have hsup : ∀ w ∈ ws.toFinset, Avail (replay ++ stock) (canon cut w) := by
    intro w hw
    exact availB_spec.mp (List.all_eq_true.mp hsrc w (List.mem_toFinset.mp hw))
  obtain ⟨ys, hylen, hybd, hyhit⟩ := maskedBuildBin sub hgnf hlive (replay ++ stock) hsup
  rw [← flatCount_card cut nd] at hylen
  have hboth := builds_append (replayRec_builds cut _ hist.reverse stock) hybd
  have hfinal : Avail ((replay ++ ys) ++ stock) bgoal := by
    rw [← hgeq]
    exact avail_weaken (fun u hu => by simp only [List.mem_append] at hu ⊢; tauto) hyhit
  have heno := hlow (replay ++ ys) hboth hfinal
  simp only [List.length_append] at heno
  omega

theorem knownCloses_sound {mask goal : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    {state : Nat × List Nat × List (Nat × Nat × Nat)}
    (hknown : KnownBin bounds) (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (nd : state.2.1.Nodup) {k : Nat} (hk : k ≤ state.1)
    (hlive : LiveBin mask goal k state.2.1.toFinset) :
    knownCloses goal bounds state = false := by
  induction bounds with
  | nil => rfl
  | cons b bs ih =>
    change (boundCloses goal state b || knownCloses goal bs state) = false
    rw [boundCloses_sound (hknown b List.mem_cons_self) (hsub b List.mem_cons_self) nd hk hlive]
    exact ih (fun x hx => hknown x (List.mem_cons_of_mem _ hx)) (fun x hx => hsub x (List.mem_cons_of_mem _ hx))

def insertSorted (x : Nat) (l : List Nat) : List Nat :=
  List.rec [x] (fun y ys ih => bsel (Nat.ble x y) (x :: y :: ys) (y :: ih)) l

theorem insertSorted_mem {x w : Nat} {l : List Nat} :
    w ∈ insertSorted x l ↔ w = x ∨ w ∈ l := by
  induction l with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    change w ∈ bsel (Nat.ble x y) (x :: y :: ys) (y :: insertSorted x ys) ↔ _
    cases Nat.ble x y
    · rw [bsel_false]; simp only [List.mem_cons, ih]; tauto
    · rw [bsel_true]; simp only [List.mem_cons]

theorem insertSorted_nodup {x : Nat} {l : List Nat} (hx : x ∉ l) (nd : l.Nodup) :
    (insertSorted x l).Nodup := by
  induction l with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    have hnd := List.nodup_cons.mp nd
    have hxy : x ≠ y := fun h => hx (h ▸ List.mem_cons_self)
    have hxs : x ∉ ys := fun h => hx (List.mem_cons_of_mem _ h)
    change (bsel (Nat.ble x y) (x :: y :: ys) (y :: insertSorted x ys)).Nodup
    cases Nat.ble x y
    · rw [bsel_false]
      apply List.nodup_cons.mpr
      refine ⟨fun hm => ?_, ih hxs hnd.2⟩
      rcases insertSorted_mem.mp hm with h | h
      · exact hxy h.symm
      · exact hnd.1 h
    · rw [bsel_true]; exact List.nodup_cons.mpr ⟨hx, nd⟩

def dropVal (drop : Bool) (x : Nat) (l : List Nat) : List Nat :=
  bsel drop (List.rec [] (fun y _ ih => bsel (Nat.beq y x) ih (y :: ih)) l) l

theorem dropVal_mem {drop : Bool} {x w : Nat} {l : List Nat} :
    w ∈ dropVal drop x l ↔ w ∈ l ∧ (drop = true → w ≠ x) := by
  cases drop
  · simp [dropVal, bsel]
  · induction l with
    | nil => simp [dropVal, bsel]
    | cons y ys ih =>
      change w ∈ bsel (Nat.beq y x) (dropVal true x ys) (y :: dropVal true x ys) ↔ _
      cases hb : Nat.beq y x
      · rw [bsel_false]
        have hne : y ≠ x := ne_of_beq_false hb
        simp only [List.mem_cons, ih, true_implies]
        constructor
        · rintro (rfl | ⟨hw, hwx⟩); exact ⟨Or.inl rfl, hne⟩; exact ⟨Or.inr hw, hwx⟩
        · rintro ⟨rfl | hw, hwx⟩; exact Or.inl rfl; exact Or.inr ⟨hw, hwx⟩
      · rw [bsel_true]
        have heq : y = x := Nat.eq_of_beq_eq_true hb
        subst heq
        simp only [List.mem_cons, ih, true_implies]
        constructor
        · rintro ⟨hw, hwx⟩; exact ⟨Or.inr hw, hwx⟩
        · rintro ⟨rfl | hw, hwx⟩; exact absurd rfl hwx; exact ⟨hw, hwx⟩

theorem dropVal_nodup {drop : Bool} {x : Nat} {l : List Nat} (nd : l.Nodup) :
    (dropVal drop x l).Nodup := by
  cases drop
  · exact nd
  · induction l with
    | nil => simp [dropVal, bsel]
    | cons y ys ih =>
      have hnd := List.nodup_cons.mp nd
      change (bsel (Nat.beq y x) (dropVal true x ys) (y :: dropVal true x ys)).Nodup
      cases Nat.beq y x
      · rw [bsel_false]
        exact List.nodup_cons.mpr ⟨fun hm => hnd.1 (dropVal_mem.mp hm).1, ih hnd.2⟩
      · rw [bsel_true]; exact ih hnd.2

theorem dropVal_toFinset (drop : Bool) (x : Nat) (l : List Nat) :
    (dropVal drop x l).toFinset = dropIf drop x l.toFinset := by
  ext w; simp only [List.mem_toFinset, dropVal_mem, dropIf]
  cases drop <;> simp [Finset.mem_erase, and_comm]

def subsetWords (stock : List Nat) (bits : Nat) : List Nat :=
  (List.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun w _ ih b =>
      let rest := ih (b >>> 1)
      bsel (Nat.beq (b &&& 1) 1) (insertSorted w rest) rest) stock) bits

theorem subsetWords_subset (stock : List Nat) (bits : Nat) :
    ∀ w ∈ subsetWords stock bits, w ∈ stock := by
  induction stock generalizing bits with
  | nil => intro w hw; simp [subsetWords] at hw
  | cons x xs ih =>
    intro w hw
    change w ∈ bsel (Nat.beq (bits &&& 1) 1)
      (insertSorted x (subsetWords xs (bits >>> 1))) (subsetWords xs (bits >>> 1)) at hw
    cases hb : Nat.beq (bits &&& 1) 1
    · rw [hb, bsel_false] at hw; exact List.mem_cons_of_mem _ (ih _ w hw)
    · rw [hb, bsel_true] at hw
      rcases insertSorted_mem.mp hw with rfl | hm
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih _ w hm)

theorem subsetWords_nodup {stock : List Nat} (nd : stock.Nodup) (bits : Nat) :
    (subsetWords stock bits).Nodup := by
  induction stock generalizing bits with
  | nil => simp [subsetWords]
  | cons x xs ih =>
    have hnd := List.nodup_cons.mp nd
    change (bsel (Nat.beq (bits &&& 1) 1)
      (insertSorted x (subsetWords xs (bits >>> 1))) (subsetWords xs (bits >>> 1))).Nodup
    cases Nat.beq (bits &&& 1) 1
    · rw [bsel_false]; exact ih hnd.2 _
    · rw [bsel_true]; exact insertSorted_nodup (fun hm => hnd.1 (subsetWords_subset xs _ x hm)) (ih hnd.2 _)

theorem exists_subsetToken (stock : List Nat) (S : Finset Nat) :
    ∃ bits < 2 ^ stock.length, (subsetWords stock bits).toFinset = S ∩ stock.toFinset := by
  induction stock with
  | nil => exact ⟨0, by simp, by simp [subsetWords]⟩
  | cons x xs ih =>
    obtain ⟨b, hb, heq⟩ := ih
    by_cases hx : x ∈ S
    · refine ⟨2 * b + 1, by simp only [List.length_cons, Nat.pow_succ]; omega, ?_⟩
      have hdiv : (2 * b + 1) >>> 1 = b := by change (2 * b + 1) / 2 = b; omega
      have hmod : ((2 * b + 1) &&& 1) = 1 := by rw [Nat.and_one_is_mod]; omega
      change (bsel (Nat.beq ((2 * b + 1) &&& 1) 1)
        (insertSorted x (subsetWords xs ((2 * b + 1) >>> 1)))
        (subsetWords xs ((2 * b + 1) >>> 1))).toFinset = _
      rw [hdiv, hmod, Nat.beq_refl, bsel_true]
      ext w; simp only [List.mem_toFinset, insertSorted_mem, Finset.mem_inter, List.toFinset_cons, Finset.mem_insert]
      have hw : w ∈ subsetWords xs b ↔ w ∈ S ∧ w ∈ xs := by
        have e := congrArg (fun t => w ∈ t) heq; simpa [List.mem_toFinset] using e
      rw [hw]; constructor
      · rintro (rfl | ⟨hs, hxs⟩); exact ⟨hx, Or.inl rfl⟩; exact ⟨hs, Or.inr hxs⟩
      · rintro ⟨hs, rfl | hxs⟩; exact Or.inl rfl; exact Or.inr ⟨hs, hxs⟩
    · refine ⟨2 * b, by simp only [List.length_cons, Nat.pow_succ]; omega, ?_⟩
      have hdiv : (2 * b) >>> 1 = b := by change (2 * b) / 2 = b; omega
      have hmod : ((2 * b) &&& 1) = 0 := by rw [Nat.and_one_is_mod]; omega
      change (bsel (Nat.beq ((2 * b) &&& 1) 1)
        (insertSorted x (subsetWords xs ((2 * b) >>> 1)))
        (subsetWords xs ((2 * b) >>> 1))).toFinset = _
      rw [hdiv, hmod]
      change (subsetWords xs b).toFinset = _
      ext w; simp only [List.mem_toFinset, Finset.mem_inter, List.toFinset_cons, Finset.mem_insert]
      have hw : w ∈ subsetWords xs b ↔ w ∈ S ∧ w ∈ xs := by
        have e := congrArg (fun t => w ∈ t) heq; simpa [List.mem_toFinset] using e
      rw [hw]; constructor
      · rintro ⟨hs, hxs⟩; exact ⟨hs, Or.inr hxs⟩
      · rintro ⟨hs, rfl | hxs⟩; exact absurd hs hx; exact ⟨hs, hxs⟩

def rootState (stock : List Nat) (fuel token : Nat) : Nat × List Nat × List (Nat × Nat × Nat) :=
  (fuel, subsetWords stock token, [])

def makeToken (a b op keep : Nat) : Nat := ((a * 16 + b) * 4 + op) * 4 + keep

def childState (mask token : Nat) (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  let (fuel, ws, hist) := state
  let keep := token &&& 3
  let op := (token >>> 2) &&& 3
  let b := (token >>> 4) &&& 15
  let a := token >>> 8
  if Nat.beq fuel 0 || !(Nat.blt a b) || !(Nat.blt b ws.length) then none
  else
    let x := ws.getD a 0
    let y := ws.getD b 0
    let z := binOp mask op x y
    if Nat.beq z 0 || ws.contains z then none
    else
      let keepA := Nat.beq (keep &&& 1) 1
      let keepB := Nat.beq ((keep >>> 1) &&& 1) 1
      let rest := dropVal (!keepA) x (dropVal (!keepB) y ws)
      some (fuel - 1, insertSorted z rest, (z, x, y) :: hist)

theorem childState_wf {mask token : Nat} {st ch : Nat × List Nat × List (Nat × Nat × Nat)}
    (nd : st.2.1.Nodup) (h : childState mask token st = some ch) :
    ch.1 < st.1 ∧ ch.2.1.Nodup := by
  obtain ⟨fuel, ws, hist⟩ := st
  dsimp only at nd
  unfold childState at h; dsimp only at h
  split at h
  · contradiction
  · rename_i hok
    split at h
    · contradiction
    · rename_i hfresh
      have heq := Option.some.inj h
      subst ch
      simp only [Bool.or_eq_true, Nat.beq_eq, Bool.not_eq_true'] at hok hfresh
      have hfpos : fuel ≠ 0 := fun hf => hok (Or.inl (Or.inl hf))
      have hznot : ¬(ws.contains (binOp mask ((token >>> 2) &&& 3) (ws.getD (token >>> 8) 0)
          (ws.getD ((token >>> 4) &&& 15) 0)) = true) := fun hm => hfresh (Or.inr hm)
      refine ⟨by dsimp; omega, ?_⟩
      apply insertSorted_nodup
      · intro hm
        have hmem := (dropVal_mem.mp (dropVal_mem.mp hm).1).1
        exact hznot (List.contains_iff_mem.mpr hmem)
      · exact dropVal_nodup (dropVal_nodup nd)

def dagTrace (mask : Nat) (stock : List Nat) (fuel : Nat) (forest : Nat → Nat × Nat) (i : Nat) :
    Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
    (fun _ prev j =>
      let (parent, token) := forest j
      if Nat.beq parent 0 then
        if Nat.blt token (2 ^ stock.length) then some (rootState stock fuel token) else none
      else (prev (parent - 1)).bind (childState mask token)) (fuel + 1)) i

theorem dagTrace_nodup {mask fuel : Nat} {stock : List Nat} {forest : Nat → Nat × Nat}
    (nd : stock.Nodup) {i : Nat} {st : Nat × List Nat × List (Nat × Nat × Nat)}
    (h : dagTrace mask stock fuel forest i = some st) : st.2.1.Nodup := by
  unfold dagTrace at h
  suffices ∀ steps j s,
      (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
        (fun _ prev k =>
          let (parent, token) := forest k
          if Nat.beq parent 0 then
            if Nat.blt token (2 ^ stock.length) then some (rootState stock fuel token) else none
          else (prev (parent - 1)).bind (childState mask token)) steps) j = some s → s.2.1.Nodup from
    this (fuel + 1) i st h
  intro steps
  induction steps with
  | zero => intro j s h; contradiction
  | succ n ih =>
    intro j s h; dsimp only at h
    split at h
    · split at h
      · have e := Option.some.inj h; subst s; exact subsetWords_nodup nd _
      · contradiction
    · cases hp : (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
        (fun _ prev k =>
          let (parent, token) := forest k
          if Nat.beq parent 0 then
            if Nat.blt token (2 ^ stock.length) then some (rootState stock fuel token) else none
          else (prev (parent - 1)).bind (childState mask token)) n) ((forest j).1 - 1) with
      | none => rw [hp] at h; contradiction
      | some p => rw [hp] at h; exact (childState_wf (ih _ _ hp) h).2

def dagLocal (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  let (fuel, ws, _) := state
  Nat.blt (fuel + 1) ws.length ||
    !(dagPart ws goal (mask ^^^ goal)) ||
    knownCloses goal bounds state

theorem dagLocal_open {mask goal : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    {state : Nat × List Nat × List (Nat × Nat × Nat)}
    (hgm : Masked mask goal) (hknown : KnownBin bounds)
    (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (nd : state.2.1.Nodup) {k : Nat} (hk : k ≤ state.1)
    (hlive : LiveBin mask goal k state.2.1.toFinset) :
    dagLocal mask goal bounds state = false := by
  obtain ⟨fuel, ws, hist⟩ := state
  dsimp only at nd hk hlive
  unfold dagLocal
  have hcard : ws.length ≤ fuel + 1 := by
    have := liveBin_card_le hlive
    rw [List.toFinset_card_of_nodup nd] at this; omega
  have h1 : Nat.blt (fuel + 1) ws.length = false := by
    cases h : Nat.blt (fuel + 1) ws.length; rfl; have := Nat.blt_eq.mp h; omega
  have h2 : dagPart ws goal (mask ^^^ goal) = true := dagPart_live hgm hlive
  have h3 : knownCloses goal bounds (fuel, ws, hist) = false :=
    knownCloses_sound hknown hsub nd hk hlive
  simp [h1, h2, h3]

def treeBlock (lo hi : Nat) (f : Nat → Bool) : Bool :=
  (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
    (fun _ next a b =>
      if Nat.blt a b then
        let m := (a + b) / 2
        if Nat.beq a m then f a else next a m && next m b
      else true) (hi - lo + 1)) lo hi

theorem treeBlock_at {lo hi : Nat} {f : Nat → Bool} (h : treeBlock lo hi f = true) :
    ∀ {i : Nat}, lo ≤ i → i < hi → f i = true := by
  unfold treeBlock at h
  suffices ∀ steps a b, b - a ≤ steps →
      (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
        (fun _ next x y =>
          if Nat.blt x y then
            let m := (x + y) / 2
            if Nat.beq x m then f x else next x m && next m y
          else true) steps) a b = true →
      ∀ i, a ≤ i → i < b → f i = true by
    intro i h1 h2; exact this (hi - lo + 1) lo hi (by omega) h i h1 h2
  intro steps
  induction steps with
  | zero => intro a b hba _ i h1 h2; omega
  | succ s ih =>
    intro a b hba h i h1 h2
    dsimp only at h
    have hab : Nat.blt a b = true := Nat.blt_eq.mpr (by omega)
    simp only [hab, ite_true] at h
    set m := (a + b) / 2
    by_cases ham : a = m
    · have hbm : Nat.beq a m = true := Nat.beq_eq.mpr ham
      simp only [hbm, ite_true] at h
      have hia : i = a := by omega
      subst hia; exact h
    · have hbm : Nat.beq a m = false := beq_false_ne ham
      simp only [hbm, Bool.false_eq_true, ite_false] at h
      rcases Bool.and_eq_true_iff.mp h with ⟨hl, hr⟩
      by_cases him : i < m
      · exact ih a m (by omega) hl i h1 him
      · exact ih m b (by omega) hr i (by omega) h2

theorem block_join {a m b : Nat} {f : Nat → Bool}
    (h1 : ∀ i, a ≤ i → i < m → f i = true)
    (h2 : ∀ i, m ≤ i → i < b → f i = true) :
    ∀ i, a ≤ i → i < b → f i = true := by
  intro i hi1 hi2
  by_cases h : i < m
  · exact h1 i hi1 h
  · exact h2 i (by omega) hi2

def dagRef (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (links : Nat → Nat → Option Nat) (parent token : Nat)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  match links parent token with
  | none => false
  | some dest =>
    Nat.blt dest count &&
      match states dest with
      | none => false
      | some saved => Nat.beq saved.1 state.1 && (saved.2.1 == state.2.1)

def dagCheckChildren (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  let (fuel, ws, hist) := state
  let n := ws.length
  !(ws.contains goal) &&
    (Nat.beq fuel 0 ||
      (Nat.blt n 17 &&
        treeBlock 0 n (fun a =>
          let x := ws.getD a 0
          treeBlock (a + 1) n (fun b =>
            let y := ws.getD b 0
            treeBlock 0 4 (fun op =>
              forceW (binOp mask op x y) (fun z =>
                Nat.beq z 0 || ws.contains z ||
                  treeBlock 0 4 (fun keep =>
                    let keepA := Nat.beq (keep &&& 1) 1
                    let keepB := Nat.beq ((keep >>> 1) &&& 1) 1
                    let newLen := n - 1 + (if keepA then 1 else 0) + (if keepB then 1 else 0)
                    Nat.blt fuel newLen ||
                      forceWs (insertSorted z (dropVal (!keepA) x (dropVal (!keepB) y ws))) (fun ws' =>
                        let ch := (fuel - 1, ws', (z, x, y) :: hist)
                        dagLocal mask goal bounds ch || ref (makeToken a b op keep) ch))))))))

def dagCheckNode (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (links : Nat → Nat → Option Nat) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some st => dagCheckChildren mask goal bounds (dagRef count states links (i + 1)) st

def dagCheckRoots (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (stock : List Nat) (fuel : Nat) : Bool :=
  treeBlock 0 (2 ^ stock.length) (fun token =>
    forceWs (subsetWords stock token) (fun ws =>
      let st := (fuel, ws, [])
      dagLocal mask goal bounds st || ref token st))

theorem getElem_index_lt {l : List Nat} {x : Nat} (hx : x ∈ l) :
    ∃ i < l.length, l.getD i 0 = x := by
  obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hx
  refine ⟨i, hi, ?_⟩
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, heq]

theorem list_len_child {x y z : Nat} {ws : List Nat} {keepA keepB : Bool}
    (nd : ws.Nodup) (hx : x ∈ ws) (hy : y ∈ ws) (hxy : x ≠ y) (hz : z ∉ ws) :
    (insertSorted z (dropVal (!keepA) x (dropVal (!keepB) y ws))).length =
      ws.length - 1 + (if keepA then 1 else 0) + (if keepB then 1 else 0) := by
  have nd' : (insertSorted z (dropVal (!keepA) x (dropVal (!keepB) y ws))).Nodup :=
    insertSorted_nodup (fun hm => hz (dropVal_mem.mp (dropVal_mem.mp hm).1).1) (dropVal_nodup (dropVal_nodup nd))
  have h1 := List.toFinset_card_of_nodup nd'
  have h2 := List.toFinset_card_of_nodup nd
  have hset : (insertSorted z (dropVal (!keepA) x (dropVal (!keepB) y ws))).toFinset =
      insert z (dropIf (!keepA) x (dropIf (!keepB) y ws.toFinset)) := by
    ext w
    simp only [List.mem_toFinset, insertSorted_mem, Finset.mem_insert, ← dropVal_toFinset]
  rw [hset] at h1
  have hz' : z ∉ dropIf (!keepA) x (dropIf (!keepB) y ws.toFinset) :=
    fun hm => hz (List.mem_toFinset.mp (dropIf_subset _ _ _ (dropIf_subset _ _ _ hm)))
  rw [Finset.card_insert_of_notMem hz'] at h1
  set T := dropIf (!keepB) y ws.toFinset
  have hxb : x ∈ T := by
    unfold T dropIf; split
    · exact Finset.mem_erase.mpr ⟨hxy, List.mem_toFinset.mpr hx⟩
    · exact List.mem_toFinset.mpr hx
  have hcb : T.card = ws.toFinset.card - (if keepB then 0 else 1) := by
    unfold T dropIf; cases keepB
    · have := Finset.card_erase_add_one (List.mem_toFinset.mpr hy); simp; omega
    · simp
  have hca : (dropIf (!keepA) x T).card = T.card - (if keepA then 0 else 1) := by
    unfold dropIf; cases keepA
    · have := Finset.card_erase_add_one hxb; simp only [Bool.not_false, Bool.false_eq_true, ite_true, ite_false]; omega
    · simp
  have hlen2 : 2 ≤ ws.toFinset.card := by
    have hsub : ({x, y} : Finset Nat) ⊆ ws.toFinset := by
      intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
      · exact List.mem_toFinset.mpr hx
      · rw [Finset.mem_singleton.mp hw]; exact List.mem_toFinset.mpr hy
    have hpair : ({x, y} : Finset Nat).card = 2 := Finset.card_pair hxy
    have := Finset.card_le_card hsub; omega
  rw [← h1, hca, hcb, h2]
  cases keepA <;> cases keepB <;> simp <;> omega

theorem dagAllNodes {mask goal fuel count : Nat} {stock : List Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {forest : Nat → Nat × Nat} {links : Nat → Nat → Option Nat}
    (hgm : Masked mask goal) (hknown : KnownBin bounds)
    (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1) (snd : stock.Nodup)
    (hnodes : ∀ i, 0 ≤ i → i < count → dagCheckNode mask goal bounds count
      (dagTrace mask stock fuel forest) links i = true) :
    ∀ cap i st, i < count → dagTrace mask stock fuel forest i = some st →
      st.1 = cap → ∀ k, k ≤ cap → ¬LiveBin mask goal k st.2.1.toFinset := by
  intro cap
  induction cap using Nat.strong_induction_on with
  | ind cap ih =>
    intro i st hi htr hcap k hk hlive
    obtain ⟨rem, ws, hist⟩ := st
    dsimp only at hcap hlive
    have nd : ws.Nodup := dagTrace_nodup snd htr
    have hchk := hnodes i (Nat.zero_le i) hi
    unfold dagCheckNode at hchk
    rw [htr] at hchk
    unfold dagCheckChildren at hchk
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, Nat.beq_eq, Nat.blt_eq] at hchk
    obtain ⟨hnohit, hstep⟩ := hchk
    generalize hS : ws.toFinset = S at hlive
    cases hlive with
    | done =>
      have hgm' : goal ∈ ws := List.mem_toFinset.mp (hS.symm ▸ Finset.mem_singleton_self goal)
      have hc : ws.contains goal = true := List.contains_iff_mem.mpr hgm'
      rw [hc] at hnohit; exact Bool.noConfusion hnohit
    | @step k' _ a0 b0 op0 ha0 hb0 hab0 _ _ hop0 hz0 hf0 keepA0 keepB0 tail0 =>
      rw [← hS] at ha0 hb0 hf0 tail0
      have hrem_pos : rem ≠ 0 := by omega
      rcases hstep with hrem0 | ⟨hn17, hblock⟩
      · exact hrem_pos hrem0
      · have haM : a0 ∈ ws := List.mem_toFinset.mp ha0
        have hbM : b0 ∈ ws := List.mem_toFinset.mp hb0
        obtain ⟨ia0, hia0, hea0⟩ := getElem_index_lt haM
        obtain ⟨ib0, hib0, heb0⟩ := getElem_index_lt hbM
        have hiab_ne : ia0 ≠ ib0 := fun heq => hab0 (hea0.symm.trans (heq ▸ heb0))
        have ⟨a, b, op, keepA, keepB, ha_lt, hab_lt, hb_lt, hop_lt, hax, hby, hzeq, htail⟩ :
            ∃ a b op keepA keepB, a < ws.length ∧ a < b ∧ b < ws.length ∧ op < 4 ∧
              ws.getD a 0 = (if ia0 < ib0 then a0 else b0) ∧
              ws.getD b 0 = (if ia0 < ib0 then b0 else a0) ∧
              binOp mask op (ws.getD a 0) (ws.getD b 0) = binOp mask op0 a0 b0 ∧
              LiveBin mask goal k' (insert (binOp mask op (ws.getD a 0) (ws.getD b 0))
                (dropIf (!keepA) (ws.getD a 0) (dropIf (!keepB) (ws.getD b 0) ws.toFinset))) := by
          by_cases hlt : ia0 < ib0
          · exact ⟨ia0, ib0, op0, keepA0, keepB0, hia0, hlt, hib0, hop0,
              by simp only [hlt, ite_true]; exact hea0,
              by simp only [hlt, ite_true]; exact heb0,
              by rw [hea0, heb0], by rw [hea0, heb0]; exact tail0⟩
          · obtain ⟨op1, hop1, hopEq⟩ := binOp_comm mask op0 a0 b0 hop0
            have hswap : dropIf (!keepB0) b0 (dropIf (!keepA0) a0 ws.toFinset) =
                dropIf (!keepA0) a0 (dropIf (!keepB0) b0 ws.toFinset) := by
              ext w; simp only [dropIf]; cases keepA0 <;> cases keepB0 <;> simp [Finset.mem_erase, and_left_comm]
            exact ⟨ib0, ia0, op1, keepB0, keepA0, hib0, by omega, hia0, hop1,
              by simp only [hlt, ite_false]; exact heb0,
              by simp only [hlt, ite_false]; exact hea0,
              by rw [hea0, heb0, hopEq],
              by rw [hea0, heb0, ← hopEq, hswap]; exact tail0⟩
        set x := ws.getD a 0
        set y := ws.getD b 0
        set z := binOp mask op x y
        set keep := (if keepA then 1 else 0) + (if keepB then 2 else 0)
        have hkeep_lt : keep < 4 := by cases keepA <;> cases keepB <;> simp [keep]
        have hkA : Nat.beq (keep &&& 1) 1 = keepA := by cases keepA <;> cases keepB <;> decide
        have hkB : Nat.beq ((keep >>> 1) &&& 1) 1 = keepB := by cases keepA <;> cases keepB <;> decide
        have hkA' : (keep &&& 1 = 1) ↔ keepA = true := by cases keepA <;> cases keepB <;> decide
        have hkB' : ((keep >>> 1) &&& 1 = 1) ↔ keepB = true := by cases keepA <;> cases keepB <;> decide
        have hA := treeBlock_at hblock (Nat.zero_le a) ha_lt
        have hB := treeBlock_at hA (by omega : a + 1 ≤ b) hb_lt
        have hO := treeBlock_at hB (Nat.zero_le op) hop_lt
        simp only [forceW_eq, Bool.or_eq_true, Nat.beq_eq] at hO
        have hznz : z ≠ 0 := hzeq.symm ▸ hz0
        have hznm : ws.contains z = false := by
          cases h : ws.contains z
          · rfl
          · exact absurd (List.mem_toFinset.mpr (List.contains_iff_mem.mp h)) (hzeq.symm ▸ hf0)
        rcases hO with (hz' | hcm) | hK
        · exact hznz hz'
        · rw [hznm] at hcm; exact Bool.noConfusion hcm
        · have hKe := treeBlock_at hK (Nat.zero_le keep) hkeep_lt
          simp only [hkA, hkB, hkA', hkB', forceWs_eq, Bool.or_eq_true, Nat.blt_eq] at hKe
          set ws' := insertSorted z (dropVal (!keepA) x (dropVal (!keepB) y ws))
          have hxM : x ∈ ws := by simp only [x, hax]; split; exact haM; exact hbM
          have hyM : y ∈ ws := by simp only [y, hby]; split; exact hbM; exact haM
          have hxy : x ≠ y := by simp only [x, y, hax, hby]; split; exact hab0; exact hab0.symm
          have hzNotW : z ∉ ws := fun hm => by
            have := List.contains_iff_mem.mpr hm; rw [hznm] at this; exact Bool.noConfusion this
          have hnd' : ws'.Nodup :=
            insertSorted_nodup (fun hm => hzNotW (dropVal_mem.mp (dropVal_mem.mp hm).1).1) (dropVal_nodup (dropVal_nodup nd))
          have hset' : ws'.toFinset = insert z (dropIf (!keepA) x (dropIf (!keepB) y ws.toFinset)) := by
            ext w; simp only [ws', List.mem_toFinset, insertSorted_mem, Finset.mem_insert, ← dropVal_toFinset]
          have hlive' : LiveBin mask goal k' ws'.toFinset := by rwa [hset']
          have hlen' := list_len_child (z := z) (keepA := keepA) (keepB := keepB) nd hxM hyM hxy hzNotW
          have hcard' : ws'.length ≤ rem := by
            have := liveBin_card_le hlive'
            rw [List.toFinset_card_of_nodup hnd'] at this; omega
          rcases hKe with hwide | hloc | href
          · change ws'.length = _ at hlen'; rw [← hlen'] at hwide; omega
          · have hopen := dagLocal_open (state := (rem - 1, ws', (z, x, y) :: hist)) hgm hknown hsub hnd' (k := k') (by omega) hlive'
            rw [hopen] at hloc; exact Bool.noConfusion hloc
          · unfold dagRef at href
            split at href
            · contradiction
            · rename_i dest _
              simp only [Bool.and_eq_true, Nat.blt_eq] at href
              obtain ⟨hdest, hst⟩ := href
              cases htr2 : dagTrace mask stock fuel forest dest with
              | none => rw [htr2] at hst; contradiction
              | some saved =>
                rw [htr2] at hst
                simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at hst
                obtain ⟨hfEq, hwEq⟩ := hst
                have hbelow : rem - 1 < cap := by omega
                exact ih (rem - 1) hbelow dest saved hdest htr2 hfEq k' (by omega) (hwEq ▸ hlive')

theorem lowerDag {mask goal fuel count : Nat} {stock : List Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {forest : Nat → Nat × Nat} {links : Nat → Nat → Option Nat}
    (hgm : Masked mask goal) (hgnz : goal ≠ 0)
    (hcs : stock.all (fun w => Nat.beq (canon mask w) w) = true)
    (snd : stock.Nodup)
    (hknown : KnownBin bounds) (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (hroots : dagCheckRoots mask goal bounds
      (dagRef count (dagTrace mask stock fuel forest) links 0) stock fuel = true)
    (hnodes : ∀ i, 0 ≤ i → i < count → dagCheckNode mask goal bounds count
      (dagTrace mask stock fuel forest) links i = true) :
    LowerBin mask stock goal (fuel + 1) := by
  intro vs hbuild hhit
  by_contra! hlt
  have hcs' : ∀ w ∈ stock, canon mask w = w := fun w hw =>
    Nat.beq_eq.mp (List.all_eq_true.mp hcs w hw)
  obtain ⟨k, S, hk, hSsub, hlive⟩ := extractLiveBin hgnz hcs' hbuild hhit
  obtain ⟨tok, htok, hteq⟩ := exists_subsetToken stock S
  rw [Finset.inter_eq_left.mpr hSsub] at hteq
  have hchk := treeBlock_at hroots (Nat.zero_le tok) htok
  simp only [forceWs_eq, Bool.or_eq_true] at hchk
  have hnd : (subsetWords stock tok).Nodup := subsetWords_nodup snd tok
  have hlive' : LiveBin mask goal k (subsetWords stock tok).toFinset := by rwa [hteq]
  rcases hchk with hloc | href
  · have hopen := dagLocal_open (state := (fuel, subsetWords stock tok, [])) hgm hknown hsub hnd (k := k) (by omega) hlive'
    rw [hopen] at hloc; exact Bool.noConfusion hloc
  · unfold dagRef at href
    split at href
    · contradiction
    · rename_i dest _
      simp only [Bool.and_eq_true, Nat.blt_eq] at href
      obtain ⟨hdest, hst⟩ := href
      cases htr : dagTrace mask stock fuel forest dest with
      | none => rw [htr] at hst; contradiction
      | some saved =>
        rw [htr] at hst
        simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at hst
        obtain ⟨hfEq, hwEq⟩ := hst
        exact dagAllNodes hgm hknown hsub snd hnodes fuel dest saved hdest htr hfEq k (by omega) (hwEq ▸ hlive')

def unpack (data width idx : Nat) : Nat :=
  (data >>> (idx * width)) &&& ((1 <<< width) - 1)

def unpackForest (data pBits tBits : Nat) : Nat → Nat × Nat := fun i =>
  let w := pBits + tBits
  let code := unpack data w i
  (code >>> tBits, code &&& ((1 <<< tBits) - 1))

def unpackLinks (index data idxW sizeBits tokBits destBits steps : Nat) : Nat → Nat → Option Nat :=
  fun parent tok =>
    let entry := unpack index idxW parent
    let sz := entry &&& ((1 <<< sizeBits) - 1)
    let off := entry >>> sizeBits
    let w := tokBits + destBits
    (Nat.rec (motive := fun _ => Nat → Nat → Option Nat) (fun _ _ => none)
      (fun _ next lo hi =>
        if Nat.blt lo hi then
          let mid := (lo + hi) / 2
          let code := unpack data w mid
          let key := code &&& ((1 <<< tokBits) - 1)
          if Nat.beq tok key then some (code >>> tokBits)
          else if Nat.blt tok key then next lo mid else next (mid + 1) hi
        else none) steps) off (off + sz)

def isBinary (g : Gate) : Bool := match g.op with
  | .not => false
  | _ => true

def binaryCost (gs : List Gate) : Nat := (gs.filter isBinary).length

def legal (g : Gate) : Prop :=
  (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2

def evalBit (k : Nat) (w : Nat) : Bool := w.testBit k

def stepBool (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def actionWord (w : List Nat) (g : Gate) : Nat := match g.op with
  | .not => fullMask ^^^ ((g.inputs.head?.map (fun i => w.getD i 0)).getD 0)
  | .and => (g.inputs.map fun i => w.getD i 0).foldr (· &&& ·) fullMask
  | .or => (g.inputs.map fun i => w.getD i 0).foldr (· ||| ·) 0
  | _ => 0

theorem fullMask_eq : fullMask = 2 ^ 64 - 1 := by decide

theorem fullMask_bit {k : Nat} (hk : k < 64) : fullMask.testBit k = true := by
  rw [fullMask_eq, Nat.testBit_two_pow_sub_one]; simp [hk]

theorem readBit (w : List Nat) (i k : Nat) :
    (w.map (evalBit k)).getD i false = evalBit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), evalBit]

theorem actionWord_spec (w : List Nat) (g : Gate) (hg : legal g) {k : Nat} (hk : k < 64) :
    stepBool (w.map (evalBit k)) g = (w ++ [actionWord w g]).map (evalBit k) := by
  obtain ⟨op, args⟩ := g
  obtain ⟨hop, hcap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at hcap
  have hfm := fullMask_bit hk
  rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, tail⟩⟩⟩ <;> simp at hcap
  all_goals rcases hop with rfl | rfl | rfl <;>
    simp only [stepBool, List.map_cons, List.map_nil, readBit, List.map_append, actionWord,
      GateOp.eval, List.foldr_cons, List.foldr_nil, List.head?_cons, List.head?_nil,
      List.headD_cons, List.headD_nil, Option.map_some, Option.map_none, Option.getD_some,
      Option.getD_none, List.all_cons, List.all_nil, List.any_cons, List.any_nil, id_eq,
      Bool.and_true, Bool.or_false, evalBit, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor,
      Nat.zero_testBit, hfm, Bool.true_xor]

def rawVars : List Nat :=
  [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0,
   0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]

def rootStock : List Nat :=
  [0x5555555555555555, 0x3333333333333333, 0x0f0f0f0f0f0f0f0f,
   0x00ff00ff00ff00ff, 0x0000ffff0000ffff, 0x00000000ffffffff]

theorem rawVars_avail : ∀ u ∈ rawVars, Avail rootStock (canon fullMask u) := by
  intro u hu
  simp only [rawVars, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> exact Or.inr (by decide)

theorem compileBin_aux (gs : List Gate) (hg : ∀ g ∈ gs, legal g) (w bank : List Nat)
    (hw : ∀ u ∈ w, Avail bank (canon fullMask u)) :
    ∃ vs, vs.length ≤ binaryCost gs ∧ BuildsBin fullMask bank vs ∧
      ∀ u ∈ gs.foldl (fun acc g => acc ++ [actionWord acc g]) w, Avail (vs ++ bank) (canon fullMask u) := by
  induction gs generalizing w bank with
  | nil => exact ⟨[], Nat.le_refl _, trivial, by simpa using hw⟩
  | cons g gs ih =>
    have hg0 := hg g List.mem_cons_self
    have hgs := fun x hx => hg x (List.mem_cons_of_mem _ hx)
    set z := actionWord w g
    have hread (i : Nat) : Avail bank (canon fullMask (w.getD i 0)) := by
      by_cases hi : i < w.length
      · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi])
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi), canon_zero]; exact Or.inl rfl
    have hstep : Avail bank (canon fullMask z) ∨ (isBinary g = true ∧ GateBin fullMask bank (canon fullMask z)) := by
      obtain ⟨op, args⟩ := g
      obtain ⟨hop, hcap⟩ := hg0
      change op = .and ∨ op = .or ∨ op = .not at hop
      change args.length ≤ 2 at hcap
      rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, tail⟩⟩⟩ <;> simp at hcap
      · rcases hop with rfl | rfl | rfl
        · left; simp [z, actionWord, canon_self]; exact Or.inl rfl
        · left; simp [z, actionWord, canon_zero]; exact Or.inl rfl
        · left; simp [z, actionWord, canon_self]; exact Or.inl rfl
      · rcases hop with rfl | rfl | rfl
        · left; simp only [z, actionWord, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
          rw [canon_land]; exact hread i
        · left; simp only [z, actionWord, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Nat.or_zero]
          exact hread i
        · left; simp only [z, actionWord, List.head?_cons, Option.map_some, Option.getD_some]
          rw [canon_xor_mask]; exact hread i
      · rcases hop with rfl | rfl | rfl
        · simp only [z, actionWord, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
          have h1 : canon fullMask (w.getD i 0 &&& (w.getD j 0 &&& fullMask)) =
              canon fullMask (w.getD i 0 &&& w.getD j 0) := by
            rw [← canon_land fullMask (w.getD i 0 &&& (w.getD j 0 &&& fullMask))]
            rw [← canon_land fullMask (w.getD i 0 &&& w.getD j 0)]
            congr 1; apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_and]
            cases (w.getD i 0).testBit k <;> cases (w.getD j 0).testBit k <;> cases fullMask.testBit k <;> rfl
          rw [h1]
          rcases canon_and_in_binOp fullMask (w.getD i 0) (w.getD j 0) with h0 | hi' | hj' | ⟨op', hop', hbin⟩
          · left; exact Or.inl h0
          · left; rw [hi']; exact hread i
          · left; rw [hj']; exact hread j
          · right; exact ⟨rfl, canon fullMask (w.getD i 0), canon fullMask (w.getD j 0), op', hop', hread i, hread j, hbin⟩
        · simp only [z, actionWord, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Nat.or_zero]
          rcases canon_or_in_binOp fullMask (w.getD i 0) (w.getD j 0) with h0 | hi' | hj' | ⟨op', hop', hbin⟩
          · left; exact Or.inl h0
          · left; rw [hi']; exact hread i
          · left; rw [hj']; exact hread j
          · right; exact ⟨rfl, canon fullMask (w.getD i 0), canon fullMask (w.getD j 0), op', hop', hread i, hread j, hbin⟩
        · left; simp only [z, actionWord, List.head?_cons, Option.map_some, Option.getD_some]
          rw [canon_xor_mask]; exact hread i
    rcases hstep with hav | ⟨hbin, hgate⟩
    · have hw' : ∀ u ∈ w ++ [z], Avail bank (canon fullMask u) := by
        intro u hu; rcases List.mem_append.mp hu with hu | hu
        · exact hw u hu
        · rw [List.mem_singleton.mp hu]; exact hav
      obtain ⟨vs, hlen, hbd, hall⟩ := ih hgs (w ++ [z]) bank hw'
      have hbc : binaryCost gs ≤ binaryCost (g :: gs) := by
        unfold binaryCost; simp only [List.filter]; cases isBinary g <;> simp
      exact ⟨vs, Nat.le_trans hlen hbc, hbd, hall⟩
    · set cz := canon fullMask z
      have hw' : ∀ u ∈ w ++ [z], Avail (cz :: bank) (canon fullMask u) := by
        intro u hu; rcases List.mem_append.mp hu with hu | hu
        · exact avail_weaken (fun a ha => List.mem_cons_of_mem _ ha) (hw u hu)
        · rw [List.mem_singleton.mp hu]; exact Or.inr List.mem_cons_self
      obtain ⟨vs, hlen, hbd, hall⟩ := ih hgs (w ++ [z]) (cz :: bank) hw'
      have hbc : binaryCost (g :: gs) = binaryCost gs + 1 := by
        unfold binaryCost; simp [hbin]
      refine ⟨cz :: vs, by simp only [List.length_cons, hbc]; omega, ⟨hgate, hbd⟩, ?_⟩
      intro u hu
      exact avail_weaken (fun a ha => by simp only [List.mem_append, List.mem_cons] at ha ⊢; tauto) (hall u hu)

theorem foldl_evalBit (gs : List Gate) (hg : ∀ g ∈ gs, legal g) (w : List Nat) {k : Nat} (hk : k < 64) :
    gs.foldl stepBool (w.map (evalBit k)) =
      (gs.foldl (fun acc g => acc ++ [actionWord acc g]) w).map (evalBit k) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    rw [actionWord_spec w g (hg g List.mem_cons_self) hk]
    exact ih (fun x hx => hg x (List.mem_cons_of_mem _ hx)) (w ++ [actionWord w g])

theorem rawVars_ofFn (x : Fin 6 → Bool) :
    List.ofFn x = rawVars.map (evalBit (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0)) := by
  have hx : ∀ (b0 b1 b2 b3 b4 b5 : Bool),
      [b0, b1, b2, b3, b4, b5] =
      rawVars.map (evalBit ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
        (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0))) := by
    decide +kernel
  have hsum : (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) =
      (if x 0 then 1 else 0) + (if x 1 then 2 else 0) + (if x 2 then 4 else 0) +
      (if x 3 then 8 else 0) + (if x 4 then 16 else 0) + (if x 5 then 32 else 0) := by
    simp [Fin.sum_univ_six]
  rw [hsum, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  exact hx (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

theorem sum_bits_6 (n : Nat) (hn : n < 64) :
    (∑ i : Fin 6, if n.testBit i.val then 2 ^ (i : Nat) else 0) = n := by
  simp only [Fin.sum_univ_six, Fin.val_zero, Fin.val_one, Fin.val_two]
  change (if n.testBit 0 then 1 else 0) + (if n.testBit 1 then 2 else 0) +
    (if n.testBit 2 then 4 else 0) + (if n.testBit 3 then 8 else 0) +
    (if n.testBit 4 then 16 else 0) + (if n.testBit 5 then 32 else 0) = n
  revert n; decide +kernel

theorem binaryCost_from_lowerBin (target k : Nat)
    (hlow : LowerBin fullMask rootStock (canon fullMask target) k)
    (C : Circuit) (hfan : FanInTwo C)
    (hC : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
      Nat.testBit target (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0)) :
    k ≤ binaryCost C.gates := by
  have hleg : ∀ g ∈ C.gates, legal g := by
    intro g hg
    obtain ⟨hop, hlen⟩ := hfan g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    exact ⟨hop, hlen⟩
  obtain ⟨vs, hvlen, hvbd, hvhit⟩ := compileBin_aux C.gates hleg rawVars rootStock rawVars_avail
  set finalW := C.gates.foldl (fun acc g => acc ++ [actionWord acc g]) rawVars
  have hout_eq : finalW.getD C.output 0 &&& fullMask = target &&& fullMask := by
    apply Nat.eq_of_testBit_eq; intro k
    by_cases hk : k < 64
    · have hfm := fullMask_bit hk
      simp only [Nat.testBit_and, hfm, Bool.and_true]
      let x : Fin 6 → Bool := fun i => k.testBit i.val
      have hxidx : (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) = k := sum_bits_6 k hk
      have h1 := hC x
      rw [hxidx, rawVars_ofFn x, hxidx] at h1
      change (C.gates.foldl stepBool (rawVars.map (evalBit k))).getD C.output false = target.testBit k at h1
      rw [foldl_evalBit C.gates hleg rawVars hk, readBit] at h1
      exact h1
    · have hfm0 : fullMask.testBit k = false := by
        rw [fullMask_eq, Nat.testBit_two_pow_sub_one]; simp [hk]
      simp [Nat.testBit_and, hfm0]
  have hout_avail : Avail (vs ++ rootStock) (canon fullMask target) := by
    rw [← canon_land fullMask target, ← hout_eq, canon_land]
    by_cases hi : C.output < finalW.length
    · exact hvhit _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi])
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi), canon_zero]; exact Or.inl rfl
  have hge := hlow vs hvbd hout_avail
  omega

def memN (z : Nat) (l : List Nat) : Bool :=
  List.rec false (fun w _ ih => Bool.rec ih true (Nat.beq z w)) l

theorem memN_eq (z : Nat) (l : List Nat) : memN z l = l.contains z := by
  apply Bool.eq_iff_iff.mpr
  rw [List.contains_iff_mem]
  induction l with
  | nil => simp [memN]
  | cons w ws ih =>
    change Bool.rec (memN z ws) true (Nat.beq z w) = true ↔ z ∈ w :: ws
    cases h : Nat.beq z w
    · have hne : z ≠ w := ne_of_beq_false h
      simp [ih, hne]
    · have heq : z = w := Nat.eq_of_beq_eq_true h
      simp [heq]

def allN (p : Nat → Bool) (l : List Nat) : Bool :=
  List.rec true (fun w _ ih => Bool.rec false ih (p w)) l

theorem allN_eq (p : Nat → Bool) (l : List Nat) : allN p l = l.all p := by
  induction l with
  | nil => rfl
  | cons w ws ih =>
    change Bool.rec false (allN p ws) (p w) = (p w && ws.all p)
    rw [ih]; cases p w <;> rfl

def lenN (l : List Nat) : Nat :=
  List.rec 0 (fun _ _ ih => Nat.add ih 1) l

theorem lenN_eq (l : List Nat) : lenN l = l.length := by
  induction l with
  | nil => rfl
  | cons _ ws ih => change Nat.add (lenN ws) 1 = ws.length + 1; rw [ih]

def appN (l r : List Nat) : List Nat :=
  List.rec r (fun w _ ih => w :: ih) l

theorem appN_eq (l r : List Nat) : appN l r = l ++ r := by
  induction l with
  | nil => rfl
  | cons w ws ih => change w :: appN ws r = w :: (ws ++ r); rw [ih]

def revAccN {α : Type} (l acc : List α) : List α :=
  (List.rec (motive := fun _ => List α → List α) (fun a => a) (fun w _ ih a => ih (w :: a)) l) acc

theorem revAccN_eq {α : Type} (l acc : List α) : revAccN l acc = l.reverse ++ acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons w ws ih =>
    change revAccN ws (w :: acc) = (w :: ws).reverse ++ acc
    rw [ih, List.reverse_cons, List.append_assoc]; rfl

def getDN (l : List Nat) (i : Nat) : Nat :=
  (List.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun w _ ih k => Nat.rec w (fun m _ => ih m) k) l) i

theorem getDN_eq (l : List Nat) (i : Nat) : getDN l i = l.getD i 0 := by
  induction l generalizing i with
  | nil => rfl
  | cons w ws ih =>
    cases i with
    | zero => rfl
    | succ m => change getDN ws m = (w :: ws).getD (m + 1) 0; rw [ih]; rfl

def eqListN (l1 : List Nat) : List Nat → Bool :=
  List.rec
    (fun l2 => List.rec true (fun _ _ _ => false) l2)
    (fun x _ ih l2 => List.rec false (fun y ys _ => Bool.rec false (ih ys) (Nat.beq x y)) l2) l1

theorem eqListN_eq (l1 l2 : List Nat) : eqListN l1 l2 = (l1 == l2) := by
  induction l1 generalizing l2 with
  | nil => cases l2 <;> rfl
  | cons x xs ih =>
    cases l2 with
    | nil => rfl
    | cons y ys =>
      change Bool.rec false (eqListN xs ys) (Nat.beq x y) = ((x :: xs) == (y :: ys))
      rw [ih]
      by_cases h : x = y
      · subst h; simp [Nat.beq_refl]
      · have h1 : Nat.beq x y = false := beq_false_ne h
        have h2 : (x == y) = false := beq_false_of_ne h
        simp [h1, h2]

def canonF (mask w : Nat) : Nat :=
  let v := Nat.land w mask
  Bool.rec
    (Bool.rec
      (let iv := Nat.xor mask v
       Bool.rec iv v (Nat.blt v iv))
      0 (Nat.beq v mask))
    0 (Nat.beq v 0)

theorem canonF_eq (mask w : Nat) : canonF mask w = canon mask w := by
  unfold canonF canon bsel; dsimp only
  change (Bool.rec (Bool.rec (Bool.rec (mask ^^^ (w &&& mask)) (w &&& mask) ((w &&& mask).blt (mask ^^^ (w &&& mask)))) 0 ((w &&& mask).beq mask)) 0 ((w &&& mask).beq 0) : Nat) = _
  cases Nat.beq (w &&& mask) 0 <;> cases Nat.beq (w &&& mask) mask <;> rfl

def binOpF (mask op a b : Nat) : Nat :=
  Bool.rec
    (Bool.rec
      (Bool.rec (canonF mask (Nat.land (Nat.xor mask a) b))
        (canonF mask (Nat.land a (Nat.xor mask b))) (Nat.beq op 2))
      (canonF mask (Nat.lor a b)) (Nat.beq op 1))
    (canonF mask (Nat.land a b)) (Nat.beq op 0)

theorem binOpF_eq (mask op a b : Nat) : binOpF mask op a b = binOp mask op a b := by
  unfold binOpF binOp bsel
  simp only [canonF_eq]
  cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> rfl

def dagPartF (ws : List Nat) : Nat → Nat → Bool :=
  List.rec
    (fun p n => Bool.rec (Nat.beq n 0) true (Nat.beq p 0))
    (fun w _ rest p n =>
      Bool.rec
        (Bool.rec
          (forceW (Nat.land p w) (fun up =>
            forceW (Nat.land n w) (fun down =>
              Bool.rec false
                (forceW (Nat.xor p up) (fun offP =>
                  forceW (Nat.xor n down) (rest offP)))
                (rest up down))))
          true (Nat.beq n 0))
        true (Nat.beq p 0)) ws

theorem dagPartF_eq (ws : List Nat) (p n : Nat) : dagPartF ws p n = dagPart ws p n := by
  induction ws generalizing p n with
  | nil =>
    change Bool.rec (Nat.beq n 0) true (Nat.beq p 0) = (Nat.beq p 0 || Nat.beq n 0)
    cases Nat.beq p 0 <;> rfl
  | cons w ws ih =>
    change Bool.rec (Bool.rec (forceW (Nat.land p w) (fun up =>
      forceW (Nat.land n w) (fun down =>
        Bool.rec false (forceW (Nat.xor p up) (fun offP => forceW (Nat.xor n down) (dagPartF ws offP)))
          (dagPartF ws up down)))) true (Nat.beq n 0)) true (Nat.beq p 0) =
      ((Nat.beq p 0 || Nat.beq n 0) || forceW (p &&& w) (fun up =>
        forceW (n &&& w) (fun down => dagPart ws up down &&
          forceW (p ^^^ up) (fun offP => forceW (n ^^^ down) (dagPart ws offP)))))
    simp only [forceW_eq]
    cases Nat.beq p 0
    · cases Nat.beq n 0
      · change Bool.rec false (dagPartF ws _ _) (dagPartF ws _ _) = (dagPart ws _ _ && dagPart ws _ _)
        rw [ih, ih]; cases dagPart ws (p &&& w) (n &&& w) <;> rfl
      · rfl
    · rfl

def flatCountF (cut : Nat) (ws : List Nat) : Nat :=
  List.rec 0 (fun w _ cnt =>
    let v := Nat.land w cut
    Bool.rec (Bool.rec cnt (Nat.add cnt 1) (Nat.beq v cut)) (Nat.add cnt 1) (Nat.beq v 0)) ws

theorem flatCountF_eq (cut : Nat) (ws : List Nat) : flatCountF cut ws = flatCount cut ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change Bool.rec (Bool.rec (flatCountF cut ws) (Nat.add (flatCountF cut ws) 1) (Nat.beq (Nat.land w cut) cut))
      (Nat.add (flatCountF cut ws) 1) (Nat.beq (Nat.land w cut) 0) =
      bsel (Nat.beq (canon cut w) 0) (flatCount cut ws + 1) (flatCount cut ws)
    rw [ih]
    rcases canon_cases cut w with ⟨h0, h1 | h2⟩ | ⟨hne, _⟩
    · have hb : Nat.beq (Nat.land w cut) 0 = true := Nat.beq_eq.mpr h1
      rw [h0, hb, Nat.beq_refl]; rfl
    · have hb : Nat.beq (Nat.land w cut) cut = true := Nat.beq_eq.mpr h2
      rw [h0, hb, Nat.beq_refl]; cases Nat.beq (Nat.land w cut) 0 <;> rfl
    · have h1 : Nat.beq (Nat.land w cut) 0 = false := beq_false_ne (fun e => by
        change w &&& cut = 0 at e; exact hne (by unfold canon; dsimp only; rw [e]; simp [bsel]))
      have h2 : Nat.beq (Nat.land w cut) cut = false := beq_false_ne (fun e => by
        change w &&& cut = cut at e; exact hne (by unfold canon; dsimp only; rw [e]; simp [bsel]))
      rw [h1, h2, beq_false_ne hne]; rfl

def availBF (bank : List Nat) (w : Nat) : Bool :=
  Bool.rec (memN w bank) true (Nat.beq w 0)

theorem availBF_eq (bank : List Nat) (w : Nat) : availBF bank w = availB bank w := by
  unfold availBF availB; rw [memN_eq]; cases Nat.beq w 0 <;> rfl

def recipeGateBinF (cut : Nat) (bank : List Nat) (vc ac bc : Nat) : Bool :=
  Bool.rec false
    (Bool.rec false
      (Bool.rec
        (Bool.rec
          (Bool.rec (Nat.beq vc (binOpF cut 3 ac bc)) true (Nat.beq vc (binOpF cut 2 ac bc)))
          true (Nat.beq vc (binOpF cut 1 ac bc)))
        true (Nat.beq vc (binOpF cut 0 ac bc)))
      (availBF bank bc))
    (availBF bank ac)

theorem recipeGateBinF_eq (cut : Nat) (bank : List Nat) (vc ac bc : Nat) :
    recipeGateBinF cut bank vc ac bc = recipeGateBin cut bank vc ac bc := by
  unfold recipeGateBinF recipeGateBin
  simp only [availBF_eq, binOpF_eq]
  cases availB bank ac <;> cases availB bank bc <;>
    cases Nat.beq vc (binOp cut 0 ac bc) <;> cases Nat.beq vc (binOp cut 1 ac bc) <;>
    cases Nat.beq vc (binOp cut 2 ac bc) <;> cases Nat.beq vc (binOp cut 3 ac bc) <;> rfl

def addUniqF (w : Nat) (l : List Nat) : List Nat :=
  Bool.rec (w :: l) l (memN w l)

theorem addUniqF_eq (w : Nat) (l : List Nat) : addUniqF w l = addUniq w l := by
  unfold addUniqF addUniq; rw [memN_eq]; cases l.contains w <;> rfl

def recipeStartF (cut : Nat) (stock ws : List Nat) : List Nat :=
  List.rec [] (fun w _ acc =>
    let v := canonF cut w
    Bool.rec (addUniqF v acc) acc (availBF stock v)) ws

theorem recipeStartF_eq (cut : Nat) (stock ws : List Nat) : recipeStartF cut stock ws = recipeStart cut stock ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change Bool.rec (addUniqF (canonF cut w) (recipeStartF cut stock ws)) (recipeStartF cut stock ws) (availBF stock (canonF cut w)) =
      (if availB stock (canon cut w) then recipeStart cut stock ws else addUniq (canon cut w) (recipeStart cut stock ws))
    rw [ih, canonF_eq, availBF_eq, addUniqF_eq]; cases availB stock (canon cut w) <;> rfl

def recipeCloseF (cut : Nat) (stock : List Nat) (hist : List (Nat × Nat × Nat)) (needed : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun acc => acc)
    (fun (w, a, b) _ next acc =>
      let v := canonF cut w
      Bool.rec (next acc)
        (let va := canonF cut a
         let vb := canonF cut b
         let acc1 := Bool.rec (addUniqF va acc) acc (availBF stock va)
         let acc2 := Bool.rec (addUniqF vb acc1) acc1 (availBF stock vb)
         next acc2)
        (memN v acc)) hist needed

theorem recipeCloseF_eq (cut : Nat) (stock : List Nat) (hist : List (Nat × Nat × Nat)) (needed : List Nat) :
    recipeCloseF cut stock hist needed = recipeClose cut stock hist needed := by
  induction hist generalizing needed with
  | nil => rfl
  | cons rec hist ih =>
    obtain ⟨w, a, b⟩ := rec
    have hL : recipeCloseF cut stock ((w, a, b) :: hist) needed =
        Bool.rec (recipeCloseF cut stock hist needed)
          (let va := canonF cut a; let vb := canonF cut b
           let acc1 := Bool.rec (addUniqF va needed) needed (availBF stock va)
           let acc2 := Bool.rec (addUniqF vb acc1) acc1 (availBF stock vb)
           recipeCloseF cut stock hist acc2)
          (memN (canonF cut w) needed) := rfl
    have hR : recipeClose cut stock ((w, a, b) :: hist) needed =
        (if needed.contains (canon cut w) then
          let va := canon cut a; let vb := canon cut b
          let acc1 := if availB stock va then needed else addUniq va needed
          let acc2 := if availB stock vb then acc1 else addUniq vb acc1
          recipeClose cut stock hist acc2
        else recipeClose cut stock hist needed) := rfl
    rw [hL, hR]; dsimp only
    simp only [canonF_eq, memN_eq, availBF_eq, addUniqF_eq]
    cases needed.contains (canon cut w)
    · exact ih needed
    · dsimp only; rw [ih]
      cases availB stock (canon cut a) <;> cases availB stock (canon cut b) <;> rfl

def replayRecF (cut : Nat) (needed : List Nat) (hist : List (Nat × Nat × Nat)) (bank : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun _ => [])
    (fun (w, a, b) _ next bank =>
      let v := canonF cut w
      Bool.rec (next bank)
        (Bool.rec
          (Bool.rec (next bank) (v :: next (v :: bank))
            (recipeGateBinF cut bank v (canonF cut a) (canonF cut b)))
          (next bank) (availBF bank v))
        (memN v needed)) hist bank

theorem replayRecF_eq (cut : Nat) (needed : List Nat) (hist : List (Nat × Nat × Nat)) (bank : List Nat) :
    replayRecF cut needed hist bank = replayRec cut needed hist bank := by
  induction hist generalizing bank with
  | nil => rfl
  | cons rec hist ih =>
    obtain ⟨w, a, b⟩ := rec
    have hL : replayRecF cut needed ((w, a, b) :: hist) bank =
        let v := canonF cut w
        Bool.rec (replayRecF cut needed hist bank)
          (Bool.rec
            (Bool.rec (replayRecF cut needed hist bank) (v :: replayRecF cut needed hist (v :: bank))
              (recipeGateBinF cut bank v (canonF cut a) (canonF cut b)))
            (replayRecF cut needed hist bank) (availBF bank v))
          (memN v needed) := rfl
    have hR : replayRec cut needed ((w, a, b) :: hist) bank =
        (let v := canon cut w
         if needed.contains v && !(availB bank v) && recipeGateBin cut bank v (canon cut a) (canon cut b) then
           v :: replayRec cut needed hist (v :: bank)
         else replayRec cut needed hist bank) := rfl
    rw [hL, hR]; dsimp only
    simp only [canonF_eq, memN_eq, availBF_eq, recipeGateBinF_eq]
    rw [ih bank, ih (canon cut w :: bank)]
    cases needed.contains (canon cut w) <;> cases availB bank (canon cut w) <;>
      cases recipeGateBin cut bank (canon cut w) (canon cut a) (canon cut b) <;> rfl

def boundClosesF (state : Nat × List Nat × List (Nat × Nat × Nat))
    (bound : Nat × List Nat × Nat × Nat) : Bool :=
  let (cut, stock, lower, _) := bound
  let (fuel, ws, hist) := state
  forceW (Nat.sub fuel (flatCountF cut ws)) (fun rem =>
    Bool.rec false
      (forceWs (recipeStartF cut stock ws) (fun start =>
        Bool.rec false
          (forceWs (recipeCloseF cut stock hist start) (fun needed =>
            Bool.rec false
              (forceWs (replayRecF cut needed (revAccN hist []) stock) (fun replay =>
                Bool.rec false
                  (allN (fun w => availBF (appN replay stock) (canonF cut w)) ws)
                  (Nat.blt (Nat.add (lenN replay) rem) lower)))
              (Nat.blt (Nat.add (lenN needed) rem) lower)))
          (Nat.blt (Nat.add (lenN start) rem) lower)))
      (Nat.blt rem lower))

theorem boundClosesF_eq {target : Nat} {state : Nat × List Nat × List (Nat × Nat × Nat)}
    {bound : Nat × List Nat × Nat × Nat}
    (hg : canon bound.1 target = bound.2.2.2) (hnz : bound.2.2.2 ≠ 0) :
    boundClosesF state bound = boundCloses target state bound := by
  obtain ⟨fuel, ws, hist⟩ := state
  obtain ⟨cut, stock, lower, bgoal⟩ := bound
  dsimp only at hg hnz
  unfold boundClosesF boundCloses
  simp only [forceW_eq, forceWs_eq, flatCountF_eq, recipeStartF_eq, recipeCloseF_eq,
    replayRecF_eq, revAccN_eq, List.append_nil, lenN_eq, allN_eq, appN_eq, availBF_eq, canonF_eq,
    hg, Nat.beq_refl, beq_false_ne hnz, Bool.not_false, Bool.and_true, Bool.true_and]
  cases Nat.blt (fuel - flatCount cut ws) lower
  · rfl
  · cases Nat.blt ((recipeStart cut stock ws).length + (fuel - flatCount cut ws)) lower
    · rfl
    · cases Nat.blt ((recipeClose cut stock hist (recipeStart cut stock ws)).length + (fuel - flatCount cut ws)) lower
      · rfl
      · cases Nat.blt ((replayRec cut (recipeClose cut stock hist (recipeStart cut stock ws)) hist.reverse stock).length + (fuel - flatCount cut ws)) lower <;> rfl

def knownClosesF (bounds : List (Nat × List Nat × Nat × Nat))
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  List.rec false (fun b _ rest => Bool.rec rest true (boundClosesF state b)) bounds

theorem knownClosesF_eq {target : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    (hgoals : ∀ b ∈ bounds, canon b.1 target = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    knownClosesF bounds state = knownCloses target bounds state := by
  induction bounds with
  | nil => rfl
  | cons b bs ih =>
    change Bool.rec (knownClosesF bs state) true (boundClosesF state b) =
      (boundCloses target state b || knownCloses target bs state)
    have h0 := hgoals b List.mem_cons_self
    rw [boundClosesF_eq h0.1 h0.2, ih (fun x hx => hgoals x (List.mem_cons_of_mem _ hx))]
    cases boundCloses target state b <;> rfl

def insertSortedF (x : Nat) (l : List Nat) : List Nat :=
  List.rec [x] (fun y ys ih => Bool.rec (y :: ih) (x :: y :: ys) (Nat.ble x y)) l

theorem insertSortedF_eq (x : Nat) (l : List Nat) : insertSortedF x l = insertSorted x l := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    change Bool.rec (y :: insertSortedF x ys) (x :: y :: ys) (Nat.ble x y) =
      bsel (Nat.ble x y) (x :: y :: ys) (y :: insertSorted x ys)
    rw [ih]; cases Nat.ble x y <;> rfl

def dropValF (drop : Bool) (x : Nat) (l : List Nat) : List Nat :=
  Bool.rec l (List.rec [] (fun y _ ih => Bool.rec (y :: ih) ih (Nat.beq y x)) l) drop

theorem dropValF_eq (drop : Bool) (x : Nat) (l : List Nat) : dropValF drop x l = dropVal drop x l := by
  cases drop
  · rfl
  · induction l with
    | nil => rfl
    | cons y ys ih =>
      change Bool.rec (y :: dropValF true x ys) (dropValF true x ys) (Nat.beq y x) =
        bsel (Nat.beq y x) (dropVal true x ys) (y :: dropVal true x ys)
      rw [ih]; cases Nat.beq y x <;> rfl

def subsetWordsF (stock : List Nat) (bits : Nat) : List Nat :=
  (List.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun w _ ih b =>
      let rest := ih (Nat.shiftRight b 1)
      Bool.rec rest (insertSortedF w rest) (Nat.beq (Nat.land b 1) 1)) stock) bits

theorem subsetWordsF_eq (stock : List Nat) (bits : Nat) : subsetWordsF stock bits = subsetWords stock bits := by
  induction stock generalizing bits with
  | nil => rfl
  | cons x xs ih =>
    change Bool.rec (subsetWordsF xs (Nat.shiftRight bits 1))
      (insertSortedF x (subsetWordsF xs (Nat.shiftRight bits 1))) (Nat.beq (Nat.land bits 1) 1) =
      bsel (Nat.beq (bits &&& 1) 1) (insertSorted x (subsetWords xs (bits >>> 1))) (subsetWords xs (bits >>> 1))
    rw [ih, insertSortedF_eq]; cases Nat.beq (bits &&& 1) 1 <;> rfl

def childStateF (mask token : Nat) (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  let (fuel, ws, hist) := state
  let keep := Nat.land token 3
  let op := Nat.land (Nat.shiftRight token 2) 3
  let b := Nat.land (Nat.shiftRight token 4) 15
  let a := Nat.shiftRight token 8
  Bool.rec
    (Bool.rec none
      (Bool.rec none
        (let x := getDN ws a
         let y := getDN ws b
         let z := binOpF mask op x y
         Bool.rec
           (Bool.rec
             (let keepA := Nat.beq (Nat.land keep 1) 1
              let keepB := Nat.beq (Nat.land (Nat.shiftRight keep 1) 1) 1
              let rest := dropValF (Bool.rec true false keepA) x (dropValF (Bool.rec true false keepB) y ws)
              some (Nat.sub fuel 1, insertSortedF z rest, (z, x, y) :: hist))
             none (memN z ws))
           none (Nat.beq z 0))
        (Nat.blt b (lenN ws)))
      (Nat.blt a b))
    none (Nat.beq fuel 0)

theorem childStateF_eq (mask token : Nat) (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    childStateF mask token state = childState mask token state := by
  obtain ⟨fuel, ws, hist⟩ := state
  unfold childStateF childState
  simp only [lenN_eq, getDN_eq, binOpF_eq, memN_eq, dropValF_eq, insertSortedF_eq]
  cases Nat.beq fuel 0
  · cases Nat.blt (token >>> 8) ((token >>> 4) &&& 15)
    · rfl
    · cases Nat.blt ((token >>> 4) &&& 15) ws.length
      · rfl
      · cases Nat.beq (binOp mask ((token >>> 2) &&& 3) (ws.getD (token >>> 8) 0) (ws.getD ((token >>> 4) &&& 15) 0)) 0
        · cases ws.contains (binOp mask ((token >>> 2) &&& 3) (ws.getD (token >>> 8) 0) (ws.getD ((token >>> 4) &&& 15) 0))
          · cases Nat.beq ((token &&& 3) &&& 1) 1 <;> cases Nat.beq (((token &&& 3) >>> 1) &&& 1) 1 <;> rfl
          · rfl
        · rfl
  · rfl

def dagTraceF (mask : Nat) (stock : List Nat) (fuel : Nat) (forest : Nat → Nat × Nat) (i : Nat) :
    Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
    (fun _ prev j =>
      let (parent, token) := forest j
      Bool.rec
        (match prev (Nat.sub parent 1) with
         | none => none
         | some st => childStateF mask token st)
        (Bool.rec none (some (fuel, subsetWordsF stock token, []))
          (Nat.blt token (Nat.shiftLeft 1 (lenN stock))))
        (Nat.beq parent 0)) (Nat.add fuel 1)) i

theorem dagTraceF_eq (mask : Nat) (stock : List Nat) (fuel : Nat) (forest : Nat → Nat × Nat) (i : Nat) :
    dagTraceF mask stock fuel forest i = dagTrace mask stock fuel forest i := by
  unfold dagTraceF dagTrace
  suffices ∀ steps j,
      (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
        (fun _ prev k =>
          let (parent, token) := forest k
          Bool.rec
            (match prev (Nat.sub parent 1) with
             | none => none
             | some st => childStateF mask token st)
            (Bool.rec none (some (fuel, subsetWordsF stock token, []))
              (Nat.blt token (Nat.shiftLeft 1 (lenN stock))))
            (Nat.beq parent 0)) steps) j =
      (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
        (fun _ prev k =>
          let (parent, token) := forest k
          if Nat.beq parent 0 then
            if Nat.blt token (2 ^ stock.length) then some (rootState stock fuel token) else none
          else (prev (parent - 1)).bind (childState mask token)) steps) j from
    this (fuel + 1) i
  intro steps
  induction steps with
  | zero => intro j; rfl
  | succ n ih =>
    intro j
    dsimp only
    have hpow : Nat.shiftLeft 1 (lenN stock) = 2 ^ stock.length := by
      rw [lenN_eq]; change 1 <<< stock.length = _; rw [Nat.shiftLeft_eq, Nat.one_mul]
    cases Nat.beq (forest j).1 0
    · dsimp only
      rw [ih]
      cases (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
        (fun _ prev k =>
          if Nat.beq (forest k).1 0 then
            if Nat.blt (forest k).2 (2 ^ stock.length) then some (rootState stock fuel (forest k).2) else none
          else (prev ((forest k).1 - 1)).bind (childState mask (forest k).2)) n) ((forest j).1 - 1)
      · rfl
      · exact childStateF_eq mask (forest j).2 _
    · dsimp only
      rw [hpow, subsetWordsF_eq]
      cases Nat.blt (forest j).2 (2 ^ stock.length) <;> rfl

def dagLocalF (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  let (fuel, ws, _) := state
  Bool.rec
    (Bool.rec true
      (knownClosesF bounds state)
      (dagPartF ws goal (Nat.xor mask goal)))
    true (Nat.blt (Nat.add fuel 1) (lenN ws))

theorem dagLocalF_eq {mask goal : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    (hgoals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    dagLocalF mask goal bounds state = dagLocal mask goal bounds state := by
  obtain ⟨fuel, ws, hist⟩ := state
  unfold dagLocalF dagLocal; dsimp only
  rw [lenN_eq, dagPartF_eq, knownClosesF_eq hgoals]
  cases Nat.blt (fuel + 1) ws.length <;> cases dagPart ws goal (mask ^^^ goal) <;> rfl

def dagRefF (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (links : Nat → Nat → Option Nat) (parent token : Nat)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  match links parent token with
  | none => false
  | some dest =>
    Bool.rec false
      (match states dest with
       | none => false
       | some saved => Bool.rec false (eqListN saved.2.1 state.2.1) (Nat.beq saved.1 state.1))
      (Nat.blt dest count)

theorem dagRefF_eq (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (links : Nat → Nat → Option Nat) (parent token : Nat)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    dagRefF count states links parent token state = dagRef count states links parent token state := by
  unfold dagRefF dagRef
  cases links parent token with
  | none => rfl
  | some dest =>
    dsimp only
    cases Nat.blt dest count
    · rfl
    · dsimp only
      cases states dest with
      | none => rfl
      | some saved =>
        dsimp only
        rw [eqListN_eq]; cases Nat.beq saved.1 state.1 <;> rfl

def treeBlockF (lo hi : Nat) (f : Nat → Bool) : Bool :=
  (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
    (fun _ next a b =>
      forceW a (fun aa => forceW b (fun bb =>
        Bool.rec true
          (forceW (Nat.shiftRight (Nat.add aa bb) 1) (fun m =>
            Bool.rec (Bool.rec false (next m bb) (next aa m)) (f aa) (Nat.beq aa m)))
          (Nat.blt aa bb)))) (Nat.add (Nat.sub hi lo) 1)) lo hi

theorem treeBlockF_eq (lo hi : Nat) (f : Nat → Bool) : treeBlockF lo hi f = treeBlock lo hi f := by
  unfold treeBlockF treeBlock
  simp only [forceW_eq]
  suffices ∀ steps a b,
      (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
        (fun _ next x y =>
          Bool.rec true
            (let m := Nat.shiftRight (Nat.add x y) 1
             Bool.rec (Bool.rec false (next m y) (next x m)) (f x) (Nat.beq x m))
            (Nat.blt x y)) steps) a b =
      (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
        (fun _ next x y =>
          if Nat.blt x y then
            let m := (x + y) / 2
            if Nat.beq x m then f x else next x m && next m y
          else true) steps) a b from
    this (hi - lo + 1) lo hi
  intro steps
  induction steps with
  | zero => intro a b; rfl
  | succ s ih =>
    intro a b
    dsimp only
    have hdiv : Nat.shiftRight (Nat.add a b) 1 = (a + b) / 2 := by
      change (a + b) >>> 1 = (a + b) / 2; rw [Nat.shiftRight_eq_div_pow]
    rw [hdiv]
    cases Nat.blt a b
    · rfl
    · cases Nat.beq a ((a + b) / 2)
      · rw [ih, ih]
        change Bool.rec false _ _ = (_ && _)
        cases (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true) _ s) a ((a + b) / 2) <;> rfl
      · rfl

def dagCheckChildrenF (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  let (fuel, ws, hist) := state
  let n := lenN ws
  Bool.rec
    (Bool.rec
      (Bool.rec false
        (treeBlockF 0 n (fun a =>
          let x := getDN ws a
          treeBlockF (Nat.add a 1) n (fun b =>
            let y := getDN ws b
            treeBlockF 0 4 (fun op =>
              forceW (binOpF mask op x y) (fun z =>
                Bool.rec
                  (Bool.rec
                    (treeBlockF 0 4 (fun keep =>
                      let keepA := Nat.beq (Nat.land keep 1) 1
                      let keepB := Nat.beq (Nat.land (Nat.shiftRight keep 1) 1) 1
                      let newLen := Nat.add (Nat.add (Nat.sub n 1) (Bool.rec 0 1 keepA)) (Bool.rec 0 1 keepB)
                      Bool.rec
                        (forceWs (insertSortedF z (dropValF (Bool.rec true false keepA) x (dropValF (Bool.rec true false keepB) y ws))) (fun ws' =>
                          let ch := (Nat.sub fuel 1, ws', (z, x, y) :: hist)
                          let tok := Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft a 4) b) 2) op) 2) keep
                          Bool.rec (dagLocalF mask goal bounds ch) true (ref tok ch)))
                        true (Nat.blt fuel newLen)))
                    true (memN z ws))
                  true (Nat.beq z 0))))))
        (Nat.blt n 17))
      true (Nat.beq fuel 0))
    false (memN goal ws)

theorem makeTokenF_eq (a b op keep : Nat) :
    Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft a 4) b) 2) op) 2) keep =
    makeToken a b op keep := by
  unfold makeToken
  change ((((a <<< 4) + b) <<< 2) + op) <<< 2 + keep = _
  simp only [Nat.shiftLeft_eq]

theorem dagCheckChildrenF_eq {mask goal : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    (hgoals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    dagCheckChildrenF mask goal bounds ref state = dagCheckChildren mask goal bounds ref state := by
  obtain ⟨fuel, ws, hist⟩ := state
  unfold dagCheckChildrenF dagCheckChildren; dsimp only
  simp only [lenN_eq, memN_eq, treeBlockF_eq]
  cases ws.contains goal
  · cases Nat.beq fuel 0
    · cases Nat.blt ws.length 17
      · rfl
      · dsimp only
        simp only [Bool.not_false, Bool.true_and, Bool.false_or]
        congr 1; funext a
        simp only [getDN_eq]
        congr 1; funext b
        congr 1; funext op
        simp only [binOpF_eq, forceW_eq]
        cases Nat.beq (binOp mask op (ws.getD a 0) (ws.getD b 0)) 0
        · cases ws.contains (binOp mask op (ws.getD a 0) (ws.getD b 0))
          · dsimp only; simp only [Bool.false_or]
            congr 1; funext keep
            simp only [insertSortedF_eq, dropValF_eq, forceWs_eq, makeTokenF_eq, dagLocalF_eq hgoals]
            cases Nat.beq (keep &&& 1) 1 <;> cases Nat.beq ((keep >>> 1) &&& 1) 1
            all_goals dsimp only
            all_goals simp only [Bool.false_eq_true, ite_true, ite_false, Bool.not_true, Bool.not_false]
            all_goals cases Nat.blt fuel _
            all_goals try rfl
            all_goals cases ref (makeToken a b op keep) _ <;> cases dagLocal mask goal bounds _ <;> rfl
          · rfl
        · rfl
    · rfl
  · rfl

def dagCheckNodeF (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (links : Nat → Nat → Option Nat) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some st => dagCheckChildrenF mask goal bounds (dagRefF count states links (Nat.add i 1)) st

theorem dagCheckNodeF_eq {mask goal : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    (hgoals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (links : Nat → Nat → Option Nat) (i : Nat) :
    dagCheckNodeF mask goal bounds count states links i = dagCheckNode mask goal bounds count states links i := by
  unfold dagCheckNodeF dagCheckNode
  cases states i with
  | none => rfl
  | some st =>
    have href : dagRefF count states links (Nat.add i 1) = dagRef count states links (i + 1) := by
      funext tok s; exact dagRefF_eq count states links (i + 1) tok s
    rw [href]; exact dagCheckChildrenF_eq hgoals _ st

def dagCheckRootsF (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (stock : List Nat) (fuel : Nat) : Bool :=
  treeBlockF 0 (Nat.shiftLeft 1 (lenN stock)) (fun token =>
    forceWs (subsetWordsF stock token) (fun ws =>
      let st := (fuel, ws, [])
      Bool.rec (dagLocalF mask goal bounds st) true (ref token st)))

theorem dagCheckRootsF_eq {mask goal : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    (hgoals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (stock : List Nat) (fuel : Nat) :
    dagCheckRootsF mask goal bounds ref stock fuel = dagCheckRoots mask goal bounds ref stock fuel := by
  unfold dagCheckRootsF dagCheckRoots
  have hpow : Nat.shiftLeft 1 (lenN stock) = 2 ^ stock.length := by
    rw [lenN_eq]; change 1 <<< stock.length = _; rw [Nat.shiftLeft_eq, Nat.one_mul]
  rw [hpow, treeBlockF_eq]
  congr 1; funext tok
  simp only [subsetWordsF_eq, forceWs_eq, dagLocalF_eq hgoals]
  cases ref tok (fuel, subsetWords stock tok, []) <;> cases dagLocal mask goal bounds (fuel, subsetWords stock tok, []) <;> rfl

def unpackF (data width idx : Nat) : Nat :=
  Nat.land (Nat.shiftRight data (Nat.mul idx width)) (Nat.sub (Nat.shiftLeft 1 width) 1)

def unpackForestF (data pBits tBits : Nat) : Nat → Nat × Nat := fun i =>
  let w := Nat.add pBits tBits
  let code := unpackF data w i
  (Nat.shiftRight code tBits, Nat.land code (Nat.sub (Nat.shiftLeft 1 tBits) 1))

def unpackLinksF (index data idxW sizeBits tokBits destBits steps : Nat) : Nat → Nat → Option Nat :=
  fun parent tok =>
    let entry := unpackF index idxW parent
    let sz := Nat.land entry (Nat.sub (Nat.shiftLeft 1 sizeBits) 1)
    let off := Nat.shiftRight entry sizeBits
    let w := Nat.add tokBits destBits
    (Nat.rec (motive := fun _ => Nat → Nat → Option Nat) (fun _ _ => none)
      (fun _ next lo hi =>
        Bool.rec none
          (let mid := Nat.shiftRight (Nat.add lo hi) 1
           let code := unpackF data w mid
           let key := Nat.land code (Nat.sub (Nat.shiftLeft 1 tokBits) 1)
           Bool.rec
             (Bool.rec (next (Nat.add mid 1) hi) (next lo mid) (Nat.blt tok key))
             (some (Nat.shiftRight code tokBits)) (Nat.beq tok key))
          (Nat.blt lo hi)) steps) off (Nat.add off sz)

theorem lowerDagF {mask goal fuel count : Nat} {stock : List Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {forest : Nat → Nat × Nat} {links : Nat → Nat → Option Nat}
    (hgm : Masked mask goal) (hgnz : goal ≠ 0)
    (hcs : stock.all (fun w => Nat.beq (canon mask w) w) = true)
    (snd : stock.Nodup)
    (hknown : KnownBin bounds) (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (hgoals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (hroots : dagCheckRootsF mask goal bounds
      (dagRefF count (dagTraceF mask stock fuel forest) links 0) stock fuel = true)
    (hnodes : ∀ i, 0 ≤ i → i < count → dagCheckNodeF mask goal bounds count
      (dagTraceF mask stock fuel forest) links i = true) :
    LowerBin mask stock goal (fuel + 1) := by
  have htr : dagTraceF mask stock fuel forest = dagTrace mask stock fuel forest := by
    funext i; exact dagTraceF_eq mask stock fuel forest i
  rw [htr] at hroots hnodes
  have hr : dagCheckRoots mask goal bounds (dagRef count (dagTrace mask stock fuel forest) links 0) stock fuel = true := by
    have href : dagRefF count (dagTrace mask stock fuel forest) links 0 = dagRef count (dagTrace mask stock fuel forest) links 0 := by
      funext t s; exact dagRefF_eq count _ links 0 t s
    rw [href, dagCheckRootsF_eq hgoals] at hroots; exact hroots
  have hn : ∀ i, 0 ≤ i → i < count → dagCheckNode mask goal bounds count (dagTrace mask stock fuel forest) links i = true := by
    intro i h1 h2
    have h := hnodes i h1 h2
    rwa [dagCheckNodeF_eq hgoals] at h
  exact lowerDag hgm hgnz hcs snd hknown hsub hr hn

theorem treeBlockF_at {lo hi : Nat} {f : Nat → Bool} (h : treeBlockF lo hi f = true) :
    ∀ {i : Nat}, lo ≤ i → i < hi → f i = true := by
  rw [treeBlockF_eq] at h; exact treeBlock_at h

def unpackLinkReadersF (index data : Nat → Nat) (sizeBits tokBits steps : Nat) : Nat → Nat → Option Nat :=
  fun parent tok =>
    forceW (index parent) (fun entry =>
      let sz := Nat.land entry (Nat.sub (Nat.shiftLeft 1 sizeBits) 1)
      let off := Nat.shiftRight entry sizeBits
      (Nat.rec (motive := fun _ => Nat → Nat → Option Nat) (fun _ _ => none)
        (fun _ next lo hi =>
          Bool.rec none
            (forceW (Nat.shiftRight (Nat.add lo hi) 1) (fun mid =>
              forceW (data mid) (fun code =>
                let key := Nat.land code (Nat.sub (Nat.shiftLeft 1 tokBits) 1)
                Bool.rec
                  (Bool.rec (next (Nat.add mid 1) hi) (next lo mid) (Nat.blt tok key))
                  (some (Nat.shiftRight code tokBits)) (Nat.beq tok key))))
            (Nat.blt lo hi)) steps) off (Nat.add off sz))

def forceCacheWords {α : Type} (ws : List Nat) (k : List Nat → α) : α :=
  (List.rec (motive := fun _ => (List Nat → α) → α) (fun k => k [])
    (fun w _ next k => forceW w (fun v => next (fun rest => k (v :: rest)))) ws) k

def forceCacheHistory {α : Type} (hs : List (Nat × Nat × Nat)) (k : List (Nat × Nat × Nat) → α) : α :=
  (List.rec (motive := fun _ => (List (Nat × Nat × Nat) → α) → α) (fun k => k [])
    (fun t _ next k => forceW t.1 (fun a => forceW t.2.1 (fun b => forceW t.2.2 (fun c =>
      next (fun rest => k ((a, b, c) :: rest)))))) hs) k

def m_20 : Nat := 0x55000000
def s_20 : List Nat := [0x11000000, 0x5000000]
def g_20 : Nat := 0x14000000
def bds_20 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_20 : KnownBin bds_20 := by intro b hb; simp [bds_20] at hb
theorem sub_20 : ∀ b ∈ bds_20, m_20 &&& b.1 = b.1 := by intro b hb; simp [bds_20] at hb
theorem gl_20 : ∀ b ∈ bds_20, canon b.1 g_20 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_20] at hb
def forestCodes_20_leaf_0 (j : Nat) : Nat := unpackF 0x3 3 (Nat.sub j 0)
def forestCodes_20 (j : Nat) : Nat := forceW j (fun q => forestCodes_20_leaf_0 q)
def f_20 (j : Nat) : Nat × Nat := forceW (forestCodes_20 j) (fun code => (Nat.shiftRight code 2, Nat.land code (Nat.sub (Nat.shiftLeft 1 2) 1)))
def linkIndex_20_leaf_0 (j : Nat) : Nat := unpackF 0x9 2 (Nat.sub j 0)
def linkIndex_20 (j : Nat) : Nat := forceW j (fun q => linkIndex_20_leaf_0 q)
def linkData_20_leaf_0 (j : Nat) : Nat := unpackF 0x3 3 (Nat.sub j 0)
def linkData_20 (j : Nat) : Nat := forceW j (fun q => linkData_20_leaf_0 q)
def l_20 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_20 linkData_20 1 2 2 p t))
set_option maxHeartbeats 0 in
theorem rc_20 : dagCheckRootsF m_20 g_20 bds_20 (dagRefF 1 (dagTraceF m_20 s_20 2 f_20) l_20 0) s_20 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_0 : treeBlockF 0 1 (dagCheckNodeF m_20 g_20 bds_20 1 (dagTraceF m_20 s_20 2 f_20) l_20) = true := by decide +kernel
theorem nc_20 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_20 g_20 bds_20 1 (dagTraceF m_20 s_20 2 f_20) l_20) k = true := (fun _ h1 h2 => treeBlockF_at nb_20_0 h1 h2)
theorem lb_20 : LowerBin m_20 s_20 g_20 3 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_20 sub_20 gl_20 rc_20 nc_20

def m_46 : Nat := 0x5000500000000
def s_46 : List Nat := [0x1000100000000, 0x500000000]
def g_46 : Nat := 0x1000400000000
def bds_46 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_46 : KnownBin bds_46 := by intro b hb; simp [bds_46] at hb
theorem sub_46 : ∀ b ∈ bds_46, m_46 &&& b.1 = b.1 := by intro b hb; simp [bds_46] at hb
theorem gl_46 : ∀ b ∈ bds_46, canon b.1 g_46 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_46] at hb
def forestCodes_46_leaf_0 (j : Nat) : Nat := unpackF 0x3 3 (Nat.sub j 0)
def forestCodes_46 (j : Nat) : Nat := forceW j (fun q => forestCodes_46_leaf_0 q)
def f_46 (j : Nat) : Nat × Nat := forceW (forestCodes_46 j) (fun code => (Nat.shiftRight code 2, Nat.land code (Nat.sub (Nat.shiftLeft 1 2) 1)))
def linkIndex_46_leaf_0 (j : Nat) : Nat := unpackF 0x9 2 (Nat.sub j 0)
def linkIndex_46 (j : Nat) : Nat := forceW j (fun q => linkIndex_46_leaf_0 q)
def linkData_46_leaf_0 (j : Nat) : Nat := unpackF 0x3 3 (Nat.sub j 0)
def linkData_46 (j : Nat) : Nat := forceW j (fun q => linkData_46_leaf_0 q)
def l_46 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_46 linkData_46 1 2 2 p t))
set_option maxHeartbeats 0 in
theorem rc_46 : dagCheckRootsF m_46 g_46 bds_46 (dagRefF 1 (dagTraceF m_46 s_46 2 f_46) l_46 0) s_46 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_46_0 : treeBlockF 0 1 (dagCheckNodeF m_46 g_46 bds_46 1 (dagTraceF m_46 s_46 2 f_46) l_46) = true := by decide +kernel
theorem nc_46 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_46 g_46 bds_46 1 (dagTraceF m_46 s_46 2 f_46) l_46) k = true := (fun _ h1 h2 => treeBlockF_at nb_46_0 h1 h2)
theorem lb_46 : LowerBin m_46 s_46 g_46 3 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_46 sub_46 gl_46 rc_46 nc_46

def m_55 : Nat := 0x50005000000000
def s_55 : List Nat := [0x10001000000000, 0x5000000000]
def g_55 : Nat := 0x10004000000000
def bds_55 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_55 : KnownBin bds_55 := by intro b hb; simp [bds_55] at hb
theorem sub_55 : ∀ b ∈ bds_55, m_55 &&& b.1 = b.1 := by intro b hb; simp [bds_55] at hb
theorem gl_55 : ∀ b ∈ bds_55, canon b.1 g_55 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_55] at hb
def forestCodes_55_leaf_0 (j : Nat) : Nat := unpackF 0x3 3 (Nat.sub j 0)
def forestCodes_55 (j : Nat) : Nat := forceW j (fun q => forestCodes_55_leaf_0 q)
def f_55 (j : Nat) : Nat × Nat := forceW (forestCodes_55 j) (fun code => (Nat.shiftRight code 2, Nat.land code (Nat.sub (Nat.shiftLeft 1 2) 1)))
def linkIndex_55_leaf_0 (j : Nat) : Nat := unpackF 0x9 2 (Nat.sub j 0)
def linkIndex_55 (j : Nat) : Nat := forceW j (fun q => linkIndex_55_leaf_0 q)
def linkData_55_leaf_0 (j : Nat) : Nat := unpackF 0x3 3 (Nat.sub j 0)
def linkData_55 (j : Nat) : Nat := forceW j (fun q => linkData_55_leaf_0 q)
def l_55 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_55 linkData_55 1 2 2 p t))
set_option maxHeartbeats 0 in
theorem rc_55 : dagCheckRootsF m_55 g_55 bds_55 (dagRefF 1 (dagTraceF m_55 s_55 2 f_55) l_55 0) s_55 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_55_0 : treeBlockF 0 1 (dagCheckNodeF m_55 g_55 bds_55 1 (dagTraceF m_55 s_55 2 f_55) l_55) = true := by decide +kernel
theorem nc_55 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_55 g_55 bds_55 1 (dagTraceF m_55 s_55 2 f_55) l_55) k = true := (fun _ h1 h2 => treeBlockF_at nb_55_0 h1 h2)
theorem lb_55 : LowerBin m_55 s_55 g_55 3 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_55 sub_55 gl_55 rc_55 nc_55

def m_68 : Nat := 0x1000100010001000
def s_68 : List Nat := [0x100000001000, 0x10001000]
def g_68 : Nat := 0x100010000000
def bds_68 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_68 : KnownBin bds_68 := by intro b hb; simp [bds_68] at hb
theorem sub_68 : ∀ b ∈ bds_68, m_68 &&& b.1 = b.1 := by intro b hb; simp [bds_68] at hb
theorem gl_68 : ∀ b ∈ bds_68, canon b.1 g_68 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_68] at hb
def forestCodes_68_leaf_0 (j : Nat) : Nat := unpackF 0x3 3 (Nat.sub j 0)
def forestCodes_68 (j : Nat) : Nat := forceW j (fun q => forestCodes_68_leaf_0 q)
def f_68 (j : Nat) : Nat × Nat := forceW (forestCodes_68 j) (fun code => (Nat.shiftRight code 2, Nat.land code (Nat.sub (Nat.shiftLeft 1 2) 1)))
def linkIndex_68_leaf_0 (j : Nat) : Nat := unpackF 0x9 2 (Nat.sub j 0)
def linkIndex_68 (j : Nat) : Nat := forceW j (fun q => linkIndex_68_leaf_0 q)
def linkData_68_leaf_0 (j : Nat) : Nat := unpackF 0x3 3 (Nat.sub j 0)
def linkData_68 (j : Nat) : Nat := forceW j (fun q => linkData_68_leaf_0 q)
def l_68 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_68 linkData_68 1 2 2 p t))
set_option maxHeartbeats 0 in
theorem rc_68 : dagCheckRootsF m_68 g_68 bds_68 (dagRefF 1 (dagTraceF m_68 s_68 2 f_68) l_68 0) s_68 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_68_0 : treeBlockF 0 1 (dagCheckNodeF m_68 g_68 bds_68 1 (dagTraceF m_68 s_68 2 f_68) l_68) = true := by decide +kernel
theorem nc_68 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_68 g_68 bds_68 1 (dagTraceF m_68 s_68 2 f_68) l_68) k = true := (fun _ h1 h2 => treeBlockF_at nb_68_0 h1 h2)
theorem lb_68 : LowerBin m_68 s_68 g_68 3 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_68 sub_68 gl_68 rc_68 nc_68

def m_108 : Nat := 0x55005500
def s_108 : List Nat := [0x11001100, 0x5000500, 0x5500]
def g_108 : Nat := 0x14000400
def bds_108 : List (Nat × List Nat × Nat × Nat) := [(m_20, s_20, 3, g_20)]
theorem kn_108 : KnownBin bds_108 := by
  intro b hb; simp only [bds_108, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_20

theorem sub_108 : ∀ b ∈ bds_108, m_108 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_108, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_108 : ∀ b ∈ bds_108, canon b.1 g_108 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_108, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_108 (_ : Nat) : Nat := 0
def f_108 (j : Nat) : Nat × Nat := forceW (forestCodes_108 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_108_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_108 (j : Nat) : Nat := forceW j (fun q => linkIndex_108_leaf_0 q)
def linkData_108 (_ : Nat) : Nat := 0
def l_108 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_108 linkData_108 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_108 : dagCheckRootsF m_108 g_108 bds_108 (dagRefF 0 (dagTraceF m_108 s_108 3 f_108) l_108 0) s_108 3 = true := by decide +kernel
theorem nc_108 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_108 g_108 bds_108 0 (dagTraceF m_108 s_108 3 f_108) l_108) k = true := by omega
theorem lb_108 : LowerBin m_108 s_108 g_108 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_108 sub_108 gl_108 rc_108 nc_108

def m_109 : Nat := 0x55550000
def s_109 : List Nat := [0x11110000, 0x5050000, 0x550000]
def g_109 : Nat := 0x14000000
def bds_109 : List (Nat × List Nat × Nat × Nat) := [(m_20, s_20, 3, g_20)]
theorem kn_109 : KnownBin bds_109 := by
  intro b hb; simp only [bds_109, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_20

theorem sub_109 : ∀ b ∈ bds_109, m_109 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_109, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_109 : ∀ b ∈ bds_109, canon b.1 g_109 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_109, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_109 (_ : Nat) : Nat := 0
def f_109 (j : Nat) : Nat × Nat := forceW (forestCodes_109 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_109_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_109 (j : Nat) : Nat := forceW j (fun q => linkIndex_109_leaf_0 q)
def linkData_109 (_ : Nat) : Nat := 0
def l_109 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_109 linkData_109 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_109 : dagCheckRootsF m_109 g_109 bds_109 (dagRefF 0 (dagTraceF m_109 s_109 3 f_109) l_109 0) s_109 3 = true := by decide +kernel
theorem nc_109 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_109 g_109 bds_109 0 (dagTraceF m_109 s_109 3 f_109) l_109) k = true := by omega
theorem lb_109 : LowerBin m_109 s_109 g_109 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_109 sub_109 gl_109 rc_109 nc_109

def m_123 : Nat := 0x50500000505
def s_123 : List Nat := [0x10100000101, 0x500000005, 0x505]
def g_123 : Nat := 0x400000105
def bds_123 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_123 : KnownBin bds_123 := by intro b hb; simp [bds_123] at hb
theorem sub_123 : ∀ b ∈ bds_123, m_123 &&& b.1 = b.1 := by intro b hb; simp [bds_123] at hb
theorem gl_123 : ∀ b ∈ bds_123, canon b.1 g_123 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_123] at hb
def forestCodes_123_leaf_0 (j : Nat) : Nat := unpackF 0x7 4 (Nat.sub j 0)
def forestCodes_123 (j : Nat) : Nat := forceW j (fun q => forestCodes_123_leaf_0 q)
def f_123 (j : Nat) : Nat × Nat := forceW (forestCodes_123 j) (fun code => (Nat.shiftRight code 3, Nat.land code (Nat.sub (Nat.shiftLeft 1 3) 1)))
def linkIndex_123_leaf_0 (j : Nat) : Nat := unpackF 0x9 2 (Nat.sub j 0)
def linkIndex_123 (j : Nat) : Nat := forceW j (fun q => linkIndex_123_leaf_0 q)
def linkData_123_leaf_0 (j : Nat) : Nat := unpackF 0x7 4 (Nat.sub j 0)
def linkData_123 (j : Nat) : Nat := forceW j (fun q => linkData_123_leaf_0 q)
def l_123 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_123 linkData_123 1 3 2 p t))
set_option maxHeartbeats 0 in
theorem rc_123 : dagCheckRootsF m_123 g_123 bds_123 (dagRefF 1 (dagTraceF m_123 s_123 2 f_123) l_123 0) s_123 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_123_0 : treeBlockF 0 1 (dagCheckNodeF m_123 g_123 bds_123 1 (dagTraceF m_123 s_123 2 f_123) l_123) = true := by decide +kernel
theorem nc_123 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_123 g_123 bds_123 1 (dagTraceF m_123 s_123 2 f_123) l_123) k = true := (fun _ h1 h2 => treeBlockF_at nb_123_0 h1 h2)
theorem lb_123 : LowerBin m_123 s_123 g_123 3 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_123 sub_123 gl_123 rc_123 nc_123

def m_131 : Nat := 0x550000005500
def s_131 : List Nat := [0x110000001100, 0x50000000500, 0x5500]
def g_131 : Nat := 0x150000000400
def bds_131 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_131 : KnownBin bds_131 := by intro b hb; simp [bds_131] at hb
theorem sub_131 : ∀ b ∈ bds_131, m_131 &&& b.1 = b.1 := by intro b hb; simp [bds_131] at hb
theorem gl_131 : ∀ b ∈ bds_131, canon b.1 g_131 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_131] at hb
def forestCodes_131_leaf_0 (j : Nat) : Nat := unpackF 0x7 4 (Nat.sub j 0)
def forestCodes_131 (j : Nat) : Nat := forceW j (fun q => forestCodes_131_leaf_0 q)
def f_131 (j : Nat) : Nat × Nat := forceW (forestCodes_131 j) (fun code => (Nat.shiftRight code 3, Nat.land code (Nat.sub (Nat.shiftLeft 1 3) 1)))
def linkIndex_131_leaf_0 (j : Nat) : Nat := unpackF 0x9 2 (Nat.sub j 0)
def linkIndex_131 (j : Nat) : Nat := forceW j (fun q => linkIndex_131_leaf_0 q)
def linkData_131_leaf_0 (j : Nat) : Nat := unpackF 0x7 4 (Nat.sub j 0)
def linkData_131 (j : Nat) : Nat := forceW j (fun q => linkData_131_leaf_0 q)
def l_131 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_131 linkData_131 1 3 2 p t))
set_option maxHeartbeats 0 in
theorem rc_131 : dagCheckRootsF m_131 g_131 bds_131 (dagRefF 1 (dagTraceF m_131 s_131 2 f_131) l_131 0) s_131 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_131_0 : treeBlockF 0 1 (dagCheckNodeF m_131 g_131 bds_131 1 (dagTraceF m_131 s_131 2 f_131) l_131) = true := by decide +kernel
theorem nc_131 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_131 g_131 bds_131 1 (dagTraceF m_131 s_131 2 f_131) l_131) k = true := (fun _ h1 h2 => treeBlockF_at nb_131_0 h1 h2)
theorem lb_131 : LowerBin m_131 s_131 g_131 3 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_131 sub_131 gl_131 rc_131 nc_131

def m_141 : Nat := 0x5000500050005
def s_141 : List Nat := [0x1000100010001, 0x500000005, 0x50005]
def g_141 : Nat := 0x1000400050005
def bds_141 : List (Nat × List Nat × Nat × Nat) := [(m_46, s_46, 3, g_46)]
theorem kn_141 : KnownBin bds_141 := by
  intro b hb; simp only [bds_141, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_46

theorem sub_141 : ∀ b ∈ bds_141, m_141 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_141, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_141 : ∀ b ∈ bds_141, canon b.1 g_141 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_141, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_141 (_ : Nat) : Nat := 0
def f_141 (j : Nat) : Nat × Nat := forceW (forestCodes_141 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_141_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_141 (j : Nat) : Nat := forceW j (fun q => linkIndex_141_leaf_0 q)
def linkData_141 (_ : Nat) : Nat := 0
def l_141 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_141 linkData_141 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_141 : dagCheckRootsF m_141 g_141 bds_141 (dagRefF 0 (dagTraceF m_141 s_141 3 f_141) l_141 0) s_141 3 = true := by decide +kernel
theorem nc_141 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_141 g_141 bds_141 0 (dagTraceF m_141 s_141 3 f_141) l_141) k = true := by omega
theorem lb_141 : LowerBin m_141 s_141 g_141 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_141 sub_141 gl_141 rc_141 nc_141

def m_151 : Nat := 0x50005000500050
def s_151 : List Nat := [0x10001000100010, 0x5000000050, 0x500050]
def g_151 : Nat := 0x10004000500050
def bds_151 : List (Nat × List Nat × Nat × Nat) := [(m_55, s_55, 3, g_55)]
theorem kn_151 : KnownBin bds_151 := by
  intro b hb; simp only [bds_151, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_55

theorem sub_151 : ∀ b ∈ bds_151, m_151 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_151, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_151 : ∀ b ∈ bds_151, canon b.1 g_151 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_151, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_151 (_ : Nat) : Nat := 0
def f_151 (j : Nat) : Nat × Nat := forceW (forestCodes_151 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_151_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_151 (j : Nat) : Nat := forceW j (fun q => linkIndex_151_leaf_0 q)
def linkData_151 (_ : Nat) : Nat := 0
def l_151 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_151 linkData_151 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_151 : dagCheckRootsF m_151 g_151 bds_151 (dagRefF 0 (dagTraceF m_151 s_151 3 f_151) l_151 0) s_151 3 = true := by decide +kernel
theorem nc_151 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_151 g_151 bds_151 0 (dagTraceF m_151 s_151 3 f_151) l_151) k = true := by omega
theorem lb_151 : LowerBin m_151 s_151 g_151 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_151 sub_151 gl_151 rc_151 nc_151

def m_153 : Nat := 0x55005500000000
def s_153 : List Nat := [0x11001100000000, 0x5000500000000, 0x5500000000]
def g_153 : Nat := 0x11004400000000
def bds_153 : List (Nat × List Nat × Nat × Nat) := [(m_46, s_46, 3, g_46)]
theorem kn_153 : KnownBin bds_153 := by
  intro b hb; simp only [bds_153, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_46

theorem sub_153 : ∀ b ∈ bds_153, m_153 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_153, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_153 : ∀ b ∈ bds_153, canon b.1 g_153 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_153, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_153 (_ : Nat) : Nat := 0
def f_153 (j : Nat) : Nat × Nat := forceW (forestCodes_153 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_153_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_153 (j : Nat) : Nat := forceW j (fun q => linkIndex_153_leaf_0 q)
def linkData_153 (_ : Nat) : Nat := 0
def l_153 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_153 linkData_153 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_153 : dagCheckRootsF m_153 g_153 bds_153 (dagRefF 0 (dagTraceF m_153 s_153 2 f_153) l_153 0) s_153 2 = true := by decide +kernel
theorem nc_153 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_153 g_153 bds_153 0 (dagTraceF m_153 s_153 2 f_153) l_153) k = true := by omega
theorem lb_153 : LowerBin m_153 s_153 g_153 3 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_153 sub_153 gl_153 rc_153 nc_153

def m_169 : Nat := 0x505050500000000
def s_169 : List Nat := [0x101010100000000, 0x5000500000000, 0x50500000000]
def g_169 : Nat := 0x101000400000000
def bds_169 : List (Nat × List Nat × Nat × Nat) := [(m_46, s_46, 3, g_46)]
theorem kn_169 : KnownBin bds_169 := by
  intro b hb; simp only [bds_169, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_46

theorem sub_169 : ∀ b ∈ bds_169, m_169 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_169, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_169 : ∀ b ∈ bds_169, canon b.1 g_169 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_169, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_169 (_ : Nat) : Nat := 0
def f_169 (j : Nat) : Nat × Nat := forceW (forestCodes_169 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_169_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_169 (j : Nat) : Nat := forceW j (fun q => linkIndex_169_leaf_0 q)
def linkData_169 (_ : Nat) : Nat := 0
def l_169 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_169 linkData_169 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_169 : dagCheckRootsF m_169 g_169 bds_169 (dagRefF 0 (dagTraceF m_169 s_169 3 f_169) l_169 0) s_169 3 = true := by decide +kernel
theorem nc_169 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_169 g_169 bds_169 0 (dagTraceF m_169 s_169 3 f_169) l_169) k = true := by omega
theorem lb_169 : LowerBin m_169 s_169 g_169 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_169 sub_169 gl_169 rc_169 nc_169

def m_178 : Nat := 0x1010101010101010
def s_178 : List Nat := [0x10001000100010, 0x101000001010, 0x10101010]
def g_178 : Nat := 0x101010000000
def bds_178 : List (Nat × List Nat × Nat × Nat) := [(m_68, s_68, 3, g_68)]
theorem kn_178 : KnownBin bds_178 := by
  intro b hb; simp only [bds_178, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_68

theorem sub_178 : ∀ b ∈ bds_178, m_178 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_178, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_178 : ∀ b ∈ bds_178, canon b.1 g_178 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_178, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_178 (_ : Nat) : Nat := 0
def f_178 (j : Nat) : Nat × Nat := forceW (forestCodes_178 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_178_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_178 (j : Nat) : Nat := forceW j (fun q => linkIndex_178_leaf_0 q)
def linkData_178 (_ : Nat) : Nat := 0
def l_178 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_178 linkData_178 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_178 : dagCheckRootsF m_178 g_178 bds_178 (dagRefF 0 (dagTraceF m_178 s_178 3 f_178) l_178 0) s_178 3 = true := by decide +kernel
theorem nc_178 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_178 g_178 bds_178 0 (dagTraceF m_178 s_178 3 f_178) l_178) k = true := by omega
theorem lb_178 : LowerBin m_178 s_178 g_178 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_178 sub_178 gl_178 rc_178 nc_178

def m_179 : Nat := 0x1100110011001100
def s_179 : List Nat := [0x100010001000100, 0x110000001100, 0x11001100]
def g_179 : Nat := 0x110010000000
def bds_179 : List (Nat × List Nat × Nat × Nat) := [(m_68, s_68, 3, g_68)]
theorem kn_179 : KnownBin bds_179 := by
  intro b hb; simp only [bds_179, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_68

theorem sub_179 : ∀ b ∈ bds_179, m_179 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_179, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_179 : ∀ b ∈ bds_179, canon b.1 g_179 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_179, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_179 (_ : Nat) : Nat := 0
def f_179 (j : Nat) : Nat × Nat := forceW (forestCodes_179 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_179_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_179 (j : Nat) : Nat := forceW j (fun q => linkIndex_179_leaf_0 q)
def linkData_179 (_ : Nat) : Nat := 0
def l_179 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_179 linkData_179 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_179 : dagCheckRootsF m_179 g_179 bds_179 (dagRefF 0 (dagTraceF m_179 s_179 3 f_179) l_179 0) s_179 3 = true := by decide +kernel
theorem nc_179 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_179 g_179 bds_179 0 (dagTraceF m_179 s_179 3 f_179) l_179) k = true := by omega
theorem lb_179 : LowerBin m_179 s_179 g_179 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_179 sub_179 gl_179 rc_179 nc_179

def m_192 : Nat := 0x4444000044440000
def s_192 : List Nat := [0x404000004040000, 0x44000000440000, 0x44440000]
def g_192 : Nat := 0x444000004000000
def bds_192 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_192 : KnownBin bds_192 := by intro b hb; simp [bds_192] at hb
theorem sub_192 : ∀ b ∈ bds_192, m_192 &&& b.1 = b.1 := by intro b hb; simp [bds_192] at hb
theorem gl_192 : ∀ b ∈ bds_192, canon b.1 g_192 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_192] at hb
def forestCodes_192_leaf_0 (j : Nat) : Nat := unpackF 0x7 4 (Nat.sub j 0)
def forestCodes_192 (j : Nat) : Nat := forceW j (fun q => forestCodes_192_leaf_0 q)
def f_192 (j : Nat) : Nat × Nat := forceW (forestCodes_192 j) (fun code => (Nat.shiftRight code 3, Nat.land code (Nat.sub (Nat.shiftLeft 1 3) 1)))
def linkIndex_192_leaf_0 (j : Nat) : Nat := unpackF 0x9 2 (Nat.sub j 0)
def linkIndex_192 (j : Nat) : Nat := forceW j (fun q => linkIndex_192_leaf_0 q)
def linkData_192_leaf_0 (j : Nat) : Nat := unpackF 0x7 4 (Nat.sub j 0)
def linkData_192 (j : Nat) : Nat := forceW j (fun q => linkData_192_leaf_0 q)
def l_192 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_192 linkData_192 1 3 2 p t))
set_option maxHeartbeats 0 in
theorem rc_192 : dagCheckRootsF m_192 g_192 bds_192 (dagRefF 1 (dagTraceF m_192 s_192 2 f_192) l_192 0) s_192 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_192_0 : treeBlockF 0 1 (dagCheckNodeF m_192 g_192 bds_192 1 (dagTraceF m_192 s_192 2 f_192) l_192) = true := by decide +kernel
theorem nc_192 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_192 g_192 bds_192 1 (dagTraceF m_192 s_192 2 f_192) l_192) k = true := (fun _ h1 h2 => treeBlockF_at nb_192_0 h1 h2)
theorem lb_192 : LowerBin m_192 s_192 g_192 3 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_192 sub_192 gl_192 rc_192 nc_192

def m_193 : Nat := 0x4444444400000000
def s_193 : List Nat := [0x404040400000000, 0x44004400000000, 0x444400000000]
def g_193 : Nat := 0x444040000000000
def bds_193 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_193 : KnownBin bds_193 := by intro b hb; simp [bds_193] at hb
theorem sub_193 : ∀ b ∈ bds_193, m_193 &&& b.1 = b.1 := by intro b hb; simp [bds_193] at hb
theorem gl_193 : ∀ b ∈ bds_193, canon b.1 g_193 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_193] at hb
def forestCodes_193_leaf_0 (j : Nat) : Nat := unpackF 0x7 4 (Nat.sub j 0)
def forestCodes_193 (j : Nat) : Nat := forceW j (fun q => forestCodes_193_leaf_0 q)
def f_193 (j : Nat) : Nat × Nat := forceW (forestCodes_193 j) (fun code => (Nat.shiftRight code 3, Nat.land code (Nat.sub (Nat.shiftLeft 1 3) 1)))
def linkIndex_193_leaf_0 (j : Nat) : Nat := unpackF 0x9 2 (Nat.sub j 0)
def linkIndex_193 (j : Nat) : Nat := forceW j (fun q => linkIndex_193_leaf_0 q)
def linkData_193_leaf_0 (j : Nat) : Nat := unpackF 0x7 4 (Nat.sub j 0)
def linkData_193 (j : Nat) : Nat := forceW j (fun q => linkData_193_leaf_0 q)
def l_193 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_193 linkData_193 1 3 2 p t))
set_option maxHeartbeats 0 in
theorem rc_193 : dagCheckRootsF m_193 g_193 bds_193 (dagRefF 1 (dagTraceF m_193 s_193 2 f_193) l_193 0) s_193 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_193_0 : treeBlockF 0 1 (dagCheckNodeF m_193 g_193 bds_193 1 (dagTraceF m_193 s_193 2 f_193) l_193) = true := by decide +kernel
theorem nc_193 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_193 g_193 bds_193 1 (dagTraceF m_193 s_193 2 f_193) l_193) k = true := (fun _ h1 h2 => treeBlockF_at nb_193_0 h1 h2)
theorem lb_193 : LowerBin m_193 s_193 g_193 3 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_193 sub_193 gl_193 rc_193 nc_193

def m_194 : Nat := 0x5000500050005000
def s_194 : List Nat := [0x1000100010001000, 0x500000005000, 0x50005000]
def g_194 : Nat := 0x100010000000
def bds_194 : List (Nat × List Nat × Nat × Nat) := [(m_68, s_68, 3, g_68)]
theorem kn_194 : KnownBin bds_194 := by
  intro b hb; simp only [bds_194, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_68

theorem sub_194 : ∀ b ∈ bds_194, m_194 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_194, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_194 : ∀ b ∈ bds_194, canon b.1 g_194 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_194, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_194 (_ : Nat) : Nat := 0
def f_194 (j : Nat) : Nat × Nat := forceW (forestCodes_194 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_194_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_194 (j : Nat) : Nat := forceW j (fun q => linkIndex_194_leaf_0 q)
def linkData_194 (_ : Nat) : Nat := 0
def l_194 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_194 linkData_194 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_194 : dagCheckRootsF m_194 g_194 bds_194 (dagRefF 0 (dagTraceF m_194 s_194 3 f_194) l_194 0) s_194 3 = true := by decide +kernel
theorem nc_194 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_194 g_194 bds_194 0 (dagTraceF m_194 s_194 3 f_194) l_194) k = true := by omega
theorem lb_194 : LowerBin m_194 s_194 g_194 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_194 sub_194 gl_194 rc_194 nc_194

def m_195 : Nat := 0x5050000050500000
def s_195 : List Nat := [0x1010000010100000, 0x50000000500000, 0x50500000]
def g_195 : Nat := 0x40000010000000
def bds_195 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_195 : KnownBin bds_195 := by intro b hb; simp [bds_195] at hb
theorem sub_195 : ∀ b ∈ bds_195, m_195 &&& b.1 = b.1 := by intro b hb; simp [bds_195] at hb
theorem gl_195 : ∀ b ∈ bds_195, canon b.1 g_195 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_195] at hb
def forestCodes_195_leaf_0 (j : Nat) : Nat := unpackF 0x7058e09021584275a68108c20fa12c083658e0b180417107820d02098007 15 (Nat.sub j 0)
def forestCodes_195_leaf_1 (j : Nat) : Nat := unpackF 0xa5fa8f0295dc3cb860149e80c50140a4714a2292042f 15 (Nat.sub j 16)
def forestCodes_195_node_0 (j : Nat) : Nat := Bool.rec (forestCodes_195_leaf_1 j) (forestCodes_195_leaf_0 j) (Nat.blt j 16)
def forestCodes_195 (j : Nat) : Nat := forceW j (fun q => forestCodes_195_node_0 q)
def f_195 (j : Nat) : Nat × Nat := forceW (forestCodes_195 j) (fun code => (Nat.shiftRight code 10, Nat.land code (Nat.sub (Nat.shiftLeft 1 10) 1)))
def linkIndex_195_leaf_0 (j : Nat) : Nat := unpackF 0xb854a834098c86411188441e4f0783483801 9 (Nat.sub j 0)
def linkIndex_195_leaf_1 (j : Nat) : Nat := unpackF 0x1e1f0747a1d0d96c36192c8642e570 9 (Nat.sub j 16)
def linkIndex_195_node_0 (j : Nat) : Nat := Bool.rec (linkIndex_195_leaf_1 j) (linkIndex_195_leaf_0 j) (Nat.blt j 16)
def linkIndex_195 (j : Nat) : Nat := forceW j (fun q => linkIndex_195_node_0 q)
def linkData_195_leaf_0 (j : Nat) : Nat := unpackF 0x2c6030f041a6d2fca57649e691c02f6856c09d411a41f3836405c2098007 15 (Nat.sub j 0)
def linkData_195_leaf_1 (j : Nat) : Nat := unpackF 0x1a4e351e603cb861506280a49288a48f0b1c122c205a6880a10961a38 15 (Nat.sub j 16)
def linkData_195_node_0 (j : Nat) : Nat := Bool.rec (linkData_195_leaf_1 j) (linkData_195_leaf_0 j) (Nat.blt j 16)
def linkData_195 (j : Nat) : Nat := forceW j (fun q => linkData_195_node_0 q)
def l_195 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_195 linkData_195 4 10 5 p t))
set_option maxHeartbeats 0 in
theorem rc_195 : dagCheckRootsF m_195 g_195 bds_195 (dagRefF 28 (dagTraceF m_195 s_195 4 f_195) l_195 0) s_195 4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_195_0 : treeBlockF 0 16 (dagCheckNodeF m_195 g_195 bds_195 28 (dagTraceF m_195 s_195 4 f_195) l_195) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_195_1 : treeBlockF 16 28 (dagCheckNodeF m_195 g_195 bds_195 28 (dagTraceF m_195 s_195 4 f_195) l_195) = true := by decide +kernel
theorem nj_195_1 : ∀ k, 0 ≤ k → k < 28 → (dagCheckNodeF m_195 g_195 bds_195 28 (dagTraceF m_195 s_195 4 f_195) l_195) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_195_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_195_1 h1 h2)
theorem nc_195 : ∀ k, 0 ≤ k → k < 28 → (dagCheckNodeF m_195 g_195 bds_195 28 (dagTraceF m_195 s_195 4 f_195) l_195) k = true := nj_195_1
theorem lb_195 : LowerBin m_195 s_195 g_195 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_195 sub_195 gl_195 rc_195 nc_195

def m_196 : Nat := 0x5050505000000000
def s_196 : List Nat := [0x1010101000000000, 0x50005000000000, 0x505000000000]
def g_196 : Nat := 0x40101000000000
def bds_196 : List (Nat × List Nat × Nat × Nat) := [(m_55, s_55, 3, g_55)]
theorem kn_196 : KnownBin bds_196 := by
  intro b hb; simp only [bds_196, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_55

theorem sub_196 : ∀ b ∈ bds_196, m_196 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_196, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_196 : ∀ b ∈ bds_196, canon b.1 g_196 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_196, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_196 (_ : Nat) : Nat := 0
def f_196 (j : Nat) : Nat × Nat := forceW (forestCodes_196 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_196_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_196 (j : Nat) : Nat := forceW j (fun q => linkIndex_196_leaf_0 q)
def linkData_196 (_ : Nat) : Nat := 0
def l_196 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_196 linkData_196 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_196 : dagCheckRootsF m_196 g_196 bds_196 (dagRefF 0 (dagTraceF m_196 s_196 3 f_196) l_196 0) s_196 3 = true := by decide +kernel
theorem nc_196 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_196 g_196 bds_196 0 (dagTraceF m_196 s_196 3 f_196) l_196) k = true := by omega
theorem lb_196 : LowerBin m_196 s_196 g_196 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_196 sub_196 gl_196 rc_196 nc_196

def m_197 : Nat := 0x5500000055000000
def s_197 : List Nat := [0x1100000011000000, 0x500000005000000, 0x55000000]
def g_197 : Nat := 0x400000014000000
def bds_197 : List (Nat × List Nat × Nat × Nat) := [(m_20, s_20, 3, g_20)]
theorem kn_197 : KnownBin bds_197 := by
  intro b hb; simp only [bds_197, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_20

theorem sub_197 : ∀ b ∈ bds_197, m_197 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_197, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_197 : ∀ b ∈ bds_197, canon b.1 g_197 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_197, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_197 (_ : Nat) : Nat := 0
def f_197 (j : Nat) : Nat × Nat := forceW (forestCodes_197 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_197_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_197 (j : Nat) : Nat := forceW j (fun q => linkIndex_197_leaf_0 q)
def linkData_197 (_ : Nat) : Nat := 0
def l_197 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_197 linkData_197 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_197 : dagCheckRootsF m_197 g_197 bds_197 (dagRefF 0 (dagTraceF m_197 s_197 3 f_197) l_197 0) s_197 3 = true := by decide +kernel
theorem nc_197 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_197 g_197 bds_197 0 (dagTraceF m_197 s_197 3 f_197) l_197) k = true := by omega
theorem lb_197 : LowerBin m_197 s_197 g_197 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_197 sub_197 gl_197 rc_197 nc_197

def m_198 : Nat := 0x5500550000000000
def s_198 : List Nat := [0x1100110000000000, 0x500050000000000, 0x550000000000]
def g_198 : Nat := 0x400150000000000
def bds_198 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_198 : KnownBin bds_198 := by intro b hb; simp [bds_198] at hb
theorem sub_198 : ∀ b ∈ bds_198, m_198 &&& b.1 = b.1 := by intro b hb; simp [bds_198] at hb
theorem gl_198 : ∀ b ∈ bds_198, canon b.1 g_198 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_198] at hb
def forestCodes_198_leaf_0 (j : Nat) : Nat := unpackF 0x7 4 (Nat.sub j 0)
def forestCodes_198 (j : Nat) : Nat := forceW j (fun q => forestCodes_198_leaf_0 q)
def f_198 (j : Nat) : Nat × Nat := forceW (forestCodes_198 j) (fun code => (Nat.shiftRight code 3, Nat.land code (Nat.sub (Nat.shiftLeft 1 3) 1)))
def linkIndex_198_leaf_0 (j : Nat) : Nat := unpackF 0x9 2 (Nat.sub j 0)
def linkIndex_198 (j : Nat) : Nat := forceW j (fun q => linkIndex_198_leaf_0 q)
def linkData_198_leaf_0 (j : Nat) : Nat := unpackF 0x7 4 (Nat.sub j 0)
def linkData_198 (j : Nat) : Nat := forceW j (fun q => linkData_198_leaf_0 q)
def l_198 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_198 linkData_198 1 3 2 p t))
set_option maxHeartbeats 0 in
theorem rc_198 : dagCheckRootsF m_198 g_198 bds_198 (dagRefF 1 (dagTraceF m_198 s_198 2 f_198) l_198 0) s_198 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_198_0 : treeBlockF 0 1 (dagCheckNodeF m_198 g_198 bds_198 1 (dagTraceF m_198 s_198 2 f_198) l_198) = true := by decide +kernel
theorem nc_198 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_198 g_198 bds_198 1 (dagTraceF m_198 s_198 2 f_198) l_198) k = true := (fun _ h1 h2 => treeBlockF_at nb_198_0 h1 h2)
theorem lb_198 : LowerBin m_198 s_198 g_198 3 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_198 sub_198 gl_198 rc_198 nc_198

def m_219 : Nat := 0x55555555
def s_219 : List Nat := [0x11111111, 0x5050505, 0x550055, 0x5555]
def g_219 : Nat := 0x14000400
def bds_219 : List (Nat × List Nat × Nat × Nat) := [(m_108, s_108, 4, g_108)]
theorem kn_219 : KnownBin bds_219 := by
  intro b hb; simp only [bds_219, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_108

theorem sub_219 : ∀ b ∈ bds_219, m_219 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_219, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_219 : ∀ b ∈ bds_219, canon b.1 g_219 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_219, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_219 (_ : Nat) : Nat := 0
def f_219 (j : Nat) : Nat × Nat := forceW (forestCodes_219 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_219_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_219 (j : Nat) : Nat := forceW j (fun q => linkIndex_219_leaf_0 q)
def linkData_219 (_ : Nat) : Nat := 0
def l_219 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_219 linkData_219 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_219 : dagCheckRootsF m_219 g_219 bds_219 (dagRefF 0 (dagTraceF m_219 s_219 4 f_219) l_219 0) s_219 4 = true := by decide +kernel
theorem nc_219 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_219 g_219 bds_219 0 (dagTraceF m_219 s_219 4 f_219) l_219) k = true := by omega
theorem lb_219 : LowerBin m_219 s_219 g_219 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_219 sub_219 gl_219 rc_219 nc_219

def m_228 : Nat := 0x555500005555
def s_228 : List Nat := [0x111100001111, 0x50500000505, 0x5500000055, 0x5555]
def g_228 : Nat := 0x151100000400
def bds_228 : List (Nat × List Nat × Nat × Nat) := [(m_123, s_123, 3, g_123)]
theorem kn_228 : KnownBin bds_228 := by
  intro b hb; simp only [bds_228, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_123

theorem sub_228 : ∀ b ∈ bds_228, m_228 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_228, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_228 : ∀ b ∈ bds_228, canon b.1 g_228 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_228, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_228 (_ : Nat) : Nat := 0
def f_228 (j : Nat) : Nat × Nat := forceW (forestCodes_228 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_228_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_228 (j : Nat) : Nat := forceW j (fun q => linkIndex_228_leaf_0 q)
def linkData_228 (_ : Nat) : Nat := 0
def l_228 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_228 linkData_228 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_228 : dagCheckRootsF m_228 g_228 bds_228 (dagRefF 0 (dagTraceF m_228 s_228 3 f_228) l_228 0) s_228 3 = true := by decide +kernel
theorem nc_228 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_228 g_228 bds_228 0 (dagTraceF m_228 s_228 3 f_228) l_228) k = true := by omega
theorem lb_228 : LowerBin m_228 s_228 g_228 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_228 sub_228 gl_228 rc_228 nc_228

def m_236 : Nat := 0x55005500550055
def s_236 : List Nat := [0x11001100110011, 0x5000500050005, 0x5500000055, 0x550055]
def g_236 : Nat := 0x11004400550055
def bds_236 : List (Nat × List Nat × Nat × Nat) := [(m_141, s_141, 4, g_141)]
theorem kn_236 : KnownBin bds_236 := by
  intro b hb; simp only [bds_236, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_141

theorem sub_236 : ∀ b ∈ bds_236, m_236 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_236, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_236 : ∀ b ∈ bds_236, canon b.1 g_236 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_236, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_236 (_ : Nat) : Nat := 0
def f_236 (j : Nat) : Nat × Nat := forceW (forestCodes_236 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_236_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_236 (j : Nat) : Nat := forceW j (fun q => linkIndex_236_leaf_0 q)
def linkData_236 (_ : Nat) : Nat := 0
def l_236 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_236 linkData_236 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_236 : dagCheckRootsF m_236 g_236 bds_236 (dagRefF 0 (dagTraceF m_236 s_236 3 f_236) l_236 0) s_236 3 = true := by decide +kernel
theorem nc_236 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_236 g_236 bds_236 0 (dagTraceF m_236 s_236 3 f_236) l_236) k = true := by omega
theorem lb_236 : LowerBin m_236 s_236 g_236 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_236 sub_236 gl_236 rc_236 nc_236

def m_243 : Nat := 0x505050505050505
def s_243 : List Nat := [0x101010101010101, 0x5000500050005, 0x50500000505, 0x5050505]
def g_243 : Nat := 0x101000401050105
def bds_243 : List (Nat × List Nat × Nat × Nat) := [(m_141, s_141, 4, g_141), (m_169, s_169, 4, g_169), (m_123, s_123, 3, g_123)]
theorem kn_243 : KnownBin bds_243 := by
  intro b hb; simp only [bds_243, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_141
  · exact lb_169
  · exact lb_123

theorem sub_243 : ∀ b ∈ bds_243, m_243 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_243, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_243 : ∀ b ∈ bds_243, canon b.1 g_243 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_243, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def forestCodes_243_leaf_0 (j : Nat) : Nat := unpackF 0xc7501429da4f0a6600f 13 (Nat.sub j 0)
def forestCodes_243 (j : Nat) : Nat := forceW j (fun q => forestCodes_243_leaf_0 q)
def f_243 (j : Nat) : Nat × Nat := forceW (forestCodes_243 j) (fun code => (Nat.shiftRight code 10, Nat.land code (Nat.sub (Nat.shiftLeft 1 10) 1)))
def linkIndex_243_leaf_0 (j : Nat) : Nat := unpackF 0x6315a44e1 5 (Nat.sub j 0)
def linkIndex_243 (j : Nat) : Nat := forceW j (fun q => linkIndex_243_leaf_0 q)
def linkData_243_leaf_0 (j : Nat) : Nat := unpackF 0x202893cb1d34eca6600f 13 (Nat.sub j 0)
def linkData_243 (j : Nat) : Nat := forceW j (fun q => linkData_243_leaf_0 q)
def l_243 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_243 linkData_243 2 10 3 p t))
set_option maxHeartbeats 0 in
theorem rc_243 : dagCheckRootsF m_243 g_243 bds_243 (dagRefF 6 (dagTraceF m_243 s_243 5 f_243) l_243 0) s_243 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_243_0 : treeBlockF 0 6 (dagCheckNodeF m_243 g_243 bds_243 6 (dagTraceF m_243 s_243 5 f_243) l_243) = true := by decide +kernel
theorem nc_243 : ∀ k, 0 ≤ k → k < 6 → (dagCheckNodeF m_243 g_243 bds_243 6 (dagTraceF m_243 s_243 5 f_243) l_243) k = true := (fun _ h1 h2 => treeBlockF_at nb_243_0 h1 h2)
theorem lb_243 : LowerBin m_243 s_243 g_243 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_243 sub_243 gl_243 rc_243 nc_243

def m_249 : Nat := 0x1111111111111111
def s_249 : List Nat := [0x101010101010101, 0x11001100110011, 0x111100001111, 0x11111111]
def g_249 : Nat := 0x111110000000
def bds_249 : List (Nat × List Nat × Nat × Nat) := [(m_178, s_178, 4, g_178)]
theorem kn_249 : KnownBin bds_249 := by
  intro b hb; simp only [bds_249, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_178

theorem sub_249 : ∀ b ∈ bds_249, m_249 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_249, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_249 : ∀ b ∈ bds_249, canon b.1 g_249 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_249, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_249 (_ : Nat) : Nat := 0
def f_249 (j : Nat) : Nat × Nat := forceW (forestCodes_249 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_249_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_249 (j : Nat) : Nat := forceW j (fun q => linkIndex_249_leaf_0 q)
def linkData_249 (_ : Nat) : Nat := 0
def l_249 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_249 linkData_249 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_249 : dagCheckRootsF m_249 g_249 bds_249 (dagRefF 0 (dagTraceF m_249 s_249 4 f_249) l_249 0) s_249 4 = true := by decide +kernel
theorem nc_249 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_249 g_249 bds_249 0 (dagTraceF m_249 s_249 4 f_249) l_249) k = true := by omega
theorem lb_249 : LowerBin m_249 s_249 g_249 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_249 sub_249 gl_249 rc_249 nc_249

def m_255 : Nat := 0x4444444444444444
def s_255 : List Nat := [0x404040404040404, 0x44004400440044, 0x444400004444, 0x44444444]
def g_255 : Nat := 0x444040004000400
def bds_255 : List (Nat × List Nat × Nat × Nat) := [(m_192, s_192, 3, g_192)]
theorem kn_255 : KnownBin bds_255 := by
  intro b hb; simp only [bds_255, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_192

theorem sub_255 : ∀ b ∈ bds_255, m_255 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_255, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_255 : ∀ b ∈ bds_255, canon b.1 g_255 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_255, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_255 (_ : Nat) : Nat := 0
def f_255 (j : Nat) : Nat × Nat := forceW (forestCodes_255 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_255_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_255 (j : Nat) : Nat := forceW j (fun q => linkIndex_255_leaf_0 q)
def linkData_255 (_ : Nat) : Nat := 0
def l_255 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_255 linkData_255 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_255 : dagCheckRootsF m_255 g_255 bds_255 (dagRefF 0 (dagTraceF m_255 s_255 3 f_255) l_255 0) s_255 3 = true := by decide +kernel
theorem nc_255 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_255 g_255 bds_255 0 (dagTraceF m_255 s_255 3 f_255) l_255) k = true := by omega
theorem lb_255 : LowerBin m_255 s_255 g_255 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_255 sub_255 gl_255 rc_255 nc_255

def m_256 : Nat := 0x5050505050505050
def s_256 : List Nat := [0x1010101010101010, 0x50005000500050, 0x505000005050, 0x50505050]
def g_256 : Nat := 0x40101010000000
def bds_256 : List (Nat × List Nat × Nat × Nat) := [(m_195, s_195, 5, g_195), (m_151, s_151, 4, g_151), (m_178, s_178, 4, g_178), (m_194, s_194, 4, g_194), (m_196, s_196, 4, g_196), (m_55, s_55, 3, g_55), (m_68, s_68, 3, g_68)]
theorem kn_256 : KnownBin bds_256 := by
  intro b hb; simp only [bds_256, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_195
  · exact lb_151
  · exact lb_178
  · exact lb_194
  · exact lb_196
  · exact lb_55
  · exact lb_68

theorem sub_256 : ∀ b ∈ bds_256, m_256 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_256, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_256 : ∀ b ∈ bds_256, canon b.1 g_256 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_256, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def packedNum_0 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x20b8000f, 0x5c021080, 0xc4e018, 0x35380a26, 0x4c0108e0, 0x10ae021, 0x44b80890, 0x120084e0, 0xe0c41a, 0x7c7])
def forestCodes_256_leaf_0 (j : Nat) : Nat := unpackF packedNum_0 19 (Nat.sub j 0)
set_option maxRecDepth 10000 in
def packedNum_1 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x31c03839, 0x540e4a02, 0x3436072, 0x64d81a26, 0x4e0b2741, 0x41aa0834, 0x6c6c0d52, 0x120363a0, 0x80213c3a, 0xfa8])
def forestCodes_256_leaf_1 (j : Nat) : Nat := unpackF packedNum_1 19 (Nat.sub j 16)
set_option maxRecDepth 10000 in
def packedNum_2 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xeae08130, 0x901f9403, 0x7f4811e, 0x24d04a9a, 0x4413a660, 0xc529e0a2, 0x5898274d, 0x9d8b1381, 0x82e4f04e, 0x1749])
def forestCodes_256_leaf_2 (j : Nat) : Nat := unpackF packedNum_2 19 (Nat.sub j 32)
set_option maxRecDepth 10000 in
def packedNum_3 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x21a09d3f, 0x6c025386, 0x8cc3a198, 0x352466a0, 0x3f014663, 0x8721a00a, 0xda9a0290, 0xa40f0441, 0x83bd0479, 0x1fc6])
def forestCodes_256_leaf_3 (j : Nat) : Nat := unpackF packedNum_3 19 (Nat.sub j 48)
set_option maxRecDepth 10000 in
def packedNum_4 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5218ef49, 0x9842d500, 0xa4721a, 0x292c8a2e, 0x4c23a780, 0x88fae11d, 0x586a0293, 0x1212c362, 0xc4d4909a, 0x25a6])
def forestCodes_256_leaf_4 (j : Nat) : Nat := unpackF packedNum_4 19 (Nat.sub j 64)
set_option maxRecDepth 10000 in
def packedNum_5 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x71d12e36, 0x880293c9, 0x94f48298, 0x64d005a1, 0x382b4685, 0x5a595a, 0xd2685a0d, 0x1c16a342, 0xc0106cb5, 0x2f89])
def forestCodes_256_leaf_5 (j : Nat) : Nat := unpackF packedNum_5 19 (Nat.sub j 80)
set_option maxRecDepth 10000 in
def packedNum_6 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xea71823a, 0x74620d8b, 0x423314, 0x5098ca12, 0x4c328886, 0x40213994, 0x527a6a4b, 0x1a1b14e3, 0xc6c908da, 0x3649])
def forestCodes_256_leaf_6 (j : Nat) : Nat := unpackF packedNum_6 19 (Nat.sub j 96)
set_option maxRecDepth 10000 in
def packedNum_7 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2921b342, 0x9e718f0e, 0x1d044352, 0xa908e9a4, 0x3c3ba4a6, 0x8f2929de, 0xda4a6ad0, 0x130042b3, 0x47e538fa, 0x3f48])
def forestCodes_256_leaf_7 (j : Nat) : Nat := unpackF packedNum_7 19 (Nat.sub j 112)
set_option maxRecDepth 10000 in
def packedNum_8 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xd2720348, 0x687ed28f, 0x9f44e41a, 0x55350a9a, 0x4f3ec7a8, 0x112221f6, 0xee948951, 0x9e232353, 0x6010bd1a, 0x86])
def forestCodes_256_leaf_8 (j : Nat) : Nat := unpackF packedNum_8 19 (Nat.sub j 128)
set_option maxRecDepth 10000 in
def packedNum_9 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2a724026, 0x6a901392, 0xa4d4d49a, 0x93d211e, 0x374ba889, 0x53292804, 0xde9a994f, 0x1da654d4, 0xc9e09002, 0x4f04])
def forestCodes_256_leaf_9 (j : Nat) : Nat := unpackF packedNum_9 19 (Nat.sub j 144)
set_option maxRecDepth 10000 in
def packedNum_10 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc1e27834, 0x4a010fd3, 0x2923851a, 0x34b5491d, 0x2653a98a, 0x9521a2a0, 0x5a68a80a, 0x9b2a1345, 0xca78d150, 0x53c6])
def forestCodes_256_leaf_10 (j : Nat) : Nat := unpackF packedNum_10 19 (Nat.sub j 160)
set_option maxRecDepth 10000 in
def packedNum_11 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x29f28d35, 0x98b19196, 0x2c64a59a, 0x34dd6a92, 0x345ba98a, 0xd6f1c2de, 0xd868a34f, 0x222f1345, 0xbe93177, 0x5dc9])
def forestCodes_256_leaf_11 (j : Nat) : Nat := unpackF packedNum_11 19 (Nat.sub j 176)
set_option maxRecDepth 10000 in
def packedNum_12 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x6a2b0234, 0x9ac28d94, 0x28d4d616, 0x50e98a1b, 0x4c62c8cc, 0xd8b25321, 0x5c88a353, 0x1a3314c6, 0xcce4f547, 0x51c6])
def forestCodes_256_leaf_12 (j : Nat) : Nat := unpackF packedNum_12 19 (Nat.sub j 192)
set_option maxRecDepth 10000 in
def packedNum_13 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x71c3414d, 0x74d24954, 0xb512551c, 0x64b80292, 0x3b6b466d, 0x80293b5a, 0xd494da90, 0x96b6b426, 0x6de09c02, 0x6f05])
def forestCodes_256_leaf_13 (j : Nat) : Nat := unpackF packedNum_13 19 (Nat.sub j 208)
set_option maxRecDepth 10000 in
def packedNum_14 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x211b793e, 0x68e2131c, 0x3893471a, 0x109dca16, 0x2470856e, 0xdd09e3a0, 0x5c98e10b, 0x128052f7, 0xa014ddda, 0x7789])
def forestCodes_256_leaf_14 (j : Nat) : Nat := unpackF packedNum_14 19 (Nat.sub j 224)
set_option maxRecDepth 10000 in
def packedNum_15 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x29fbc246, 0xb8f20cc0, 0x3cd44798, 0x20d5ea1e, 0x3b7906ef, 0x1f21a3c8, 0x907ef953, 0xae3f2347, 0xef28ddf9, 0x7947])
def forestCodes_256_leaf_15 (j : Nat) : Nat := unpackF packedNum_15 19 (Nat.sub j 240)
set_option maxRecDepth 10000 in
def packedNum_16 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x319c035c, 0x5b020940, 0xc092581a, 0x18de0a16, 0x4c838800, 0x60ea641c, 0xc770753, 0x96c30250, 0xb0c4961a, 0x8785])
def forestCodes_256_leaf_16 (j : Nat) : Nat := unpackF packedNum_16 19 (Nat.sub j 256)
def forestCodes_256_leaf_17 (j : Nat) : Nat := unpackF 0x63f 19 (Nat.sub j 272)
def forestCodes_256_node_0 (j : Nat) : Nat := Bool.rec (forestCodes_256_leaf_1 j) (forestCodes_256_leaf_0 j) (Nat.blt j 16)
def forestCodes_256_node_1 (j : Nat) : Nat := Bool.rec (forestCodes_256_leaf_3 j) (forestCodes_256_leaf_2 j) (Nat.blt j 48)
def forestCodes_256_node_2 (j : Nat) : Nat := Bool.rec (forestCodes_256_node_1 j) (forestCodes_256_node_0 j) (Nat.blt j 32)
def forestCodes_256_node_3 (j : Nat) : Nat := Bool.rec (forestCodes_256_leaf_5 j) (forestCodes_256_leaf_4 j) (Nat.blt j 80)
def forestCodes_256_node_4 (j : Nat) : Nat := Bool.rec (forestCodes_256_leaf_8 j) (forestCodes_256_leaf_7 j) (Nat.blt j 128)
def forestCodes_256_node_5 (j : Nat) : Nat := Bool.rec (forestCodes_256_node_4 j) (forestCodes_256_leaf_6 j) (Nat.blt j 112)
def forestCodes_256_node_6 (j : Nat) : Nat := Bool.rec (forestCodes_256_node_5 j) (forestCodes_256_node_3 j) (Nat.blt j 96)
def forestCodes_256_node_7 (j : Nat) : Nat := Bool.rec (forestCodes_256_node_6 j) (forestCodes_256_node_2 j) (Nat.blt j 64)
def forestCodes_256_node_8 (j : Nat) : Nat := Bool.rec (forestCodes_256_leaf_10 j) (forestCodes_256_leaf_9 j) (Nat.blt j 160)
def forestCodes_256_node_9 (j : Nat) : Nat := Bool.rec (forestCodes_256_leaf_12 j) (forestCodes_256_leaf_11 j) (Nat.blt j 192)
def forestCodes_256_node_10 (j : Nat) : Nat := Bool.rec (forestCodes_256_node_9 j) (forestCodes_256_node_8 j) (Nat.blt j 176)
def forestCodes_256_node_11 (j : Nat) : Nat := Bool.rec (forestCodes_256_leaf_14 j) (forestCodes_256_leaf_13 j) (Nat.blt j 224)
def forestCodes_256_node_12 (j : Nat) : Nat := Bool.rec (forestCodes_256_leaf_17 j) (forestCodes_256_leaf_16 j) (Nat.blt j 272)
def forestCodes_256_node_13 (j : Nat) : Nat := Bool.rec (forestCodes_256_node_12 j) (forestCodes_256_leaf_15 j) (Nat.blt j 256)
def forestCodes_256_node_14 (j : Nat) : Nat := Bool.rec (forestCodes_256_node_13 j) (forestCodes_256_node_11 j) (Nat.blt j 240)
def forestCodes_256_node_15 (j : Nat) : Nat := Bool.rec (forestCodes_256_node_14 j) (forestCodes_256_node_10 j) (Nat.blt j 208)
def forestCodes_256_node_16 (j : Nat) : Nat := Bool.rec (forestCodes_256_node_15 j) (forestCodes_256_node_7 j) (Nat.blt j 144)
def forestCodes_256 (j : Nat) : Nat := forceW j (fun q => forestCodes_256_node_16 q)
def f_256 (j : Nat) : Nat × Nat := forceW (forestCodes_256 j) (fun code => (Nat.shiftRight code 10, Nat.land code (Nat.sub (Nat.shiftLeft 1 10) 1)))
def linkIndex_256_leaf_0 (j : Nat) : Nat := unpackF 0x1e0470418206001800600178454514845201404500128c2b000d0001 14 (Nat.sub j 0)
def linkIndex_256_leaf_1 (j : Nat) : Nat := unpackF 0x23908e0228888121848412100840210080220008001f087c01e847a0 14 (Nat.sub j 16)
def linkIndex_256_leaf_2 (j : Nat) : Nat := unpackF 0x2f00b632d80b412c08b002b84aa22814a0027089c026089802600961 14 (Nat.sub j 32)
def linkIndex_256_leaf_3 (j : Nat) : Nat := unpackF 0x3a84ea03a80e433618d803584d603580d603580d603124c402f8cbc1 14 (Nat.sub j 48)
def linkIndex_256_leaf_4 (j : Nat) : Nat := unpackF 0x4b012c0498d260461d142450114042190613f14fa13d88ec53b00ec0 14 (Nat.sub j 64)
def linkIndex_256_leaf_5 (j : Nat) : Nat := unpackF 0x57095c057015c057015255481520540548451094024d193214c052c2 14 (Nat.sub j 80)
def linkIndex_256_leaf_6 (j : Nat) : Nat := unpackF 0x608182060057845e016e55b816e05b816e0599166059816225881601 14 (Nat.sub j 96)
def linkIndex_256_leaf_7 (j : Nat) : Nat := unpackF 0x6d01ac46895a2067899e06689962640d900638586461818606089820 14 (Nat.sub j 112)
def linkIndex_256_leaf_8 (j : Nat) : Nat := unpackF 0x7601d80748dcc37301cc07095c207081c206f0dbc06d8db606d81b41 14 (Nat.sub j 128)
def linkIndex_256_leaf_9 (j : Nat) : Nat := unpackF 0x85820e4828a0a0810e0407e95fa07c15f007b85ee07991e607889d85 14 (Nat.sub j 144)
def linkIndex_256_leaf_10 (j : Nat) : Nat := unpackF 0x9586560948a52094065009386464900e3e18f0636385c21608582160 14 (Nat.sub j 160)
def linkIndex_256_leaf_11 (j : Nat) : Nat := unpackF 0xa282862a1828229e167619d067409a966a09a0668099866419696581 14 (Nat.sub j 176)
def linkIndex_256_leaf_12 (j : Nat) : Nat := unpackF 0xaf06b82ae02b42ab12aa1aa82a62a906a21a4a2920a4828e2a3828a2 14 (Nat.sub j 192)
def linkIndex_256_leaf_13 (j : Nat) : Nat := unpackF 0xc102f86be02f80be02f04bc02f00bc02e46b80ad46b486ce2b28abe6 14 (Nat.sub j 208)
def linkIndex_256_leaf_14 (j : Nat) : Nat := unpackF 0xcc0b300ca13280c88f201c8031a3c58b160c507140c4870e2c117040 14 (Nat.sub j 224)
def linkIndex_256_leaf_15 (j : Nat) : Nat := unpackF 0xe8839e2e68b8e6e28b8a0df9b745da1b661d88b601d597370cd83341 14 (Nat.sub j 240)
def linkIndex_256_leaf_16 (j : Nat) : Nat := unpackF 0xf493d20f30fc25f083c20f083c20ee93ba0ec93b20eb8ba45e903a21 14 (Nat.sub j 256)
def linkIndex_256_leaf_17 (j : Nat) : Nat := unpackF 0xf703da1 14 (Nat.sub j 272)
def linkIndex_256_node_0 (j : Nat) : Nat := Bool.rec (linkIndex_256_leaf_1 j) (linkIndex_256_leaf_0 j) (Nat.blt j 16)
def linkIndex_256_node_1 (j : Nat) : Nat := Bool.rec (linkIndex_256_leaf_3 j) (linkIndex_256_leaf_2 j) (Nat.blt j 48)
def linkIndex_256_node_2 (j : Nat) : Nat := Bool.rec (linkIndex_256_node_1 j) (linkIndex_256_node_0 j) (Nat.blt j 32)
def linkIndex_256_node_3 (j : Nat) : Nat := Bool.rec (linkIndex_256_leaf_5 j) (linkIndex_256_leaf_4 j) (Nat.blt j 80)
def linkIndex_256_node_4 (j : Nat) : Nat := Bool.rec (linkIndex_256_leaf_8 j) (linkIndex_256_leaf_7 j) (Nat.blt j 128)
def linkIndex_256_node_5 (j : Nat) : Nat := Bool.rec (linkIndex_256_node_4 j) (linkIndex_256_leaf_6 j) (Nat.blt j 112)
def linkIndex_256_node_6 (j : Nat) : Nat := Bool.rec (linkIndex_256_node_5 j) (linkIndex_256_node_3 j) (Nat.blt j 96)
def linkIndex_256_node_7 (j : Nat) : Nat := Bool.rec (linkIndex_256_node_6 j) (linkIndex_256_node_2 j) (Nat.blt j 64)
def linkIndex_256_node_8 (j : Nat) : Nat := Bool.rec (linkIndex_256_leaf_10 j) (linkIndex_256_leaf_9 j) (Nat.blt j 160)
def linkIndex_256_node_9 (j : Nat) : Nat := Bool.rec (linkIndex_256_leaf_12 j) (linkIndex_256_leaf_11 j) (Nat.blt j 192)
def linkIndex_256_node_10 (j : Nat) : Nat := Bool.rec (linkIndex_256_node_9 j) (linkIndex_256_node_8 j) (Nat.blt j 176)
def linkIndex_256_node_11 (j : Nat) : Nat := Bool.rec (linkIndex_256_leaf_14 j) (linkIndex_256_leaf_13 j) (Nat.blt j 224)
def linkIndex_256_node_12 (j : Nat) : Nat := Bool.rec (linkIndex_256_leaf_17 j) (linkIndex_256_leaf_16 j) (Nat.blt j 272)
def linkIndex_256_node_13 (j : Nat) : Nat := Bool.rec (linkIndex_256_node_12 j) (linkIndex_256_leaf_15 j) (Nat.blt j 256)
def linkIndex_256_node_14 (j : Nat) : Nat := Bool.rec (linkIndex_256_node_13 j) (linkIndex_256_node_11 j) (Nat.blt j 240)
def linkIndex_256_node_15 (j : Nat) : Nat := Bool.rec (linkIndex_256_node_14 j) (linkIndex_256_node_10 j) (Nat.blt j 208)
def linkIndex_256_node_16 (j : Nat) : Nat := Bool.rec (linkIndex_256_node_15 j) (linkIndex_256_node_7 j) (Nat.blt j 144)
def linkIndex_256 (j : Nat) : Nat := forceW j (fun q => linkIndex_256_node_16 q)
set_option maxRecDepth 10000 in
def packedNum_17 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x20b8000f, 0x465e06c0, 0x9a427320, 0xe0bcf815, 0x37478668, 0xd3a1da60, 0xaa4aa20f, 0x96b65276, 0xeec4bdba, 0x7726])
def linkData_256_leaf_0 (j : Nat) : Nat := unpackF packedNum_17 19 (Nat.sub j 0)
set_option maxRecDepth 10000 in
def packedNum_18 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x319bc53f, 0x77068de0, 0x4423f85c, 0x711c0421, 0x4f0609c0, 0x84c9a078, 0xbc663253, 0x210e23f1, 0xe4190c75, 0x2248])
def linkData_256_leaf_1 (j : Nat) : Nat := unpackF packedNum_18 19 (Nat.sub j 16)
set_option maxRecDepth 10000 in
def packedNum_19 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x52711a4b, 0x865293c9, 0x1674b2ae, 0x41380617, 0x4c0329c0, 0xa26014, 0x42980417, 0x200255c0, 0x80b97015, 0x289])
def linkData_256_leaf_2 (j : Nat) : Nat := unpackF packedNum_19 19 (Nat.sub j 32)
set_option maxRecDepth 10000 in
def packedNum_20 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x81b03424, 0x9c151302, 0x865410c0, 0xb8d834a4, 0x310e4741, 0x201c838, 0x9a54124a, 0x1c03e380, 0x20f08423, 0x885])
def linkData_256_leaf_3 (j : Nat) : Nat := unpackF packedNum_20 19 (Nat.sub j 48)
set_option maxRecDepth 10000 in
def packedNum_21 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xe9d05936, 0x680e4d02, 0x583c082, 0x71303a12, 0x5c0fa881, 0x4528085, 0x26024d2, 0xa4082441, 0x254d047, 0x11c8])
def linkData_256_leaf_4 (j : Nat) : Nat := unpackF packedNum_21 19 (Nat.sub j 64)
set_option maxRecDepth 10000 in
def packedNum_22 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xe998343e, 0x762a4dc4, 0xc13f16a, 0x89101c26, 0x4c14a782, 0x50980ac, 0x80982c4e, 0x260b93c0, 0x8294d05f, 0x1886])
def linkData_256_leaf_5 (j : Nat) : Nat := unpackF packedNum_22 19 (Nat.sub j 80)
set_option maxRecDepth 10000 in
def packedNum_23 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xb1c0bd48, 0x74330d84, 0x818421a0, 0x51301022, 0x4e1089a1, 0x46aa0860, 0xc8683652, 0x26828451, 0xc3b53444, 0x5a9])
def linkData_256_leaf_6 (j : Nat) : Nat := unpackF packedNum_23 19 (Nat.sub j 96)
set_option maxRecDepth 10000 in
def packedNum_24 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1a48fb41, 0x883c1108, 0xf748104, 0x91707f1a, 0x5c13c881, 0x85aa0d6, 0x1a983bd7, 0x920a2342, 0x84517052, 0x1526])
def linkData_256_leaf_7 (j : Nat) : Nat := unpackF packedNum_24 19 (Nat.sub j 112)
set_option maxRecDepth 10000 in
def packedNum_25 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5200255c, 0x480b9708, 0x685c158, 0x85308e9e, 0x5c16c884, 0x93ae0da, 0x7c684351, 0x1b12c351, 0xc4f4d898, 0x2846])
def linkData_256_leaf_8 (j : Nat) : Nat := unpackF packedNum_25 19 (Nat.sub j 128)
set_option maxRecDepth 10000 in
def packedNum_26 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x7a69463a, 0x4847d387, 0x13924268, 0xd0907926, 0x24104784, 0x7ba6138, 0x82685311, 0x2807d441, 0x4996077, 0x2a69])
def linkData_256_leaf_9 (j : Nat) : Nat := unpackF packedNum_26 19 (Nat.sub j 144)
set_option maxRecDepth 10000 in
def packedNum_27 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8a00c424, 0x80254d07, 0x159341ec, 0x88e0af1a, 0x401f4a05, 0xb41a0fd, 0xe4685b4d, 0x28176382, 0xc5f13881, 0x30a9])
def linkData_256_leaf_10 (j : Nat) : Nat := unpackF packedNum_27 19 (Nat.sub j 160)
set_option maxRecDepth 10000 in
def packedNum_28 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x41b1823a, 0x48638e8c, 0x19826328, 0x8130ce22, 0x3d3525a6, 0x8e6a79ad, 0xd6847690, 0x211b14e3, 0x46f938dd, 0x3868])
def linkData_256_leaf_11 (j : Nat) : Nat := unpackF packedNum_28 19 (Nat.sub j 176)
set_option maxRecDepth 10000 in
def packedNum_29 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2921b434, 0x88728f0e, 0x1b13c3a0, 0x5d20dda0, 0x25368587, 0xe09e9dd, 0x8a78788f, 0x929ca3c3, 0xa724b4f2, 0x3da4])
def linkData_256_leaf_12 (j : Nat) : Nat := unpackF packedNum_29 19 (Nat.sub j 192)
set_option maxRecDepth 10000 in
def packedNum_30 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa131b92d, 0x7a84138f, 0x2224f43c, 0xe53917a5, 0x4e3fc847, 0x105a5206, 0x1a6880d2, 0x201e6344, 0xa854d501, 0x40a7])
def linkData_256_leaf_13 (j : Nat) : Nat := unpackF packedNum_30 19 (Nat.sub j 208)
set_option maxRecDepth 10000 in
def packedNum_31 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc122194d, 0x9889110f, 0x2185c408, 0x209914a2, 0x353c0688, 0x10612232, 0x6a78790d, 0x27240264, 0xa0249924, 0x4ac7])
def linkData_256_leaf_14 (j : Nat) : Nat := unpackF packedNum_31 19 (Nat.sub j 224)
set_option maxRecDepth 10000 in
def packedNum_32 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2a725a4f, 0x2c0b9392, 0xa4d35020, 0x4534169e, 0x24028289, 0x1626244, 0x32489417, 0xba5d440, 0xa921340e, 0x4ca4])
def linkData_256_leaf_15 (j : Nat) : Nat := unpackF packedNum_32 19 (Nat.sub j 240)
set_option maxRecDepth 10000 in
def packedNum_33 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8a6a693d, 0x9a080553, 0xa6f4d4a0, 0xb0f4120a, 0x264f0480, 0x1401a27c, 0x602ca10f, 0xd078170, 0xaa3494c2, 0x5325])
def linkData_256_leaf_16 (j : Nat) : Nat := unpackF packedNum_33 19 (Nat.sub j 256)
set_option maxRecDepth 10000 in
def packedNum_34 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc9bac135, 0x7e4a4f56, 0xb05455d2, 0xa53d88a6, 0x3666c68c, 0x9a31c33e, 0x6828d38e, 0x1d292380, 0x8120514b, 0x982])
def linkData_256_leaf_17 (j : Nat) : Nat := unpackF packedNum_34 19 (Nat.sub j 272)
set_option maxRecDepth 10000 in
def packedNum_35 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xd1a29d4c, 0x4caf8d95, 0x2a82a540, 0xd4d9589a, 0x3454868a, 0x9520b2ad, 0x6258ab06, 0xaab53c5, 0xcb14f83e, 0x27a9])
def linkData_256_leaf_18 (j : Nat) : Nat := unpackF packedNum_35 19 (Nat.sub j 288)
set_option maxRecDepth 10000 in
def packedNum_36 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x9252ca46, 0x984d0916, 0x2d52459a, 0xf4f0280a, 0x345ba984, 0x1731c2e2, 0xaa48b353, 0xa22ec345, 0xbd9109e, 0x5fc9])
def linkData_256_leaf_19 (j : Nat) : Nat := unpackF packedNum_36 19 (Nat.sub j 304)
set_option maxRecDepth 10000 in
def packedNum_37 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa1a08b5c, 0x48bc4d09, 0x2fa4c5e0, 0x3d31811a, 0x4d6146c2, 0x42a0a30f, 0x286c2105, 0x963183a6, 0xcb75194e, 0x63c8])
def linkData_256_leaf_20 (j : Nat) : Nat := unpackF packedNum_37 19 (Nat.sub j 320)
set_option maxRecDepth 10000 in
def packedNum_38 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xe3264a, 0x28aa4b15, 0x3214c0b0, 0x80502e0a, 0x445d8681, 0x197222c5, 0x6298bc09, 0x9eb2d2f6, 0xccc4b99c, 0xd82])
def linkData_256_leaf_21 (j : Nat) : Nat := unpackF packedNum_38 19 (Nat.sub j 336)
set_option maxRecDepth 10000 in
def packedNum_39 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa96ae125, 0x7ac24d57, 0x3414d63a, 0x84f16692, 0x251202ec, 0x84a0ab49, 0x18341c05, 0x9ab51253, 0xabf4f572, 0x64a9])
def linkData_256_leaf_22 (j : Nat) : Nat := unpackF packedNum_39 19 (Nat.sub j 352)
set_option maxRecDepth 10000 in
def packedNum_40 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa9a07414, 0x6e260556, 0x28c3f4c8, 0x78cdac97, 0x2c6c476d, 0x9b521359, 0xe684db92, 0x15b78276, 0xe950cdbe, 0x5307])
def linkData_256_leaf_23 (j : Nat) : Nat := unpackF packedNum_40 19 (Nat.sub j 368)
set_option maxRecDepth 10000 in
def packedNum_41 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x9f35926, 0x4ee108dc, 0xb9c2b730, 0x70f5d417, 0x3471098a, 0x1c69a391, 0x2040e50b, 0x122a04c7, 0x8e94f1d0, 0x5529])
def linkData_256_leaf_24 (j : Nat) : Nat := unpackF packedNum_41 19 (Nat.sub j 384)
set_option maxRecDepth 10000 in
def packedNum_42 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x21c39424, 0x98cc491d, 0xbb42575c, 0x70e4d41a, 0x3d6b2688, 0x9de26b04, 0x902af091, 0x159cc271, 0xaf20cd10, 0x7b06])
def linkData_256_leaf_25 (j : Nat) : Nat := unpackF packedNum_42 19 (Nat.sub j 400)
set_option maxRecDepth 10000 in
def packedNum_43 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1dbdc37, 0x7e4a0f5f, 0xa58437d8, 0x41353422, 0x2c6509ec, 0xdfd1bb81, 0x8848ff8f, 0x2e02c4c4, 0x8f4511e6, 0x70c7])
def linkData_256_leaf_26 (j : Nat) : Nat := unpackF packedNum_43 19 (Nat.sub j 416)
set_option maxRecDepth 10000 in
def packedNum_44 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa1e3892c, 0x38e44b1e, 0x1d026728, 0xb0f51415, 0x422607c0, 0x1762725c, 0xa0603305, 0x2e1303c7, 0x8e64b18a, 0x7c86])
def linkData_256_leaf_27 (j : Nat) : Nat := unpackF packedNum_44 19 (Nat.sub j 432)
set_option maxRecDepth 10000 in
def packedNum_45 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x89212c44, 0xb8fa5306, 0x39e3c632, 0x94b1ea1a, 0x4826088e, 0x1d4963e8, 0xe468b14d, 0x123f75c7, 0x8cc5309c, 0x1e08])
def linkData_256_leaf_28 (j : Nat) : Nat := unpackF packedNum_45 19 (Nat.sub j 448)
set_option maxRecDepth 10000 in
def packedNum_46 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1ae3ae3c, 0x4a5505e0, 0x9d835810, 0xa4d60892, 0x2d2ba4ad, 0x4ac0ac0d, 0x285a5709, 0x201dc358, 0x9081320e, 0x84a9])
def linkData_256_leaf_29 (j : Nat) : Nat := unpackF packedNum_46 19 (Nat.sub j 464)
set_option maxRecDepth 10000 in
def packedNum_47 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x20bc294d, 0x730c094b, 0xc3925458, 0xa059b69a, 0x2d2e24a5, 0x4b60ac35, 0x785a5c09, 0x1c230398, 0x11a])
def linkData_256_leaf_30 (j : Nat) : Nat := unpackF packedNum_47 19 (Nat.sub j 480)
def linkData_256_node_0 (j : Nat) : Nat := Bool.rec (linkData_256_leaf_2 j) (linkData_256_leaf_1 j) (Nat.blt j 32)
def linkData_256_node_1 (j : Nat) : Nat := Bool.rec (linkData_256_node_0 j) (linkData_256_leaf_0 j) (Nat.blt j 16)
def linkData_256_node_2 (j : Nat) : Nat := Bool.rec (linkData_256_leaf_4 j) (linkData_256_leaf_3 j) (Nat.blt j 64)
def linkData_256_node_3 (j : Nat) : Nat := Bool.rec (linkData_256_leaf_6 j) (linkData_256_leaf_5 j) (Nat.blt j 96)
def linkData_256_node_4 (j : Nat) : Nat := Bool.rec (linkData_256_node_3 j) (linkData_256_node_2 j) (Nat.blt j 80)
def linkData_256_node_5 (j : Nat) : Nat := Bool.rec (linkData_256_node_4 j) (linkData_256_node_1 j) (Nat.blt j 48)
def linkData_256_node_6 (j : Nat) : Nat := Bool.rec (linkData_256_leaf_8 j) (linkData_256_leaf_7 j) (Nat.blt j 128)
def linkData_256_node_7 (j : Nat) : Nat := Bool.rec (linkData_256_leaf_10 j) (linkData_256_leaf_9 j) (Nat.blt j 160)
def linkData_256_node_8 (j : Nat) : Nat := Bool.rec (linkData_256_node_7 j) (linkData_256_node_6 j) (Nat.blt j 144)
def linkData_256_node_9 (j : Nat) : Nat := Bool.rec (linkData_256_leaf_12 j) (linkData_256_leaf_11 j) (Nat.blt j 192)
def linkData_256_node_10 (j : Nat) : Nat := Bool.rec (linkData_256_leaf_14 j) (linkData_256_leaf_13 j) (Nat.blt j 224)
def linkData_256_node_11 (j : Nat) : Nat := Bool.rec (linkData_256_node_10 j) (linkData_256_node_9 j) (Nat.blt j 208)
def linkData_256_node_12 (j : Nat) : Nat := Bool.rec (linkData_256_node_11 j) (linkData_256_node_8 j) (Nat.blt j 176)
def linkData_256_node_13 (j : Nat) : Nat := Bool.rec (linkData_256_node_12 j) (linkData_256_node_5 j) (Nat.blt j 112)
def linkData_256_node_14 (j : Nat) : Nat := Bool.rec (linkData_256_leaf_16 j) (linkData_256_leaf_15 j) (Nat.blt j 256)
def linkData_256_node_15 (j : Nat) : Nat := Bool.rec (linkData_256_leaf_18 j) (linkData_256_leaf_17 j) (Nat.blt j 288)
def linkData_256_node_16 (j : Nat) : Nat := Bool.rec (linkData_256_node_15 j) (linkData_256_node_14 j) (Nat.blt j 272)
def linkData_256_node_17 (j : Nat) : Nat := Bool.rec (linkData_256_leaf_20 j) (linkData_256_leaf_19 j) (Nat.blt j 320)
def linkData_256_node_18 (j : Nat) : Nat := Bool.rec (linkData_256_leaf_22 j) (linkData_256_leaf_21 j) (Nat.blt j 352)
def linkData_256_node_19 (j : Nat) : Nat := Bool.rec (linkData_256_node_18 j) (linkData_256_node_17 j) (Nat.blt j 336)
def linkData_256_node_20 (j : Nat) : Nat := Bool.rec (linkData_256_node_19 j) (linkData_256_node_16 j) (Nat.blt j 304)
def linkData_256_node_21 (j : Nat) : Nat := Bool.rec (linkData_256_leaf_24 j) (linkData_256_leaf_23 j) (Nat.blt j 384)
def linkData_256_node_22 (j : Nat) : Nat := Bool.rec (linkData_256_leaf_26 j) (linkData_256_leaf_25 j) (Nat.blt j 416)
def linkData_256_node_23 (j : Nat) : Nat := Bool.rec (linkData_256_node_22 j) (linkData_256_node_21 j) (Nat.blt j 400)
def linkData_256_node_24 (j : Nat) : Nat := Bool.rec (linkData_256_leaf_28 j) (linkData_256_leaf_27 j) (Nat.blt j 448)
def linkData_256_node_25 (j : Nat) : Nat := Bool.rec (linkData_256_leaf_30 j) (linkData_256_leaf_29 j) (Nat.blt j 480)
def linkData_256_node_26 (j : Nat) : Nat := Bool.rec (linkData_256_node_25 j) (linkData_256_node_24 j) (Nat.blt j 464)
def linkData_256_node_27 (j : Nat) : Nat := Bool.rec (linkData_256_node_26 j) (linkData_256_node_23 j) (Nat.blt j 432)
def linkData_256_node_28 (j : Nat) : Nat := Bool.rec (linkData_256_node_27 j) (linkData_256_node_20 j) (Nat.blt j 368)
def linkData_256_node_29 (j : Nat) : Nat := Bool.rec (linkData_256_node_28 j) (linkData_256_node_13 j) (Nat.blt j 240)
def linkData_256 (j : Nat) : Nat := forceW j (fun q => linkData_256_node_29 q)
def l_256 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_256 linkData_256 5 10 6 p t))
set_option maxRecDepth 10000 in
def packedNum_48 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x500050, 0x0, 0x2020000, 0x40000000, 0x404040, 0x28000000, 0x82808, 0x4000000, 0x40404, 0xa0a00000, 0x8080, 0x14000000, 0x1400, 0x2828000, 0x280, 0x50000000, 0x50, 0xa0a0a00, 0xa, 0x1400140, 0x140, 0x8000808, 0x808, 0x1010101, 0xa0000101, 0x208080a0, 0x14000020, 0x10040414, 0x2000010, 0x2020202, 0x2])
def cacheDict_256_leaf_0 (j : Nat) : Nat := unpackF packedNum_48 61 (Nat.sub j 0)
set_option maxRecDepth 10000 in
def packedNum_49 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50105010, 0x5010, 0xa080a08, 0x40000a08, 0x40000141, 0x28000141, 0x28002828, 0x5000028, 0x5010105, 0x80800005, 0xa0a08080, 0x14140000, 0x14141010, 0x2828000, 0x2828280, 0x50505000, 0x505050, 0x2000000, 0x2000002, 0x41400000, 0x400001, 0x80008, 0x80008, 0x1010101, 0xa0010001, 0x20a0a0a0, 0x4002000, 0x4000404, 0x404, 0x82800000, 0x82])
def cacheDict_256_leaf_1 (j : Nat) : Nat := unpackF packedNum_49 61 (Nat.sub j 16)
set_option maxRecDepth 10000 in
def packedNum_50 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x105050, 0x105050, 0x2020a0a, 0x40020a0a, 0x41414141, 0x4141, 0x2800, 0x5002000, 0x505, 0x400, 0xa080, 0x80, 0x1414, 0x20010, 0x20002, 0x50004002, 0x40004000, 0xa000a00, 0x8000800, 0x41014100, 0x1000101, 0x28282828, 0x200020, 0x50005, 0xa0040005, 0xa08080a0, 0x14008000, 0x14001400, 0x2001004, 0x2000202, 0x202])
def cacheDict_256_leaf_2 (j : Nat) : Nat := unpackF packedNum_50 61 (Nat.sub j 32)
set_option maxRecDepth 10000 in
def packedNum_51 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x505050, 0x404040, 0x0, 0x40080a0a, 0x40010141, 0x28010141, 0x28002828, 0x5002028, 0x5050405, 0xa0a00405, 0xa0a0a0a0, 0x80, 0x0, 0x80000014, 0x80000002, 0x50505002, 0x50000040, 0xa000000, 0xa00000a, 0x41414140, 0x1400001, 0x80008, 0x280008, 0x0, 0x20050005, 0xa0002000, 0x1400a000, 0x14001400, 0x2801400, 0x2820282, 0x280])
def cacheDict_256_leaf_3 (j : Nat) : Nat := unpackF packedNum_51 61 (Nat.sub j 48)
set_option maxRecDepth 10000 in
def packedNum_52 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x40505050, 0x500050, 0xa0a0a0a, 0x400a000a, 0x40004040, 0x28014040, 0x28002828, 0x2828, 0x10000, 0x20010000, 0x20002000, 0x4042000, 0x4040000, 0x400, 0x80000000, 0x10000080, 0x10000000, 0x2000010, 0x2000002, 0x1014142, 0x40400001, 0x28082800, 0x8080000, 0x5050000, 0xa1010000, 0xa0a0a0, 0x202000, 0x4000000, 0x80840404, 0x80800000, 0x8080])
def cacheDict_256_leaf_4 (j : Nat) : Nat := unpackF packedNum_52 61 (Nat.sub j 64)
set_option maxRecDepth 10000 in
def packedNum_53 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x100010, 0x10101010, 0x2000200, 0x42020202, 0x40404040, 0x28404040, 0x8082808, 0x80808, 0x1050500, 0xa0a10101, 0x2020a0a0, 0x10102020, 0x10101010, 0x404, 0x82828000, 0x505080, 0x10505000, 0x20a0a10, 0x20a0a00, 0x40414142, 0x40414140, 0x28282828, 0x8082828, 0x50000, 0x1050000, 0x20a000, 0x1420a000, 0x10001400, 0x2841400, 0x2800280, 0x8280])
def cacheDict_256_leaf_5 (j : Nat) : Nat := unpackF packedNum_53 61 (Nat.sub j 80)
set_option maxRecDepth 10000 in
def packedNum_54 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x10500050, 0x10500050, 0xa0000, 0x420a0202, 0x40014040, 0x414040, 0x28000000, 0x5082808, 0x5000500, 0x20a10501, 0x20a020a0, 0x1420a0, 0x14140014, 0x82828414, 0x82828002, 0x82])
def cacheDict_256_leaf_6 (j : Nat) : Nat := unpackF packedNum_54 61 (Nat.sub j 96)
def cacheDict_256_node_0 (j : Nat) : Nat := Bool.rec (cacheDict_256_leaf_2 j) (cacheDict_256_leaf_1 j) (Nat.blt j 32)
def cacheDict_256_node_1 (j : Nat) : Nat := Bool.rec (cacheDict_256_node_0 j) (cacheDict_256_leaf_0 j) (Nat.blt j 16)
def cacheDict_256_node_2 (j : Nat) : Nat := Bool.rec (cacheDict_256_leaf_4 j) (cacheDict_256_leaf_3 j) (Nat.blt j 64)
def cacheDict_256_node_3 (j : Nat) : Nat := Bool.rec (cacheDict_256_leaf_6 j) (cacheDict_256_leaf_5 j) (Nat.blt j 96)
def cacheDict_256_node_4 (j : Nat) : Nat := Bool.rec (cacheDict_256_node_3 j) (cacheDict_256_node_2 j) (Nat.blt j 80)
def cacheDict_256_node_5 (j : Nat) : Nat := Bool.rec (cacheDict_256_node_4 j) (cacheDict_256_node_1 j) (Nat.blt j 48)
def cacheDict_256 (j : Nat) : Nat := forceW j (fun q => cacheDict_256_node_5 q)
set_option maxRecDepth 10000 in
def packedNum_55 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf8909047, 0xa4, 0x0, 0x0, 0x42455800, 0x3149f182, 0x909, 0x0, 0x25500000, 0x27c60902, 0x98a42415, 0x484, 0x0, 0x182a48d5, 0xc022b49f, 0x4c521208, 0x242, 0xc1235400, 0xa7529cf8, 0x48482a40, 0x90931, 0x110c0000, 0x267497c6, 0x40a75225, 0x3148482a, 0x40000909, 0x2f8c0235, 0xa44a4d29, 0x93148482, 0x90, 0x24249940, 0x5ab49f18, 0x931484d, 0x9, 0x93540000, 0xd592f8c0, 0x4d5a44a4, 0x9093148, 0x50000000, 0x63e3024d, 0x6a92994a, 0x24c52135, 0x24, 0x86093540, 0x606557c4, 0x1484d5a4, 0x9093, 0x24d50000, 0xf4a3be24, 0x1356a988, 0x2424c52, 0x55000000, 0x9cf8c122, 0x8a426752, 0x4849, 0x0, 0xe8660d10, 0x3e250e94, 0x498a4267, 0x48, 0xc443000, 0xc0c9d0cc, 0x9f128748, 0x24c52133, 0x4c800024, 0xd8303031, 0x48c0c9d0, 0x339f1287, 0x2424c521])
def cacheRows_256_leaf_0 (j : Nat) : Nat := unpackF packedNum_55 138 (Nat.sub j 0)
set_option maxRecDepth 10000 in
def packedNum_56 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcc0f443, 0x748c0f9d, 0x1339f128, 0x2424c52, 0x3d4c800, 0x9d0d8303, 0x28748c0f, 0x521339f1, 0x4332424c, 0x36149818, 0x3e250e74, 0x498a4267, 0xc0000048, 0x4e606110, 0x1ce86c29, 0x84ce7c4a, 0x909314, 0xf1835400, 0xac58a539, 0x484ce9c4, 0x90931, 0xd100000, 0x267497c6, 0x42675225, 0x48498a, 0x30000000, 0x93a49844, 0x9339f64c, 0x2133a912, 0x2424c5, 0x526110c0, 0xe7ca6749, 0xcea44a4c, 0x90931484, 0x83540000, 0xd29d25f1, 0x4cea44a4, 0x9093148, 0x50000000, 0xf182430d, 0xa9181939, 0x24c52133, 0x24, 0x90f3540, 0x607ce7c6, 0x1484cea4, 0x9093, 0x48d50000, 0x99294e30, 0x133a73ec, 0x2424c52, 0x54000000, 0x9ca4c123, 0xe9cf94d2, 0x931484c, 0x9, 0xe666110c, 0xa924ce94, 0x4ce9cf94, 0x9093148, 0x9265000, 0x94e7c609, 0x4c52133a, 0x242, 0xd5000000, 0x293e3024, 0x3a712b16, 0x424c5213, 0x2])
def cacheRows_256_leaf_1 (j : Nat) : Nat := unpackF packedNum_56 138 (Nat.sub j 16)
set_option maxRecDepth 10000 in
def packedNum_57 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf8609443, 0x148c0cb0, 0x133a712b, 0x2424c52, 0x24d5000, 0x933a4be3, 0x2133a912, 0x2424c5, 0x35400000, 0xe7c48609, 0xcea46064, 0x90931484, 0xc0000000, 0x92182510, 0x64e7ca54, 0x84cea460, 0x909314, 0x90935400, 0x94d25260, 0x484ce9cf, 0x90931, 0x510c0000, 0xce933302, 0xcf94a924, 0x31484ce9, 0x50000909, 0x50cc0924, 0x30f8943a, 0x909, 0x0, 0x1824d500, 0x8194a198, 0x3e250e91, 0x2424c, 0x94430000, 0x5bb70c60, 0x9181948c, 0x4c3e250e, 0xc8000242, 0xb5686254, 0x8c5bb632, 0xe918194, 0x424c3e25, 0xcc093542, 0x62ddba50, 0xf8943a4, 0x9093, 0x6110c000, 0x35ebd286, 0xa462ddb1, 0x930f8943, 0x32000090, 0x49492185, 0xb135ebc3, 0x43a462dd, 0x90930f89, 0x81e24d50, 0x181f4a19, 0xc3e250e9, 0x2424, 0x9443000, 0x7c2a508c, 0xe9181f0c, 0x24c3e250, 0x10c00024, 0xe3c31e25, 0x607d2311, 0xf8943a4, 0x9093])
def cacheRows_256_leaf_2 (j : Nat) : Nat := unpackF packedNum_57 138 (Nat.sub j 32)
set_option maxRecDepth 10000 in
def packedNum_58 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcc09354, 0x4623d28f, 0x30f8943a, 0x909, 0x66110c00, 0x133694d8, 0x3a4623c7, 0x930f894, 0x25500009, 0x292f8c09, 0x98a44a4d, 0x484, 0x0, 0xc97c60d5, 0x4899b4a6, 0x4c522526, 0x242, 0xc0535400, 0x42d292f8, 0x48949922, 0x90931, 0x4d500000, 0x25f18182, 0x52691819, 0x2424c522, 0x40000000, 0xc6078935, 0xa4607c97, 0x93148949, 0x90, 0x14249940, 0xaa4f8c12, 0x930f8c0, 0x9, 0x92650000, 0x3e6c6090, 0xc3e30da9, 0x2424, 0x50000000, 0xf3a3048d, 0x9b097549, 0x24c3e30d, 0x24, 0x86092550, 0x606527c4, 0x48498a4, 0x0, 0x24d50000, 0xf1df1218, 0x303290c8, 0x2424c52, 0x43000000, 0x9af890c4, 0xc8f1c4cd, 0x52303290, 0x2424c, 0x2182510c, 0xc77cb161, 0xc0ca4323, 0x9093148, 0x9354000, 0xdbe36486, 0x8c0ca4f8, 0x909314, 0x10c00000, 0x1f201825, 0xf8d9b248, 0x148c0ca4, 0x9093])
def cacheRows_256_leaf_3 (j : Nat) : Nat := unpackF packedNum_58 138 (Nat.sub j 48)
set_option maxRecDepth 10000 in
def packedNum_59 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x48609354, 0x4f93be4e, 0x3148c0ca, 0x909, 0x82499400, 0xa4f8c121, 0x93148c0c, 0x90, 0x35400000, 0xb7c48609, 0xca462dd, 0x9093148c, 0xc0000000, 0x3e242510, 0xddb195ab, 0x8c0ca462, 0x909314, 0x90926500, 0xedd27c60, 0x24c52316, 0x24, 0x8d500000, 0x5e93e304, 0x16ed89af, 0x2424c523, 0x50000000, 0x4878926, 0x303e93e3, 0x2424c52, 0x0, 0x1824d500, 0xf1949f12, 0x52303cc0, 0x2424c, 0x93540000, 0xd2766090, 0xc0f7c3dd, 0x9093148, 0x50000000, 0xf121e24d, 0xe9188f1d, 0x24c52303, 0x24, 0x89092550, 0x623d28ef, 0x48498a4, 0x0, 0x24d50000, 0xb4a6be24, 0x311e3899, 0x2424c52, 0x54000000, 0x9b1df123, 0x78e266d2, 0x93148c4, 0x9, 0x29af910c, 0xc72562c5, 0xc478e266, 0x9093148, 0x92443000, 0xf5fbf4a6, 0xe3899b1d, 0x24c52311, 0xd5000024, 0x29477c24, 0x1e392b16, 0x424c5231, 0x2])
def cacheRows_256_leaf_4 (j : Nat) : Nat := unpackF packedNum_59 138 (Nat.sub j 64)
set_option maxRecDepth 10000 in
def packedNum_60 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1c909354, 0xefafdfa5, 0x3148c478, 0x909, 0x424d5000, 0x594a3ac2, 0x2311e3be, 0x2424c5, 0x26500000, 0x77c60909, 0x52311e94, 0x2424c, 0x0, 0xbe3048d5, 0x3899b4a6, 0x4c52311e, 0x242, 0x90935400, 0x96525860, 0x48c478ef, 0x90931, 0x49940000, 0xf8d98242, 0x149f1ba4, 0x9093, 0x40000000, 0xc80c0935, 0x36490527, 0x93149f1b, 0x90, 0x2424d500, 0x84549f22, 0x527c6cd9, 0x2424c, 0x93540000, 0xd27c4888, 0xf1b36608, 0x9093149, 0x94000000, 0x39824249, 0x9f27a4f9, 0x909314, 0x0, 0xcc123540, 0x255d27ca, 0x149f274e, 0x9093, 0x24d50000, 0x549f3230, 0x7c9d3926, 0x2424c52, 0x54000000, 0x7cd49093, 0x74e61ad2, 0x93149f2, 0x9, 0x22024d50, 0x982149f1, 0xc527c9d3, 0x2424, 0x88156000, 0x4527c484, 0x2424, 0x0, 0x95400000, 0xa7be2424, 0x229089f4, 0x1212])
def cacheRows_256_leaf_5 (j : Nat) : Nat := unpackF packedNum_60 138 (Nat.sub j 80)
set_option maxRecDepth 10000 in
def packedNum_61 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa0909354, 0xef94529e, 0x114844f9, 0x909, 0x42095400, 0x9d4a73e2, 0x21222909, 0x1, 0x35400000, 0x4a539f12, 0xce9c22a5, 0x90911484, 0x0, 0x292420d5, 0x73e534a7, 0x4452133a, 0x242, 0x48015600, 0x40527c48, 0x7c2, 0x0, 0x49140000, 0x4e93e262, 0xc2401200, 0x7, 0x50000000, 0xc4c90925, 0x24009d27, 0xf8480, 0x0, 0x24249140, 0x2014e9be, 0x7c2405, 0x0, 0x92450000, 0x51a2f890, 0xf0901480, 0x1, 0x58000000, 0xbe24245, 0x1f09834a, 0x0, 0x0, 0xc9092550, 0x49bd282d, 0xf84c17c, 0x0, 0x24954000, 0x349f3924, 0x13060927, 0x3e, 0x54000000, 0x92f9c893, 0x9a44a4d2, 0x9830493, 0x1f, 0xd7ce510c, 0xc9133694, 0x939a44a4, 0x1f098304, 0x9354000, 0xcd27c649, 0x4939a4e4, 0x1f09830, 0xd5000000, 0xa33e2424, 0xe69398d4, 0xc260c124, 0x7])
def cacheRows_256_leaf_6 (j : Nat) : Nat := unpackF packedNum_61 138 (Nat.sub j 96)
set_option maxRecDepth 10000 in
def packedNum_62 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x6c909354, 0x4f8dd272, 0x8304939a, 0x1f09, 0x2510c00, 0x24829394, 0x9a4f8d9b, 0x9830493, 0x4430001f, 0x5a494909, 0x3e36e4da, 0xc124e69, 0x40007c26, 0xbe242499, 0x949a5260, 0x1f098348, 0x0, 0xf1235400, 0x66d29b05, 0x48949922, 0x1f0983, 0x4d500000, 0x49f2d242, 0x5264c15b, 0x7c260d22, 0x50000000, 0x26c90925, 0xa4f8dd28, 0xf84c1, 0x0, 0x2424d500, 0x2414a0a0, 0xd27c6cd9, 0x7c260, 0x93440000, 0xaaa4a890, 0x93e3704d, 0x3e1306, 0xc000000, 0x93424251, 0xd52a24d2, 0x49f1b826, 0x1f0983, 0x9092550, 0x4e527c7, 0xf84c1a5, 0x0, 0x24d50000, 0x349f2124, 0x8270e124, 0x7c260d2, 0x56000000, 0x7c484861, 0x7c24352, 0x0, 0x0, 0x72424954, 0x62f49f1, 0x3e12189, 0x0, 0x89354000, 0x4d292f8b, 0x8317a44a, 0x1f090c4, 0xd5000000, 0x9f121624, 0x5e917174, 0xc243120c, 0x7])
def cacheRows_256_leaf_7 (j : Nat) : Nat := unpackF packedNum_62 138 (Nat.sub j 112)
set_option maxRecDepth 10000 in
def packedNum_63 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x48589443, 0x749f274e, 0xc5e9171, 0x7c24312, 0x424d5000, 0x914a43e2, 0x20c5e917, 0x7c2431, 0x35400000, 0x24e5c909, 0x17a4f93d, 0xf090c483, 0xc0000001, 0x322e2510, 0x3a724ca9, 0x8317a4f9, 0x1f090c4, 0x90925500, 0xa852a0f8, 0xf8486a41, 0x0, 0x4d500000, 0x6693e242, 0xd42812b3, 0x7c243520, 0x40000000, 0x2f890935, 0xa44a4d09, 0x90d48350, 0x1f0, 0x12189540, 0x26f49b92, 0x3e1219f1, 0x0, 0x62650000, 0x497c4848, 0x35225269, 0x7c24, 0x50000000, 0x5be2424d, 0x6486974a, 0x24352252, 0x7c, 0x89063540, 0x266d29af, 0xd4894992, 0x1f090, 0x18954000, 0xf4939212, 0x121a93e4, 0x3e, 0x54000000, 0x64484863, 0x74e49952, 0x90d49f2, 0x1f, 0x1241910c, 0x3212c693, 0xf274e499, 0x1f090d49, 0x9156000, 0xe527cf09, 0x7c25, 0x0, 0x55800000, 0x9f121208, 0x2909054])
def cacheRows_256_leaf_8 (j : Nat) : Nat := unpackF packedNum_63 138 (Nat.sub j 128)
set_option maxRecDepth 10000 in
def packedNum_64 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50909255, 0x408a527c, 0x1484822, 0x0, 0x824d5000, 0x934a4be2, 0x20452912, 0xa42411, 0x25500000, 0x29cf8909, 0x82a40a75, 0x1484, 0x0, 0x3e2424d5, 0x712b1629, 0x4152053a, 0xa42, 0x90935400, 0xa4ce92f8, 0x4814ea44, 0x290905, 0x89540000, 0x49b92120, 0x209f126f, 0x521, 0x50000000, 0xc4848226, 0x25269497, 0xa424152, 0x0, 0x2408d500, 0x99b4a6be, 0x52252648, 0xa4241, 0x91560000, 0xd5a4f890, 0xa426a, 0x0, 0x54000000, 0x94324249, 0x5f128756, 0x52135, 0x0, 0x89092550, 0x4a4d592f, 0x1484d5a4, 0x0, 0x24d50000, 0xb25f121a, 0x2526ac91, 0xa426ad2, 0x55000000, 0x98f89092, 0x5aa4a652, 0x1484d, 0x0, 0x21210558, 0x90949f1, 0x29, 0x0, 0x9245000, 0x216a4f8b, 0x29090848, 0x0, 0x95400000, 0x9f162424, 0x109042d4, 0x5212])
def cacheRows_256_leaf_9 (j : Nat) : Nat := unpackF packedNum_64 138 (Nat.sub j 144)
set_option maxRecDepth 10000 in
def packedNum_65 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xfc909245, 0x8f823fa4, 0x29090, 0x0, 0x42491400, 0x8f693d2, 0xa42423e, 0x0, 0x15600000, 0x29cf8909, 0xa42675, 0x0, 0x40000000, 0x43242495, 0xf12874a7, 0x521339, 0x0, 0x90934400, 0xa1b0a4c0, 0x39f12873, 0x5213, 0x4d500000, 0x4a730242, 0x50e74361, 0xa42673e2, 0x50000000, 0xcdc90925, 0x7c49bd29, 0x1484ce, 0x0, 0x6e24d100, 0x22526749, 0xce7c49bd, 0x1484, 0x74430000, 0xcd9d364b, 0x91293244, 0x673e24de, 0xc8000a42, 0xe19b254, 0x44cd9cdf, 0xde912932, 0x42673e24, 0x5b85443a, 0x244859d2, 0x4de91293, 0xa42673e2, 0x154c8000, 0xcdf0e192, 0x93244859, 0xe24de912, 0x33a42673, 0xc3864894, 0x22526737, 0xce7c49bd, 0x1484, 0xe922510c, 0xce6f870c, 0x937a44a4, 0x29099cf8, 0x9344000, 0xbe1c3489, 0x9f126f39, 0x52133, 0xd5000000, 0x694e2424, 0xde737c38, 0x42673e24, 0xa])
def cacheRows_256_leaf_10 (j : Nat) : Nat := unpackF packedNum_65 138 (Nat.sub j 160)
set_option maxRecDepth 10000 in
def packedNum_66 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf8909255, 0xc4ac58a4, 0x1484ce9, 0x0, 0xc24d5000, 0x93629497, 0xe2562912, 0xa42674, 0x35400000, 0x7b148909, 0x58b0fb3e, 0x9099d389, 0xc0000002, 0x58a42510, 0x3e72572e, 0x8958b0fb, 0x29099d3, 0x90935400, 0x91d8a48c, 0x38958b0f, 0x29099d, 0x510c0000, 0xcec52662, 0xf91a324, 0x9d38958b, 0x50002909, 0xcf890926, 0x2562c529, 0xa42674e, 0x0, 0x7c24d500, 0x29362749, 0x4e256291, 0xa4267, 0x93540000, 0x64b14890, 0x9589cfb2, 0x29099d38, 0x50000000, 0x9292424d, 0x273e5362, 0x2674e256, 0xa4, 0x89092650, 0x1e94e8ef, 0x42674e25, 0xa, 0x48d50000, 0xb4a74d7c, 0x251e3899, 0xa42674e, 0x43000000, 0xc94a6924, 0x99b39f64, 0x4e251e38, 0xa4267, 0x72424d50, 0x3ec99294, 0x74e251e7, 0xa426, 0x9443000, 0x3aea4b89, 0xe73ec992, 0x2674e251, 0xd50000a4, 0xa3a92424, 0x1e73e534, 0x42674e25, 0xa])
def cacheRows_256_leaf_11 (j : Nat) : Nat := unpackF packedNum_66 138 (Nat.sub j 176)
set_option maxRecDepth 10000 in
def packedNum_67 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x48909443, 0x31d4debd, 0x251e73e5, 0xa42674e, 0x42495400, 0xb56a73e2, 0x2133a912, 0x5, 0x35400000, 0x4b538909, 0x5a9cfb26, 0x9099d489, 0x2, 0x121c24d5, 0xd4e1d39f, 0x6752256a, 0xa42, 0x90925500, 0xa4ce92f8, 0x484cea44, 0x1, 0x8d500000, 0x3a6c97c4, 0x5264899b, 0xa4267522, 0x40000000, 0x2f890535, 0x92242ce9, 0x99d48949, 0x290, 0x2424d500, 0xec992749, 0x52252673, 0xa4267, 0x94430000, 0x5cb93a48, 0x73ec9909, 0x67522526, 0x50000a42, 0x4a92424d, 0x673e533a, 0x26752252, 0xa4, 0x89092650, 0x2694e92f, 0x42675225, 0xa, 0x24d50000, 0x99294924, 0x252673ec, 0xa426752, 0x43000000, 0xb94a4894, 0xec99095c, 0x52252673, 0xa4267, 0x22424914, 0x4e7d9325, 0xa4267, 0x0, 0x9344000, 0x95cb9489, 0xa73ec990, 0x52133, 0x95400000, 0x294e2424, 0x3a73ec99, 0x5213])
def cacheRows_256_leaf_12 (j : Nat) : Nat := unpackF packedNum_67 138 (Nat.sub j 192)
set_option maxRecDepth 10000 in
def packedNum_68 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x38909354, 0x84ae5ca5, 0x9d39f64c, 0x2909, 0x42491400, 0x7ca69292, 0xa42674e, 0x0, 0x34400000, 0x3a4cc909, 0x3e52a493, 0x52133a7, 0x40000000, 0x29242495, 0x73e534a7, 0x52133a, 0x0, 0x90935400, 0x99d29ccc, 0x39f29524, 0x29099d, 0x45180000, 0xe943242, 0x3e25, 0x0, 0x50000000, 0x50db8924, 0x870c937a, 0x1f12, 0x0, 0x24249540, 0x33d4a19e, 0x3e250e94, 0x0, 0x92550000, 0xd286bc90, 0x943a50d7, 0xf8, 0x58000000, 0x1be24245, 0x1f12874a, 0x0, 0x0, 0xc9092550, 0xf8dd2866, 0xf8943a4, 0x0, 0x24954000, 0xf4a1a724, 0x250e93e4, 0x3e, 0x55000000, 0x7c789092, 0x3a50cf52, 0xf894, 0x0, 0x72424518, 0x3e24de93, 0x0, 0x0, 0x9255000, 0xd5274dc9, 0x89376e25, 0xf, 0x95400000, 0x9b92121c, 0xddb890f4, 0x3e24])
def cacheRows_256_leaf_13 (j : Nat) : Nat := unpackF packedNum_68 138 (Nat.sub j 208)
set_option maxRecDepth 10000 in
def packedNum_69 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x25b89245, 0xf48949a5, 0x1f126, 0x0, 0x204d5000, 0x34a4b71, 0x22526489, 0x7c49bd, 0x44300000, 0xf9f25b89, 0x8903480c, 0xbd225264, 0x80007c49, 0x6292254c, 0xcf9edf1, 0x64890348, 0x49bd2252, 0xb814437c, 0x44cda535, 0x26489032, 0xc49bd225, 0xd4c80007, 0x655294d, 0x3244cd9a, 0x25264890, 0x47c49bd2, 0xb25b8935, 0x92266d29, 0x26f48949, 0x1f1, 0x1214d500, 0x90b4a4b7, 0xd2252648, 0x7c49b, 0x94430000, 0xb8a525c0, 0x4890adc2, 0x9bd22526, 0xc0007c4, 0x9476e151, 0x42c9131e, 0x48949922, 0x1f126f, 0xdb893540, 0x263d2931, 0xf4894992, 0x1f126, 0x2510c000, 0xe324b718, 0x92263d28, 0x26f48949, 0x560001f1, 0x7cdc9091, 0x7c49bd2, 0x0, 0x0, 0xa2424954, 0x897549f3, 0x3e24ddb, 0x0, 0x9156000, 0xd5aa4f89, 0xa44a, 0x0, 0x95400000, 0xe93e2424, 0x6ad09af5, 0x5225])
def cacheRows_256_leaf_14 (j : Nat) : Nat := unpackF packedNum_69 138 (Nat.sub j 224)
set_option maxRecDepth 10000 in
def packedNum_70 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x48909354, 0xefb366af, 0xb5684d7a, 0x2912, 0x42455800, 0x934a4be2, 0x2912, 0x0, 0x26500000, 0x97c48481, 0xc9120694, 0xa44a4, 0x0, 0xbe2424d5, 0x9019f3e4, 0xa4c91206, 0xa44, 0x90135400, 0x66d29af8, 0x24481922, 0x291293, 0x910c0000, 0x2a94a7c4, 0x2266cd03, 0x93244819, 0x50002912, 0xaf890925, 0x92266d29, 0x148949, 0x0, 0x24249940, 0xda5364be, 0x1293244c, 0x29, 0x52650000, 0x497c4848, 0x4c912169, 0xa44a, 0x50000000, 0x4c02424d, 0x5f05814a, 0x4a4c9121, 0xa4, 0x89053540, 0x263d28ef, 0x32448592, 0x29129, 0x24994000, 0x5263be24, 0x93244c7a, 0x2912, 0x54000000, 0xa5249093, 0x78efafdf, 0x1293244c, 0x29, 0x21824d50, 0x471925f1, 0x4c9131e9, 0xa44a, 0x9265000, 0x5292f89, 0xa4c97d83, 0xa44, 0x99400000, 0x623e2424, 0x25f44a52, 0x291293])
def cacheRows_256_leaf_15 (j : Nat) : Nat := unpackF packedNum_70 138 (Nat.sub j 240)
set_option maxRecDepth 10000 in
def packedNum_71 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x78909354, 0x510f497c, 0x9325f44a, 0x2912, 0x42455800, 0x3749f1b2, 0x293e, 0x0, 0x25500000, 0x27c74909, 0x1b3624ed, 0x149f, 0x0, 0x1a2424d5, 0xe923549f, 0x8d9b1274, 0xa4f, 0x90925500, 0x90527c80, 0x49f1b364, 0x1, 0x4d500000, 0x49f1f242, 0x4810093f, 0xa4f8d9b2, 0x60000000, 0x4f890915, 0xa4fb2e5a, 0x0, 0x0, 0x240c9140, 0x5120e93e, 0xa4fb2e, 0x0, 0x22450000, 0xe3c749f1, 0x93ecb944, 0x2, 0x14000000, 0xed27c249, 0xb2e52576, 0xa4f, 0x0, 0x89092550, 0x4aedda4f, 0x149f65ca, 0x0, 0x24558000, 0xf49f2724, 0x293e4, 0x0, 0x55000000, 0x7cac9092, 0x74e255d2, 0x149f2, 0x0, 0x62424d50, 0x924d49f2, 0x3a712ad5, 0xa4f9, 0x9255000, 0x9527cc89, 0x9f274e49, 0x14, 0xd5000000, 0x9f312424, 0xc9909634, 0x4f93a724, 0xa])
def cacheRows_256_leaf_16 (j : Nat) : Nat := unpackF packedNum_71 138 (Nat.sub j 256)
def cacheRows_256_leaf_17 (j : Nat) : Nat := unpackF 0xa4fa2d28af8909156 138 (Nat.sub j 272)
def cacheRows_256_node_0 (j : Nat) : Nat := Bool.rec (cacheRows_256_leaf_1 j) (cacheRows_256_leaf_0 j) (Nat.blt j 16)
def cacheRows_256_node_1 (j : Nat) : Nat := Bool.rec (cacheRows_256_leaf_3 j) (cacheRows_256_leaf_2 j) (Nat.blt j 48)
def cacheRows_256_node_2 (j : Nat) : Nat := Bool.rec (cacheRows_256_node_1 j) (cacheRows_256_node_0 j) (Nat.blt j 32)
def cacheRows_256_node_3 (j : Nat) : Nat := Bool.rec (cacheRows_256_leaf_5 j) (cacheRows_256_leaf_4 j) (Nat.blt j 80)
def cacheRows_256_node_4 (j : Nat) : Nat := Bool.rec (cacheRows_256_leaf_8 j) (cacheRows_256_leaf_7 j) (Nat.blt j 128)
def cacheRows_256_node_5 (j : Nat) : Nat := Bool.rec (cacheRows_256_node_4 j) (cacheRows_256_leaf_6 j) (Nat.blt j 112)
def cacheRows_256_node_6 (j : Nat) : Nat := Bool.rec (cacheRows_256_node_5 j) (cacheRows_256_node_3 j) (Nat.blt j 96)
def cacheRows_256_node_7 (j : Nat) : Nat := Bool.rec (cacheRows_256_node_6 j) (cacheRows_256_node_2 j) (Nat.blt j 64)
def cacheRows_256_node_8 (j : Nat) : Nat := Bool.rec (cacheRows_256_leaf_10 j) (cacheRows_256_leaf_9 j) (Nat.blt j 160)
def cacheRows_256_node_9 (j : Nat) : Nat := Bool.rec (cacheRows_256_leaf_12 j) (cacheRows_256_leaf_11 j) (Nat.blt j 192)
def cacheRows_256_node_10 (j : Nat) : Nat := Bool.rec (cacheRows_256_node_9 j) (cacheRows_256_node_8 j) (Nat.blt j 176)
def cacheRows_256_node_11 (j : Nat) : Nat := Bool.rec (cacheRows_256_leaf_14 j) (cacheRows_256_leaf_13 j) (Nat.blt j 224)
def cacheRows_256_node_12 (j : Nat) : Nat := Bool.rec (cacheRows_256_leaf_17 j) (cacheRows_256_leaf_16 j) (Nat.blt j 272)
def cacheRows_256_node_13 (j : Nat) : Nat := Bool.rec (cacheRows_256_node_12 j) (cacheRows_256_leaf_15 j) (Nat.blt j 256)
def cacheRows_256_node_14 (j : Nat) : Nat := Bool.rec (cacheRows_256_node_13 j) (cacheRows_256_node_11 j) (Nat.blt j 240)
def cacheRows_256_node_15 (j : Nat) : Nat := Bool.rec (cacheRows_256_node_14 j) (cacheRows_256_node_10 j) (Nat.blt j 208)
def cacheRows_256_node_16 (j : Nat) : Nat := Bool.rec (cacheRows_256_node_15 j) (cacheRows_256_node_7 j) (Nat.blt j 144)
def cacheRows_256 (j : Nat) : Nat := forceW j (fun q => cacheRows_256_node_16 q)
def cacheWord_256 (code j : Nat) : Nat := cacheDict_256 (unpackF code 7 j)
def cacheState_256 (j : Nat) : Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  forceW (cacheRows_256 j) (fun row =>
    forceW (Nat.land row 15) (fun fuel =>
      forceW (Nat.land (Nat.shiftRight row 4) 15) (fun nw =>
        forceW (Nat.land (Nat.shiftRight row 8) 15) (fun nh =>
          forceW (Nat.shiftRight row 12) (fun code =>
            forceCacheWords ((List.range nw).map (cacheWord_256 code)) (fun ws =>
              forceCacheHistory ((List.range nh).map (fun h =>
                (cacheWord_256 code (nw + 3*h), cacheWord_256 code (nw + 3*h+1), cacheWord_256 code (nw + 3*h+2))))
                (fun hist => some (fuel, ws, hist))))))))
set_option maxHeartbeats 0 in
theorem cacheEqBlock_256_0 : treeBlockF 0 16 (fun j => decide (cacheState_256 j = (dagTraceF m_256 s_256 7 f_256) j)) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cacheEqBlock_256_1 : treeBlockF 16 32 (fun j => decide (cacheState_256 j = (dagTraceF m_256 s_256 7 f_256) j)) = true := by decide +kernel
theorem cacheEqJoin_256_1 : ∀ k, 0 ≤ k → k < 32 → (fun j => decide (cacheState_256 j = (dagTraceF m_256 s_256 7 f_256) j)) k = true := block_join (fun _ h1 h2 => treeBlockF_at cacheEqBlock_256_0 h1 h2) (fun _ h1 h2 => treeBlockF_at cacheEqBlock_256_1 h1 h2)
set_option maxHeartbeats 0 in
theorem cacheEqBlock_256_2 : treeBlockF 32 48 (fun j => decide (cacheState_256 j = (dagTraceF m_256 s_256 7 f_256) j)) = true := by decide +kernel
theorem cacheEqJoin_256_2 : ∀ k, 0 ≤ k → k < 48 → (fun j => decide (cacheState_256 j = (dagTraceF m_256 s_256 7 f_256) j)) k = true := block_join cacheEqJoin_256_1 (fun _ h1 h2 => treeBlockF_at cacheEqBlock_256_2 h1 h2)
set_option maxHeartbeats 0 in
theorem cacheEqBlock_256_3 : treeBlockF 48 64 (fun j => decide (cacheState_256 j = (dagTraceF m_256 s_256 7 f_256) j)) = true := by decide +kernel
theorem cacheEqJoin_256_3 : ∀ k, 0 ≤ k → k < 64 → (fun j => decide (cacheState_256 j = (dagTraceF m_256 s_256 7 f_256) j)) k = true := block_join cacheEqJoin_256_2 (fun _ h1 h2 => treeBlockF_at cacheEqBlock_256_3 h1 h2)
set_option maxHeartbeats 0 in
theorem cacheEqBlock_256_4 : treeBlockF 64 80 (fun j => decide (cacheState_256 j = (dagTraceF m_256 s_256 7 f_256) j)) = true := by decide +kernel
theorem cacheEqJoin_256_4 : ∀ k, 0 ≤ k → k < 80 → (fun j => decide (cacheState_256 j = (dagTraceF m_256 s_256 7 f_256) j)) k = true := block_join cacheEqJoin_256_3 (fun _ h1 h2 => treeBlockF_at cacheEqBlock_256_4 h1 h2)
set_option maxHeartbeats 0 in
theorem cacheEqBlock_256_5 : treeBlockF 80 96 (fun j => decide (cacheState_256 j = (dagTraceF m_256 s_256 7 f_256) j)) = true := by decide +kernel
theorem cacheEqJoin_256_5 : ∀ k, 0 ≤ k → k < 96 → (fun j => decide (cacheState_256 j = (dagTraceF m_256 s_256 7 f_256) j)) k = true := block_join cacheEqJoin_256_4 (fun _ h1 h2 => treeBlockF_at cacheEqBlock_256_5 h1 h2)
set_option maxHeartbeats 0 in
theorem cacheEqBlock_256_6 : treeBlockF 96 112 (fun j => decide (cacheState_256 j = (dagTraceF m_256 s_256 7 f_256) j)) = true := by decide +kernel
theorem cacheEqJoin_256_6 : ∀ k, 0 ≤ k → k < 112 → (fun j => decide (cacheState_256 j = (dagTraceF m_256 s_256 7 f_256) j)) k = true := block_join cacheEqJoin_256_5 (fun _ h1 h2 => treeBlockF_at cacheEqBlock_256_6 h1 h2)
set_option maxHeartbeats 0 in
theorem cacheEqBlock_256_7 : treeBlockF 112 128 (fun j => decide (cacheState_256 j = (dagTraceF m_256 s_256 7 f_256) j)) = true := by decide +kernel
theorem cacheEqJoin_256_7 : ∀ k, 0 ≤ k → k < 128 → (fun j => decide (cacheState_256 j = (dagTraceF m_256 s_256 7 f_256) j)) k = true := block_join cacheEqJoin_256_6 (fun _ h1 h2 => treeBlockF_at cacheEqBlock_256_7 h1 h2)
set_option maxHeartbeats 0 in
theorem cacheEqBlock_256_8 : treeBlockF 128 144 (fun j => decide (cacheState_256 j = (dagTraceF m_256 s_256 7 f_256) j)) = true := by decide +kernel
theorem cacheEqJoin_256_8 : ∀ k, 0 ≤ k → k < 144 → (fun j => decide (cacheState_256 j = (dagTraceF m_256 s_256 7 f_256) j)) k = true := block_join cacheEqJoin_256_7 (fun _ h1 h2 => treeBlockF_at cacheEqBlock_256_8 h1 h2)
set_option maxHeartbeats 0 in
theorem cacheEqBlock_256_9 : treeBlockF 144 160 (fun j => decide (cacheState_256 j = (dagTraceF m_256 s_256 7 f_256) j)) = true := by decide +kernel
theorem cacheEqJoin_256_9 : ∀ k, 0 ≤ k → k < 160 → (fun j => decide (cacheState_256 j = (dagTraceF m_256 s_256 7 f_256) j)) k = true := block_join cacheEqJoin_256_8 (fun _ h1 h2 => treeBlockF_at cacheEqBlock_256_9 h1 h2)
set_option maxHeartbeats 0 in
theorem cacheEqBlock_256_10 : treeBlockF 160 176 (fun j => decide (cacheState_256 j = (dagTraceF m_256 s_256 7 f_256) j)) = true := by decide +kernel
theorem cacheEqJoin_256_10 : ∀ k, 0 ≤ k → k < 176 → (fun j => decide (cacheState_256 j = (dagTraceF m_256 s_256 7 f_256) j)) k = true := block_join cacheEqJoin_256_9 (fun _ h1 h2 => treeBlockF_at cacheEqBlock_256_10 h1 h2)
set_option maxHeartbeats 0 in
theorem cacheEqBlock_256_11 : treeBlockF 176 192 (fun j => decide (cacheState_256 j = (dagTraceF m_256 s_256 7 f_256) j)) = true := by decide +kernel
theorem cacheEqJoin_256_11 : ∀ k, 0 ≤ k → k < 192 → (fun j => decide (cacheState_256 j = (dagTraceF m_256 s_256 7 f_256) j)) k = true := block_join cacheEqJoin_256_10 (fun _ h1 h2 => treeBlockF_at cacheEqBlock_256_11 h1 h2)
set_option maxHeartbeats 0 in
theorem cacheEqBlock_256_12 : treeBlockF 192 208 (fun j => decide (cacheState_256 j = (dagTraceF m_256 s_256 7 f_256) j)) = true := by decide +kernel
theorem cacheEqJoin_256_12 : ∀ k, 0 ≤ k → k < 208 → (fun j => decide (cacheState_256 j = (dagTraceF m_256 s_256 7 f_256) j)) k = true := block_join cacheEqJoin_256_11 (fun _ h1 h2 => treeBlockF_at cacheEqBlock_256_12 h1 h2)
set_option maxHeartbeats 0 in
theorem cacheEqBlock_256_13 : treeBlockF 208 224 (fun j => decide (cacheState_256 j = (dagTraceF m_256 s_256 7 f_256) j)) = true := by decide +kernel
theorem cacheEqJoin_256_13 : ∀ k, 0 ≤ k → k < 224 → (fun j => decide (cacheState_256 j = (dagTraceF m_256 s_256 7 f_256) j)) k = true := block_join cacheEqJoin_256_12 (fun _ h1 h2 => treeBlockF_at cacheEqBlock_256_13 h1 h2)
set_option maxHeartbeats 0 in
theorem cacheEqBlock_256_14 : treeBlockF 224 240 (fun j => decide (cacheState_256 j = (dagTraceF m_256 s_256 7 f_256) j)) = true := by decide +kernel
theorem cacheEqJoin_256_14 : ∀ k, 0 ≤ k → k < 240 → (fun j => decide (cacheState_256 j = (dagTraceF m_256 s_256 7 f_256) j)) k = true := block_join cacheEqJoin_256_13 (fun _ h1 h2 => treeBlockF_at cacheEqBlock_256_14 h1 h2)
set_option maxHeartbeats 0 in
theorem cacheEqBlock_256_15 : treeBlockF 240 256 (fun j => decide (cacheState_256 j = (dagTraceF m_256 s_256 7 f_256) j)) = true := by decide +kernel
theorem cacheEqJoin_256_15 : ∀ k, 0 ≤ k → k < 256 → (fun j => decide (cacheState_256 j = (dagTraceF m_256 s_256 7 f_256) j)) k = true := block_join cacheEqJoin_256_14 (fun _ h1 h2 => treeBlockF_at cacheEqBlock_256_15 h1 h2)
set_option maxHeartbeats 0 in
theorem cacheEqBlock_256_16 : treeBlockF 256 272 (fun j => decide (cacheState_256 j = (dagTraceF m_256 s_256 7 f_256) j)) = true := by decide +kernel
theorem cacheEqJoin_256_16 : ∀ k, 0 ≤ k → k < 272 → (fun j => decide (cacheState_256 j = (dagTraceF m_256 s_256 7 f_256) j)) k = true := block_join cacheEqJoin_256_15 (fun _ h1 h2 => treeBlockF_at cacheEqBlock_256_16 h1 h2)
set_option maxHeartbeats 0 in
theorem cacheEqBlock_256_17 : treeBlockF 272 273 (fun j => decide (cacheState_256 j = (dagTraceF m_256 s_256 7 f_256) j)) = true := by decide +kernel
theorem cacheEqJoin_256_17 : ∀ k, 0 ≤ k → k < 273 → (fun j => decide (cacheState_256 j = (dagTraceF m_256 s_256 7 f_256) j)) k = true := block_join cacheEqJoin_256_16 (fun _ h1 h2 => treeBlockF_at cacheEqBlock_256_17 h1 h2)
theorem cacheState_eq_256 (j : Nat) (hj : j < 273) : cacheState_256 j = (dagTraceF m_256 s_256 7 f_256) j := by
  exact of_decide_eq_true (cacheEqJoin_256_17 j (Nat.zero_le j) hj)
def cachedTrace_256 (j : Nat) : Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  forceW j (fun q => if q < 273 then cacheState_256 q else (dagTraceF m_256 s_256 7 f_256) q)
theorem cachedTrace_eq_256 : cachedTrace_256 = (dagTraceF m_256 s_256 7 f_256) := by
  funext j
  unfold cachedTrace_256
  rw [forceW_eq]
  split
  · exact cacheState_eq_256 j (by assumption)
  · rfl
set_option maxHeartbeats 0 in
theorem rc_256 : dagCheckRootsF m_256 g_256 bds_256 (dagRefF 273 cachedTrace_256 l_256 0) s_256 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_0 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_1 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_2 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_3 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_4 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_5 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_6 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_7 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_8 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_9 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_10 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_11 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_12 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 12 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_13 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 13 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_14 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 14 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_15 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 15 = true := by decide +kernel
theorem nb_256_0 : ∀ k, 0 ≤ k → k < 16 → (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_256_0
  · exact nd_256_1
  · exact nd_256_2
  · exact nd_256_3
  · exact nd_256_4
  · exact nd_256_5
  · exact nd_256_6
  · exact nd_256_7
  · exact nd_256_8
  · exact nd_256_9
  · exact nd_256_10
  · exact nd_256_11
  · exact nd_256_12
  · exact nd_256_13
  · exact nd_256_14
  · exact nd_256_15

set_option maxHeartbeats 0 in
theorem nd_256_16 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 16 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_17 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 17 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_18 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 18 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_19 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 19 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_20 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 20 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_21 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 21 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_22 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_23 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 23 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_24 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 24 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_25 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 25 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_26 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 26 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_27 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 27 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_28 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 28 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_29 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 29 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_30 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 30 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_31 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 31 = true := by decide +kernel
theorem nb_256_1 : ∀ k, 16 ≤ k → k < 32 → (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_256_16
  · exact nd_256_17
  · exact nd_256_18
  · exact nd_256_19
  · exact nd_256_20
  · exact nd_256_21
  · exact nd_256_22
  · exact nd_256_23
  · exact nd_256_24
  · exact nd_256_25
  · exact nd_256_26
  · exact nd_256_27
  · exact nd_256_28
  · exact nd_256_29
  · exact nd_256_30
  · exact nd_256_31

theorem nj_256_1 : ∀ k, 0 ≤ k → k < 32 → (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) k = true := block_join nb_256_0 nb_256_1
set_option maxHeartbeats 0 in
theorem nd_256_32 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_33 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 33 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_34 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 34 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_35 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 35 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_36 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 36 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_37 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 37 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_38 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 38 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_39 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 39 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_40 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 40 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_41 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 41 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_42 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 42 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_43 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 43 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_44 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 44 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_45 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 45 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_46 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 46 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_47 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 47 = true := by decide +kernel
theorem nb_256_2 : ∀ k, 32 ≤ k → k < 48 → (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_256_32
  · exact nd_256_33
  · exact nd_256_34
  · exact nd_256_35
  · exact nd_256_36
  · exact nd_256_37
  · exact nd_256_38
  · exact nd_256_39
  · exact nd_256_40
  · exact nd_256_41
  · exact nd_256_42
  · exact nd_256_43
  · exact nd_256_44
  · exact nd_256_45
  · exact nd_256_46
  · exact nd_256_47

theorem nj_256_2 : ∀ k, 0 ≤ k → k < 48 → (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) k = true := block_join nj_256_1 nb_256_2
set_option maxHeartbeats 0 in
theorem nd_256_48 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 48 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_49 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 49 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_50 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 50 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_51 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 51 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_52 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 52 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_53 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 53 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_54 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 54 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_55 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 55 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_56 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 56 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_57 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 57 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_58 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 58 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_59 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 59 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_60 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 60 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_61 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 61 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_62 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 62 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_63 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 63 = true := by decide +kernel
theorem nb_256_3 : ∀ k, 48 ≤ k → k < 64 → (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_256_48
  · exact nd_256_49
  · exact nd_256_50
  · exact nd_256_51
  · exact nd_256_52
  · exact nd_256_53
  · exact nd_256_54
  · exact nd_256_55
  · exact nd_256_56
  · exact nd_256_57
  · exact nd_256_58
  · exact nd_256_59
  · exact nd_256_60
  · exact nd_256_61
  · exact nd_256_62
  · exact nd_256_63

theorem nj_256_3 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) k = true := block_join nj_256_2 nb_256_3
set_option maxHeartbeats 0 in
theorem nd_256_64 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_65 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 65 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_66 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 66 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_67 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 67 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_68 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 68 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_69 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 69 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_70 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 70 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_71 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 71 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_72 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 72 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_73 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 73 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_74 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 74 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_75 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 75 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_76 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 76 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_77 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 77 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_78 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 78 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_79 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 79 = true := by decide +kernel
theorem nb_256_4 : ∀ k, 64 ≤ k → k < 80 → (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_256_64
  · exact nd_256_65
  · exact nd_256_66
  · exact nd_256_67
  · exact nd_256_68
  · exact nd_256_69
  · exact nd_256_70
  · exact nd_256_71
  · exact nd_256_72
  · exact nd_256_73
  · exact nd_256_74
  · exact nd_256_75
  · exact nd_256_76
  · exact nd_256_77
  · exact nd_256_78
  · exact nd_256_79

theorem nj_256_4 : ∀ k, 0 ≤ k → k < 80 → (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) k = true := block_join nj_256_3 nb_256_4
set_option maxHeartbeats 0 in
theorem nd_256_80 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 80 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_81 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 81 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_82 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 82 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_83 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 83 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_84 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 84 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_85 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 85 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_86 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 86 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_87 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 87 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_88 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 88 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_89 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 89 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_90 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 90 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_91 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 91 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_92 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 92 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_93 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 93 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_94 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 94 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_95 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 95 = true := by decide +kernel
theorem nb_256_5 : ∀ k, 80 ≤ k → k < 96 → (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_256_80
  · exact nd_256_81
  · exact nd_256_82
  · exact nd_256_83
  · exact nd_256_84
  · exact nd_256_85
  · exact nd_256_86
  · exact nd_256_87
  · exact nd_256_88
  · exact nd_256_89
  · exact nd_256_90
  · exact nd_256_91
  · exact nd_256_92
  · exact nd_256_93
  · exact nd_256_94
  · exact nd_256_95

theorem nj_256_5 : ∀ k, 0 ≤ k → k < 96 → (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) k = true := block_join nj_256_4 nb_256_5
set_option maxHeartbeats 0 in
theorem nd_256_96 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 96 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_97 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 97 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_98 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 98 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_99 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 99 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_100 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 100 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_101 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 101 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_102 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 102 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_103 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 103 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_104 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 104 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_105 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 105 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_106 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 106 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_107 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 107 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_108 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 108 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_109 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 109 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_110 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 110 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_111 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 111 = true := by decide +kernel
theorem nb_256_6 : ∀ k, 96 ≤ k → k < 112 → (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_256_96
  · exact nd_256_97
  · exact nd_256_98
  · exact nd_256_99
  · exact nd_256_100
  · exact nd_256_101
  · exact nd_256_102
  · exact nd_256_103
  · exact nd_256_104
  · exact nd_256_105
  · exact nd_256_106
  · exact nd_256_107
  · exact nd_256_108
  · exact nd_256_109
  · exact nd_256_110
  · exact nd_256_111

theorem nj_256_6 : ∀ k, 0 ≤ k → k < 112 → (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) k = true := block_join nj_256_5 nb_256_6
set_option maxHeartbeats 0 in
theorem nd_256_112 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 112 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_113 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 113 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_114 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 114 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_115 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 115 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_116 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 116 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_117 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 117 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_118 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 118 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_119 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 119 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_120 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 120 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_121 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 121 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_122 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 122 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_123 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 123 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_124 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 124 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_125 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 125 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_126 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 126 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_127 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 127 = true := by decide +kernel
theorem nb_256_7 : ∀ k, 112 ≤ k → k < 128 → (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_256_112
  · exact nd_256_113
  · exact nd_256_114
  · exact nd_256_115
  · exact nd_256_116
  · exact nd_256_117
  · exact nd_256_118
  · exact nd_256_119
  · exact nd_256_120
  · exact nd_256_121
  · exact nd_256_122
  · exact nd_256_123
  · exact nd_256_124
  · exact nd_256_125
  · exact nd_256_126
  · exact nd_256_127

theorem nj_256_7 : ∀ k, 0 ≤ k → k < 128 → (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) k = true := block_join nj_256_6 nb_256_7
set_option maxHeartbeats 0 in
theorem nd_256_128 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 128 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_129 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 129 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_130 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 130 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_131 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 131 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_132 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 132 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_133 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 133 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_134 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 134 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_135 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 135 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_136 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 136 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_137 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 137 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_138 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 138 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_139 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 139 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_140 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 140 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_141 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 141 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_142 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 142 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_143 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 143 = true := by decide +kernel
theorem nb_256_8 : ∀ k, 128 ≤ k → k < 144 → (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_256_128
  · exact nd_256_129
  · exact nd_256_130
  · exact nd_256_131
  · exact nd_256_132
  · exact nd_256_133
  · exact nd_256_134
  · exact nd_256_135
  · exact nd_256_136
  · exact nd_256_137
  · exact nd_256_138
  · exact nd_256_139
  · exact nd_256_140
  · exact nd_256_141
  · exact nd_256_142
  · exact nd_256_143

theorem nj_256_8 : ∀ k, 0 ≤ k → k < 144 → (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) k = true := block_join nj_256_7 nb_256_8
set_option maxHeartbeats 0 in
theorem nd_256_144 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 144 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_145 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 145 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_146 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 146 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_147 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 147 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_148 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 148 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_149 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 149 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_150 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 150 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_151 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 151 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_152 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 152 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_153 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 153 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_154 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 154 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_155 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 155 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_156 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 156 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_157 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 157 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_158 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 158 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_159 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 159 = true := by decide +kernel
theorem nb_256_9 : ∀ k, 144 ≤ k → k < 160 → (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_256_144
  · exact nd_256_145
  · exact nd_256_146
  · exact nd_256_147
  · exact nd_256_148
  · exact nd_256_149
  · exact nd_256_150
  · exact nd_256_151
  · exact nd_256_152
  · exact nd_256_153
  · exact nd_256_154
  · exact nd_256_155
  · exact nd_256_156
  · exact nd_256_157
  · exact nd_256_158
  · exact nd_256_159

theorem nj_256_9 : ∀ k, 0 ≤ k → k < 160 → (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) k = true := block_join nj_256_8 nb_256_9
set_option maxHeartbeats 0 in
theorem nd_256_160 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 160 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_161 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 161 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_162 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 162 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_163 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 163 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_164 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 164 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_165 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 165 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_166 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 166 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_167 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 167 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_168 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 168 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_169 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 169 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_170 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 170 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_171 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 171 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_172 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 172 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_173 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 173 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_174 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 174 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_175 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 175 = true := by decide +kernel
theorem nb_256_10 : ∀ k, 160 ≤ k → k < 176 → (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_256_160
  · exact nd_256_161
  · exact nd_256_162
  · exact nd_256_163
  · exact nd_256_164
  · exact nd_256_165
  · exact nd_256_166
  · exact nd_256_167
  · exact nd_256_168
  · exact nd_256_169
  · exact nd_256_170
  · exact nd_256_171
  · exact nd_256_172
  · exact nd_256_173
  · exact nd_256_174
  · exact nd_256_175

theorem nj_256_10 : ∀ k, 0 ≤ k → k < 176 → (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) k = true := block_join nj_256_9 nb_256_10
set_option maxHeartbeats 0 in
theorem nd_256_176 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 176 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_177 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 177 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_178 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 178 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_179 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 179 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_180 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 180 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_181 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 181 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_182 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 182 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_183 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 183 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_184 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 184 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_185 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 185 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_186 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 186 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_187 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 187 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_188 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 188 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_189 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 189 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_190 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 190 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_191 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 191 = true := by decide +kernel
theorem nb_256_11 : ∀ k, 176 ≤ k → k < 192 → (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_256_176
  · exact nd_256_177
  · exact nd_256_178
  · exact nd_256_179
  · exact nd_256_180
  · exact nd_256_181
  · exact nd_256_182
  · exact nd_256_183
  · exact nd_256_184
  · exact nd_256_185
  · exact nd_256_186
  · exact nd_256_187
  · exact nd_256_188
  · exact nd_256_189
  · exact nd_256_190
  · exact nd_256_191

theorem nj_256_11 : ∀ k, 0 ≤ k → k < 192 → (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) k = true := block_join nj_256_10 nb_256_11
set_option maxHeartbeats 0 in
theorem nd_256_192 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 192 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_193 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 193 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_194 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 194 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_195 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 195 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_196 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 196 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_197 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 197 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_198 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 198 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_199 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 199 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_200 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 200 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_201 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 201 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_202 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 202 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_203 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 203 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_204 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 204 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_205 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 205 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_206 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 206 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_207 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 207 = true := by decide +kernel
theorem nb_256_12 : ∀ k, 192 ≤ k → k < 208 → (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_256_192
  · exact nd_256_193
  · exact nd_256_194
  · exact nd_256_195
  · exact nd_256_196
  · exact nd_256_197
  · exact nd_256_198
  · exact nd_256_199
  · exact nd_256_200
  · exact nd_256_201
  · exact nd_256_202
  · exact nd_256_203
  · exact nd_256_204
  · exact nd_256_205
  · exact nd_256_206
  · exact nd_256_207

theorem nj_256_12 : ∀ k, 0 ≤ k → k < 208 → (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) k = true := block_join nj_256_11 nb_256_12
set_option maxHeartbeats 0 in
theorem nd_256_208 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 208 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_209 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 209 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_210 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 210 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_211 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 211 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_212 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 212 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_213 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 213 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_214 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 214 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_215 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 215 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_216 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 216 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_217 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 217 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_218 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 218 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_219 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 219 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_220 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 220 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_221 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 221 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_222 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 222 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_223 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 223 = true := by decide +kernel
theorem nb_256_13 : ∀ k, 208 ≤ k → k < 224 → (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_256_208
  · exact nd_256_209
  · exact nd_256_210
  · exact nd_256_211
  · exact nd_256_212
  · exact nd_256_213
  · exact nd_256_214
  · exact nd_256_215
  · exact nd_256_216
  · exact nd_256_217
  · exact nd_256_218
  · exact nd_256_219
  · exact nd_256_220
  · exact nd_256_221
  · exact nd_256_222
  · exact nd_256_223

theorem nj_256_13 : ∀ k, 0 ≤ k → k < 224 → (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) k = true := block_join nj_256_12 nb_256_13
set_option maxHeartbeats 0 in
theorem nd_256_224 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 224 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_225 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 225 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_226 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 226 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_227 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 227 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_228 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 228 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_229 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 229 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_230 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 230 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_231 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 231 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_232 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 232 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_233 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 233 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_234 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 234 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_235 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 235 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_236 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 236 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_237 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 237 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_238 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 238 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_239 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 239 = true := by decide +kernel
theorem nb_256_14 : ∀ k, 224 ≤ k → k < 240 → (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_256_224
  · exact nd_256_225
  · exact nd_256_226
  · exact nd_256_227
  · exact nd_256_228
  · exact nd_256_229
  · exact nd_256_230
  · exact nd_256_231
  · exact nd_256_232
  · exact nd_256_233
  · exact nd_256_234
  · exact nd_256_235
  · exact nd_256_236
  · exact nd_256_237
  · exact nd_256_238
  · exact nd_256_239

theorem nj_256_14 : ∀ k, 0 ≤ k → k < 240 → (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) k = true := block_join nj_256_13 nb_256_14
set_option maxHeartbeats 0 in
theorem nd_256_240 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 240 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_241 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 241 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_242 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 242 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_243 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 243 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_244 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 244 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_245 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 245 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_246 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 246 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_247 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 247 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_248 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 248 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_249 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 249 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_250 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 250 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_251 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 251 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_252 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 252 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_253 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 253 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_254 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 254 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_255 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 255 = true := by decide +kernel
theorem nb_256_15 : ∀ k, 240 ≤ k → k < 256 → (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_256_240
  · exact nd_256_241
  · exact nd_256_242
  · exact nd_256_243
  · exact nd_256_244
  · exact nd_256_245
  · exact nd_256_246
  · exact nd_256_247
  · exact nd_256_248
  · exact nd_256_249
  · exact nd_256_250
  · exact nd_256_251
  · exact nd_256_252
  · exact nd_256_253
  · exact nd_256_254
  · exact nd_256_255

theorem nj_256_15 : ∀ k, 0 ≤ k → k < 256 → (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) k = true := block_join nj_256_14 nb_256_15
set_option maxHeartbeats 0 in
theorem nd_256_256 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_257 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 257 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_258 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 258 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_259 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 259 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_260 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 260 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_261 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 261 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_262 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 262 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_263 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 263 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_264 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 264 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_265 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 265 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_266 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 266 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_267 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 267 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_268 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 268 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_269 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 269 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_270 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 270 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_256_271 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 271 = true := by decide +kernel
theorem nb_256_16 : ∀ k, 256 ≤ k → k < 272 → (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_256_256
  · exact nd_256_257
  · exact nd_256_258
  · exact nd_256_259
  · exact nd_256_260
  · exact nd_256_261
  · exact nd_256_262
  · exact nd_256_263
  · exact nd_256_264
  · exact nd_256_265
  · exact nd_256_266
  · exact nd_256_267
  · exact nd_256_268
  · exact nd_256_269
  · exact nd_256_270
  · exact nd_256_271

theorem nj_256_16 : ∀ k, 0 ≤ k → k < 272 → (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) k = true := block_join nj_256_15 nb_256_16
set_option maxHeartbeats 0 in
theorem nd_256_272 : (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) 272 = true := by decide +kernel
theorem nb_256_17 : ∀ k, 272 ≤ k → k < 273 → (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_256_272

theorem nj_256_17 : ∀ k, 0 ≤ k → k < 273 → (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) k = true := block_join nj_256_16 nb_256_17
theorem nc_256 : ∀ k, 0 ≤ k → k < 273 → (dagCheckNodeF m_256 g_256 bds_256 273 cachedTrace_256 l_256) k = true := nj_256_17
theorem lb_256 : LowerBin m_256 s_256 g_256 8 :=
  lowerDagF (forest := f_256) (links := l_256) (count := 273) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_256 sub_256 gl_256
    (by simpa only [cachedTrace_eq_256] using rc_256)
    (by simpa only [cachedTrace_eq_256] using nc_256)

def m_257 : Nat := 0x5500550055005500
def s_257 : List Nat := [0x1100110011001100, 0x500050005000500, 0x550000005500, 0x55005500]
def g_257 : Nat := 0x400150014000400
def bds_257 : List (Nat × List Nat × Nat × Nat) := [(m_108, s_108, 4, g_108), (m_179, s_179, 4, g_179), (m_194, s_194, 4, g_194), (m_197, s_197, 4, g_197), (m_131, s_131, 3, g_131), (m_198, s_198, 3, g_198), (m_20, s_20, 3, g_20), (m_68, s_68, 3, g_68)]
theorem kn_257 : KnownBin bds_257 := by
  intro b hb; simp only [bds_257, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_108
  · exact lb_179
  · exact lb_194
  · exact lb_197
  · exact lb_131
  · exact lb_198
  · exact lb_20
  · exact lb_68

theorem sub_257 : ∀ b ∈ bds_257, m_257 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_257, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_257 : ∀ b ∈ bds_257, canon b.1 g_257 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_257, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def forestCodes_257_leaf_0 (j : Nat) : Nat := unpackF 0xcfe45633e1990c9c47c23330b88c845600f 13 (Nat.sub j 0)
def forestCodes_257 (j : Nat) : Nat := forceW j (fun q => forestCodes_257_leaf_0 q)
def f_257 (j : Nat) : Nat × Nat := forceW (forestCodes_257 j) (fun code => (Nat.shiftRight code 9, Nat.land code (Nat.sub (Nat.shiftLeft 1 9) 1)))
def linkIndex_257_leaf_0 (j : Nat) : Nat := unpackF 0xb0b0a1a0a0a0a0a091901801 8 (Nat.sub j 0)
def linkIndex_257 (j : Nat) : Nat := forceW j (fun q => linkIndex_257_leaf_0 q)
def linkData_257_leaf_0 (j : Nat) : Nat := unpackF 0x48acc2f53f89f3cc9a4ea3e41990c845600f 13 (Nat.sub j 0)
def linkData_257 (j : Nat) : Nat := forceW j (fun q => linkData_257_leaf_0 q)
def l_257 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_257 linkData_257 4 9 5 p t))
set_option maxHeartbeats 0 in
theorem rc_257 : dagCheckRootsF m_257 g_257 bds_257 (dagRefF 11 (dagTraceF m_257 s_257 6 f_257) l_257 0) s_257 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_257_0 : treeBlockF 0 11 (dagCheckNodeF m_257 g_257 bds_257 11 (dagTraceF m_257 s_257 6 f_257) l_257) = true := by decide +kernel
theorem nc_257 : ∀ k, 0 ≤ k → k < 11 → (dagCheckNodeF m_257 g_257 bds_257 11 (dagTraceF m_257 s_257 6 f_257) l_257) k = true := (fun _ h1 h2 => treeBlockF_at nb_257_0 h1 h2)
theorem lb_257 : LowerBin m_257 s_257 g_257 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_257 sub_257 gl_257 rc_257 nc_257

def m_258 : Nat := 0x5555000055550000
def s_258 : List Nat := [0x1111000011110000, 0x505000005050000, 0x55000000550000, 0x55550000]
def g_258 : Nat := 0x444000014000000
def bds_258 : List (Nat × List Nat × Nat × Nat) := [(m_195, s_195, 5, g_195), (m_109, s_109, 4, g_109), (m_197, s_197, 4, g_197), (m_192, s_192, 3, g_192), (m_20, s_20, 3, g_20)]
theorem kn_258 : KnownBin bds_258 := by
  intro b hb; simp only [bds_258, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl
  · exact lb_195
  · exact lb_109
  · exact lb_197
  · exact lb_192
  · exact lb_20

theorem sub_258 : ∀ b ∈ bds_258, m_258 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_258, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_258 : ∀ b ∈ bds_258, canon b.1 g_258 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_258, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def forestCodes_258_leaf_0 (j : Nat) : Nat := unpackF 0x7298e10091bb028246654a4a90943232526484a1811360a4a10ec219800f 15 (Nat.sub j 0)
def forestCodes_258_leaf_1 (j : Nat) : Nat := unpackF 0x53fb085610029bd0209a6848fe3a6123b 15 (Nat.sub j 16)
def forestCodes_258_node_0 (j : Nat) : Nat := Bool.rec (forestCodes_258_leaf_1 j) (forestCodes_258_leaf_0 j) (Nat.blt j 16)
def forestCodes_258 (j : Nat) : Nat := forceW j (fun q => forestCodes_258_node_0 q)
def f_258 (j : Nat) : Nat × Nat := forceW (forestCodes_258 j) (fun code => (Nat.shiftRight code 10, Nat.land code (Nat.sub (Nat.shiftLeft 1 10) 1)))
def linkIndex_258_leaf_0 (j : Nat) : Nat := unpackF 0x5c2a9509a48a251088441e8b835180c01a01 9 (Nat.sub j 0)
def linkIndex_258_leaf_1 (j : Nat) : Nat := unpackF 0x211017cb8dc0d96532174b8 9 (Nat.sub j 16)
def linkIndex_258_node_0 (j : Nat) : Nat := Bool.rec (linkIndex_258_leaf_1 j) (linkIndex_258_leaf_0 j) (Nat.blt j 16)
def linkIndex_258 (j : Nat) : Nat := forceW j (fun q => linkIndex_258_node_0 q)
def linkData_258_leaf_0 (j : Nat) : Nat := unpackF 0x3242a4a5290a032286128fe11db6375c6644db09fd5371a4a20ec219800f 15 (Nat.sub j 0)
def linkData_258_leaf_1 (j : Nat) : Nat := unpackF 0x2a484492e215840a041192269a474c5288f531c202544605070c0c181d29 15 (Nat.sub j 16)
def linkData_258_leaf_2 (j : Nat) : Nat := unpackF 0x2124 15 (Nat.sub j 32)
def linkData_258_node_0 (j : Nat) : Nat := Bool.rec (linkData_258_leaf_2 j) (linkData_258_leaf_1 j) (Nat.blt j 32)
def linkData_258_node_1 (j : Nat) : Nat := Bool.rec (linkData_258_node_0 j) (linkData_258_leaf_0 j) (Nat.blt j 16)
def linkData_258 (j : Nat) : Nat := forceW j (fun q => linkData_258_node_1 q)
def l_258 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_258 linkData_258 3 10 4 p t))
set_option maxHeartbeats 0 in
theorem rc_258 : dagCheckRootsF m_258 g_258 bds_258 (dagRefF 25 (dagTraceF m_258 s_258 6 f_258) l_258 0) s_258 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_258_0 : treeBlockF 0 16 (dagCheckNodeF m_258 g_258 bds_258 25 (dagTraceF m_258 s_258 6 f_258) l_258) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_258_1 : treeBlockF 16 25 (dagCheckNodeF m_258 g_258 bds_258 25 (dagTraceF m_258 s_258 6 f_258) l_258) = true := by decide +kernel
theorem nj_258_1 : ∀ k, 0 ≤ k → k < 25 → (dagCheckNodeF m_258 g_258 bds_258 25 (dagTraceF m_258 s_258 6 f_258) l_258) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_258_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_258_1 h1 h2)
theorem nc_258 : ∀ k, 0 ≤ k → k < 25 → (dagCheckNodeF m_258 g_258 bds_258 25 (dagTraceF m_258 s_258 6 f_258) l_258) k = true := nj_258_1
theorem lb_258 : LowerBin m_258 s_258 g_258 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_258 sub_258 gl_258 rc_258 nc_258

def m_259 : Nat := 0x5555555500000000
def s_259 : List Nat := [0x1111111100000000, 0x505050500000000, 0x55005500000000, 0x555500000000]
def g_259 : Nat := 0x444151100000000
def bds_259 : List (Nat × List Nat × Nat × Nat) := [(m_169, s_169, 4, g_169), (m_196, s_196, 4, g_196), (m_153, s_153, 3, g_153), (m_193, s_193, 3, g_193), (m_198, s_198, 3, g_198), (m_46, s_46, 3, g_46)]
theorem kn_259 : KnownBin bds_259 := by
  intro b hb; simp only [bds_259, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_169
  · exact lb_196
  · exact lb_153
  · exact lb_193
  · exact lb_198
  · exact lb_46

theorem sub_259 : ∀ b ∈ bds_259, m_259 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_259, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_259 : ∀ b ∈ bds_259, canon b.1 g_259 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_259, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def forestCodes_259_leaf_0 (j : Nat) : Nat := unpackF 0xcea3b8dc0f 10 (Nat.sub j 0)
def forestCodes_259 (j : Nat) : Nat := forceW j (fun q => forestCodes_259_leaf_0 q)
def f_259 (j : Nat) : Nat × Nat := forceW (forestCodes_259 j) (fun code => (Nat.shiftRight code 9, Nat.land code (Nat.sub (Nat.shiftLeft 1 9) 1)))
def linkIndex_259_leaf_0 (j : Nat) : Nat := unpackF 0x10840e1 5 (Nat.sub j 0)
def linkIndex_259 (j : Nat) : Nat := forceW j (fun q => linkIndex_259_leaf_0 q)
def linkData_259_leaf_0 (j : Nat) : Nat := unpackF 0xe750ed1b80f 11 (Nat.sub j 0)
def linkData_259 (j : Nat) : Nat := forceW j (fun q => linkData_259_leaf_0 q)
def l_259 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_259 linkData_259 2 9 3 p t))
set_option maxHeartbeats 0 in
theorem rc_259 : dagCheckRootsF m_259 g_259 bds_259 (dagRefF 4 (dagTraceF m_259 s_259 5 f_259) l_259 0) s_259 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_259_0 : treeBlockF 0 4 (dagCheckNodeF m_259 g_259 bds_259 4 (dagTraceF m_259 s_259 5 f_259) l_259) = true := by decide +kernel
theorem nc_259 : ∀ k, 0 ≤ k → k < 4 → (dagCheckNodeF m_259 g_259 bds_259 4 (dagTraceF m_259 s_259 5 f_259) l_259) k = true := (fun _ h1 h2 => treeBlockF_at nb_259_0 h1 h2)
theorem lb_259 : LowerBin m_259 s_259 g_259 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_259 sub_259 gl_259 rc_259 nc_259

def m_279 : Nat := 0x5555555555555555
def s_279 : List Nat := [0x1111111111111111, 0x505050505050505, 0x55005500550055, 0x555500005555, 0x55555555]
def g_279 : Nat := 0x444151114000400
def bds_279 : List (Nat × List Nat × Nat × Nat) := [(m_256, s_256, 8, g_256), (m_257, s_257, 7, g_257), (m_258, s_258, 7, g_258), (m_243, s_243, 6, g_243), (m_259, s_259, 6, g_259), (m_219, s_219, 5, g_219), (m_249, s_249, 5, g_249), (m_195, s_195, 5, g_195), (m_228, s_228, 4, g_228), (m_236, s_236, 4, g_236), (m_255, s_255, 4, g_255), (m_108, s_108, 4, g_108), (m_109, s_109, 4, g_109), (m_141, s_141, 4, g_141), (m_169, s_169, 4, g_169), (m_179, s_179, 4, g_179), (m_194, s_194, 4, g_194), (m_197, s_197, 4, g_197), (m_123, s_123, 3, g_123), (m_131, s_131, 3, g_131), (m_153, s_153, 3, g_153), (m_192, s_192, 3, g_192), (m_193, s_193, 3, g_193), (m_198, s_198, 3, g_198), (m_20, s_20, 3, g_20), (m_46, s_46, 3, g_46), (m_68, s_68, 3, g_68)]
theorem kn_279 : KnownBin bds_279 := by
  intro b hb; simp only [bds_279, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_256
  · exact lb_257
  · exact lb_258
  · exact lb_243
  · exact lb_259
  · exact lb_219
  · exact lb_249
  · exact lb_195
  · exact lb_228
  · exact lb_236
  · exact lb_255
  · exact lb_108
  · exact lb_109
  · exact lb_141
  · exact lb_169
  · exact lb_179
  · exact lb_194
  · exact lb_197
  · exact lb_123
  · exact lb_131
  · exact lb_153
  · exact lb_192
  · exact lb_193
  · exact lb_198
  · exact lb_20
  · exact lb_46
  · exact lb_68

theorem sub_279 : ∀ b ∈ bds_279, m_279 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_279, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_279 : ∀ b ∈ bds_279, canon b.1 g_279 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_279, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def packedNum_72 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8170001f, 0xe0105200, 0x205e0182, 0x590195e0, 0x3235031, 0xb4501a5b, 0xe0105e01, 0x11360585, 0x460115e0, 0x704a070])
def forestCodes_279_leaf_0 (j : Nat) : Nat := unpackF packedNum_72 20 (Nat.sub j 0)
set_option maxRecDepth 10000 in
def packedNum_73 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1510714a, 0xb0715907, 0x72350715, 0x500aa560, 0x72570b1, 0x2360c160, 0xa0d35201, 0xe3440123, 0x37012520, 0xfa4c0f1])
def forestCodes_279_leaf_1 (j : Nat) : Nat := unpackF packedNum_73 20 (Nat.sub j 16)
set_option maxRecDepth 10000 in
def packedNum_74 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3450fb54, 0x1113560f, 0x14591145, 0x6c0f3571, 0x1253132, 0x2561413d, 0xb0125a01, 0x61250125, 0x5e1613c1, 0x17a44012])
def forestCodes_279_leaf_2 (j : Nat) : Nat := unpackF packedNum_74 20 (Nat.sub j 32)
set_option maxRecDepth 10000 in
def packedNum_75 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xb5601345, 0x31925018, 0xa24818c5, 0x4818c5b1, 0x13571b2, 0x2601c16c, 0xb0135f1c, 0xe0360081, 0x561eb521, 0x1e05e1e0])
def forestCodes_279_leaf_3 (j : Nat) : Nat := unpackF packedNum_75 20 (Nat.sub j 48)
set_option maxRecDepth 10000 in
def packedNum_76 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x15e20244, 0x71e3451e, 0x213d0082, 0x522295e2, 0x2215722a, 0x15f24360, 0x82505a22, 0x535a2535, 0x25223522, 0x22353271])
def forestCodes_279_leaf_4 (j : Nat) : Nat := unpackF packedNum_76 20 (Nat.sub j 64)
set_option maxRecDepth 10000 in
def packedNum_77 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x85c22356, 0xa2895c28, 0xa1252235, 0x4c2235b2, 0x2235e2b2, 0x82b2c244, 0xe2d02600, 0xda522d95, 0x562db562, 0x2d05e2d0])
def forestCodes_279_leaf_5 (j : Nat) : Nat := unpackF packedNum_77 20 (Nat.sub j 80)
set_option maxRecDepth 10000 in
def packedNum_78 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xb5c30256, 0xf2d25730, 0xd3562d25, 0x26008432, 0x3395e330, 0x3633b45, 0xf3513d33, 0x62443515, 0x5e352443, 0x33156330])
def forestCodes_279_leaf_6 (j : Nat) : Nat := unpackF packedNum_78 20 (Nat.sub j 96)
set_option maxRecDepth 10000 in
def packedNum_79 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8473805c, 0x73815d38, 0x325f3325, 0x453a9543, 0x333453ab, 0x84e00847, 0xc3c94f3c, 0xc95d3dc6, 0x443ca353, 0x3ca453f2])
def forestCodes_279_leaf_7 (j : Nat) : Nat := unpackF packedNum_79 20 (Nat.sub j 112)
set_option maxRecDepth 10000 in
def packedNum_80 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa5d3ca4d, 0x40084b3c, 0x204e4182, 0x3b428374, 0x43a44428, 0x93643b44, 0x542a3642, 0x18264223, 0x454685e4, 0x4183646b])
def forestCodes_279_leaf_8 (j : Nat) : Nat := unpackF packedNum_80 20 (Nat.sub j 128)
set_option maxRecDepth 10000 in
def packedNum_81 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x95e41856, 0x44904641, 0x9a344993, 0x46492464, 0x41a5f493, 0x84f41b45, 0xe4d14500, 0xd1574d94, 0x444ea444, 0x4ec6c4eb])
def forestCodes_279_leaf_9 (j : Nat) : Nat := unpackF packedNum_81 20 (Nat.sub j 144)
set_option maxRecDepth 10000 in
def packedNum_82 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa544d15f, 0x550b5450, 0x22444d23, 0x38522545, 0x52256532, 0x3485435c, 0xe4d24452, 0x5a465584, 0x464d2455, 0x57a344d2])
def forestCodes_279_leaf_10 (j : Nat) : Nat := unpackF packedNum_82 20 (Nat.sub j 160)
set_option maxRecDepth 10000 in
def packedNum_83 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xb444d24a, 0x74d25558, 0xa16c4d25, 0x6c5ab565, 0x4d25d5a4, 0x3444d25f, 0x65d24d4d, 0x9274d34, 0x565e83d0, 0x5fa425ea])
def forestCodes_279_leaf_11 (j : Nat) : Nat := unpackF packedNum_83 20 (Nat.sub j 176)
set_option maxRecDepth 10000 in
def packedNum_84 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xb526025c, 0xc5eb565e, 0x195c6185, 0x5e5eb5a6, 0x9475eb, 0x5d64053, 0xf6514e64, 0x414e6405, 0x5d642356, 0x94f642])
def forestCodes_279_leaf_12 (j : Nat) : Nat := unpackF packedNum_84 20 (Nat.sub j 192)
set_option maxRecDepth 10000 in
def packedNum_85 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x95468043, 0x56904c68, 0x80476804, 0x366804b6, 0x6b15c6b0, 0x4f6b345, 0x46d24468, 0xd46c6d34, 0x44682356, 0x6f2466f2])
def forestCodes_279_leaf_13 (j : Nat) : Nat := unpackF packedNum_85 20 (Nat.sub j 208)
set_option maxRecDepth 10000 in
def packedNum_86 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2456f256, 0xf6824768, 0x82576824, 0x6c728606, 0x6825f728, 0x83300a35, 0x67502474, 0x483f7502, 0x467493f7, 0x7784274a])
def forestCodes_279_leaf_14 (j : Nat) : Nat := unpackF packedNum_86 20 (Nat.sub j 224)
set_option maxRecDepth 10000 in
def packedNum_87 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x84e78140, 0xe7794277, 0x794f7794, 0x3977a317, 0x74b4377a, 0xb4b7c135, 0x77d13574, 0xe05000a4, 0x507e0527, 0x7f15c7f1])
def forestCodes_279_leaf_15 (j : Nat) : Nat := unpackF packedNum_87 20 (Nat.sub j 240)
set_option maxRecDepth 10000 in
def packedNum_88 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5c7f15d, 0xd812467e, 0xe05e7e05, 0x5c828507, 0x8285d828, 0x15c7e152, 0xf850477e, 0xe15d8504, 0x5f7e15e7, 0x7e24e7e1])
def forestCodes_279_leaf_16 (j : Nat) : Nat := unpackF packedNum_88 20 (Nat.sub j 256)
def forestCodes_279_leaf_17 (j : Nat) : Nat := unpackF 0x889458884500a4f 20 (Nat.sub j 272)
def forestCodes_279_node_0 (j : Nat) : Nat := Bool.rec (forestCodes_279_leaf_1 j) (forestCodes_279_leaf_0 j) (Nat.blt j 16)
def forestCodes_279_node_1 (j : Nat) : Nat := Bool.rec (forestCodes_279_leaf_3 j) (forestCodes_279_leaf_2 j) (Nat.blt j 48)
def forestCodes_279_node_2 (j : Nat) : Nat := Bool.rec (forestCodes_279_node_1 j) (forestCodes_279_node_0 j) (Nat.blt j 32)
def forestCodes_279_node_3 (j : Nat) : Nat := Bool.rec (forestCodes_279_leaf_5 j) (forestCodes_279_leaf_4 j) (Nat.blt j 80)
def forestCodes_279_node_4 (j : Nat) : Nat := Bool.rec (forestCodes_279_leaf_8 j) (forestCodes_279_leaf_7 j) (Nat.blt j 128)
def forestCodes_279_node_5 (j : Nat) : Nat := Bool.rec (forestCodes_279_node_4 j) (forestCodes_279_leaf_6 j) (Nat.blt j 112)
def forestCodes_279_node_6 (j : Nat) : Nat := Bool.rec (forestCodes_279_node_5 j) (forestCodes_279_node_3 j) (Nat.blt j 96)
def forestCodes_279_node_7 (j : Nat) : Nat := Bool.rec (forestCodes_279_node_6 j) (forestCodes_279_node_2 j) (Nat.blt j 64)
def forestCodes_279_node_8 (j : Nat) : Nat := Bool.rec (forestCodes_279_leaf_10 j) (forestCodes_279_leaf_9 j) (Nat.blt j 160)
def forestCodes_279_node_9 (j : Nat) : Nat := Bool.rec (forestCodes_279_leaf_12 j) (forestCodes_279_leaf_11 j) (Nat.blt j 192)
def forestCodes_279_node_10 (j : Nat) : Nat := Bool.rec (forestCodes_279_node_9 j) (forestCodes_279_node_8 j) (Nat.blt j 176)
def forestCodes_279_node_11 (j : Nat) : Nat := Bool.rec (forestCodes_279_leaf_14 j) (forestCodes_279_leaf_13 j) (Nat.blt j 224)
def forestCodes_279_node_12 (j : Nat) : Nat := Bool.rec (forestCodes_279_leaf_17 j) (forestCodes_279_leaf_16 j) (Nat.blt j 272)
def forestCodes_279_node_13 (j : Nat) : Nat := Bool.rec (forestCodes_279_node_12 j) (forestCodes_279_leaf_15 j) (Nat.blt j 256)
def forestCodes_279_node_14 (j : Nat) : Nat := Bool.rec (forestCodes_279_node_13 j) (forestCodes_279_node_11 j) (Nat.blt j 240)
def forestCodes_279_node_15 (j : Nat) : Nat := Bool.rec (forestCodes_279_node_14 j) (forestCodes_279_node_10 j) (Nat.blt j 208)
def forestCodes_279_node_16 (j : Nat) : Nat := Bool.rec (forestCodes_279_node_15 j) (forestCodes_279_node_7 j) (Nat.blt j 144)
def forestCodes_279 (j : Nat) : Nat := forceW j (fun q => forestCodes_279_node_16 q)
def f_279 (j : Nat) : Nat × Nat := forceW (forestCodes_279 j) (fun code => (Nat.shiftRight code 11, Nat.land code (Nat.sub (Nat.shiftLeft 1 11) 1)))
def linkIndex_279_leaf_0 (j : Nat) : Nat := unpackF 0x198052a148052014044e113044c0130046311804410f101ef00b8001 14 (Nat.sub j 0)
def linkIndex_279_leaf_1 (j : Nat) : Nat := unpackF 0x20087a31e807811e007611d047021c006e11a8868119846601980660 14 (Nat.sub j 16)
def linkIndex_279_leaf_2 (j : Nat) : Nat := unpackF 0x2988a6029809682580960258090324008c223008c023008442100840 14 (Nat.sub j 32)
def linkIndex_279_leaf_3 (j : Nat) : Nat := unpackF 0x3900e403884d853600d423484c853200c423100c022f84b832a9caa0 14 (Nat.sub j 48)
def linkIndex_279_leaf_4 (j : Nat) : Nat := unpackF 0x43810a242810a042810054000fe13f80fe03e88e6a3980e603980e41 14 (Nat.sub j 64)
def linkIndex_279_leaf_5 (j : Nat) : Nat := unpackF 0x4b012c04b012c0498d1a6468116245811414501121448112043890e0 14 (Nat.sub j 80)
def linkIndex_279_leaf_6 (j : Nat) : Nat := unpackF 0x5605561558154155014e353814e052893a84d0d3214c813204c052c2 14 (Nat.sub j 96)
def linkIndex_279_leaf_7 (j : Nat) : Nat := unpackF 0x6501921640590063858e05db16e45a896a05815600580160057855a2 14 (Nat.sub j 112)
def linkIndex_279_leaf_8 (j : Nat) : Nat := unpackF 0x7001c006e8dba06e05b616d81b606c89b206a91a43659d9606581941 14 (Nat.sub j 128)
def linkIndex_279_leaf_9 (j : Nat) : Nat := unpackF 0x8482120830e0c08285df67689d817509d027401d007309c067001c00 14 (Nat.sub j 144)
def linkIndex_279_leaf_10 (j : Nat) : Nat := unpackF 0x8c8a3018c023008a122618982241890222188821a486821a08492120 14 (Nat.sub j 160)
def linkIndex_279_leaf_11 (j : Nat) : Nat := unpackF 0x988662094a24c393024639182460910644090863c38e863a08d8a360 14 (Nat.sub j 176)
def linkIndex_279_leaf_12 (j : Nat) : Nat := unpackF 0xa3028c0a286881a202861a1826cd9b026c09b026c09a0a6619982641 14 (Nat.sub j 192)
def linkIndex_279_leaf_13 (j : Nat) : Nat := unpackF 0xba02dc6b702dc0b702d25b482d01b402c46b00abe1af82bc1ae0a8d6 14 (Nat.sub j 208)
def linkIndex_279_leaf_14 (j : Nat) : Nat := unpackF 0xc5b3160c583160c583122bdbaf60bd82f60bb92ee0bb06ea1ba06e80 14 (Nat.sub j 224)
def linkIndex_279_leaf_15 (j : Nat) : Nat := unpackF 0xdd876c5da873f6cf83383ce03323cc83320cc83320cc07300cc032e1 14 (Nat.sub j 240)
def linkIndex_279_leaf_16 (j : Nat) : Nat := unpackF 0xe80f9a3e607961e583903e213880e203880e0137e1df83783de03780 14 (Nat.sub j 256)
def linkIndex_279_leaf_17 (j : Nat) : Nat := unpackF 0xef03bc0e9afa60 14 (Nat.sub j 272)
def linkIndex_279_node_0 (j : Nat) : Nat := Bool.rec (linkIndex_279_leaf_1 j) (linkIndex_279_leaf_0 j) (Nat.blt j 16)
def linkIndex_279_node_1 (j : Nat) : Nat := Bool.rec (linkIndex_279_leaf_3 j) (linkIndex_279_leaf_2 j) (Nat.blt j 48)
def linkIndex_279_node_2 (j : Nat) : Nat := Bool.rec (linkIndex_279_node_1 j) (linkIndex_279_node_0 j) (Nat.blt j 32)
def linkIndex_279_node_3 (j : Nat) : Nat := Bool.rec (linkIndex_279_leaf_5 j) (linkIndex_279_leaf_4 j) (Nat.blt j 80)
def linkIndex_279_node_4 (j : Nat) : Nat := Bool.rec (linkIndex_279_leaf_8 j) (linkIndex_279_leaf_7 j) (Nat.blt j 128)
def linkIndex_279_node_5 (j : Nat) : Nat := Bool.rec (linkIndex_279_node_4 j) (linkIndex_279_leaf_6 j) (Nat.blt j 112)
def linkIndex_279_node_6 (j : Nat) : Nat := Bool.rec (linkIndex_279_node_5 j) (linkIndex_279_node_3 j) (Nat.blt j 96)
def linkIndex_279_node_7 (j : Nat) : Nat := Bool.rec (linkIndex_279_node_6 j) (linkIndex_279_node_2 j) (Nat.blt j 64)
def linkIndex_279_node_8 (j : Nat) : Nat := Bool.rec (linkIndex_279_leaf_10 j) (linkIndex_279_leaf_9 j) (Nat.blt j 160)
def linkIndex_279_node_9 (j : Nat) : Nat := Bool.rec (linkIndex_279_leaf_12 j) (linkIndex_279_leaf_11 j) (Nat.blt j 192)
def linkIndex_279_node_10 (j : Nat) : Nat := Bool.rec (linkIndex_279_node_9 j) (linkIndex_279_node_8 j) (Nat.blt j 176)
def linkIndex_279_node_11 (j : Nat) : Nat := Bool.rec (linkIndex_279_leaf_14 j) (linkIndex_279_leaf_13 j) (Nat.blt j 224)
def linkIndex_279_node_12 (j : Nat) : Nat := Bool.rec (linkIndex_279_leaf_17 j) (linkIndex_279_leaf_16 j) (Nat.blt j 272)
def linkIndex_279_node_13 (j : Nat) : Nat := Bool.rec (linkIndex_279_node_12 j) (linkIndex_279_leaf_15 j) (Nat.blt j 256)
def linkIndex_279_node_14 (j : Nat) : Nat := Bool.rec (linkIndex_279_node_13 j) (linkIndex_279_node_11 j) (Nat.blt j 240)
def linkIndex_279_node_15 (j : Nat) : Nat := Bool.rec (linkIndex_279_node_14 j) (linkIndex_279_node_10 j) (Nat.blt j 208)
def linkIndex_279_node_16 (j : Nat) : Nat := Bool.rec (linkIndex_279_node_15 j) (linkIndex_279_node_7 j) (Nat.blt j 144)
def linkIndex_279 (j : Nat) : Nat := forceW j (fun q => linkIndex_279_node_16 q)
set_option maxRecDepth 10000 in
def packedNum_89 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8170001f, 0x71d81b00, 0xc82b2182, 0x47328432, 0x4104b3c0, 0x1274c84f, 0xf639475e, 0x42356794, 0x4f7da477, 0x1052882])
def linkData_279_leaf_0 (j : Nat) : Nat := unpackF packedNum_89 20 (Nat.sub j 0)
set_option maxRecDepth 10000 in
def packedNum_90 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1360505e, 0x60695e06, 0xda3a0ca3, 0x530ea520, 0x14a5613a, 0xa5b1525a, 0x51725e15, 0xbb571834, 0x2e1d35f1, 0x295e018])
def linkData_279_leaf_1 (j : Nat) : Nat := unpackF packedNum_90 20 (Nat.sub j 16)
set_option maxRecDepth 10000 in
def packedNum_91 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xb450425b, 0xe0205e04, 0x31590201, 0x6c03a350, 0x395e032, 0x460585e, 0x20784a07, 0x585e0285, 0x510814a0, 0x9159089])
def linkData_279_leaf_2 (j : Nat) : Nat := unpackF packedNum_91 20 (Nat.sub j 32)
set_option maxRecDepth 10000 in
def packedNum_92 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2350995b, 0xa0ba570a, 0x30600301, 0x56038520, 0xb1500aa, 0xa340c160, 0x20b2340a, 0xe3440d35, 0x450f1370, 0x12b5710b])
def linkData_279_leaf_3 (j : Nat) : Nat := unpackF packedNum_92 20 (Nat.sub j 48)
set_option maxRecDepth 10000 in
def packedNum_93 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3540fa4c, 0x61013510, 0x1c511135, 0x6c124591, 0x11344132, 0xa6c1413d, 0xa1436a08, 0x40620401, 0x3c161250, 0x1413d169])
def linkData_279_leaf_4 (j : Nat) : Nat := unpackF packedNum_93 20 (Nat.sub j 64)
set_option maxRecDepth 10000 in
def packedNum_94 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa6e0926c, 0x41436209, 0x6c5e17a4, 0x5e048521, 0xe2380a1, 0xb5610a52, 0xb19c5318, 0xa94e1ac5, 0x50112420, 0xb24e192])
def linkData_279_leaf_5 (j : Nat) : Nat := unpackF packedNum_94 20 (Nat.sub j 80)
set_option maxRecDepth 10000 in
def packedNum_95 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa601a248, 0x1b24811, 0xb95e1226, 0x521c16c0, 0x1ca6012a, 0x14218b44, 0x40c25e13, 0xe0361934, 0x5e1f0561, 0x2095e1f8])
def linkData_279_leaf_6 (j : Nat) : Nat := unpackF packedNum_95 20 (Nat.sub j 96)
set_option maxRecDepth 10000 in
def packedNum_96 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xb5221345, 0x5202441e, 0x213d0c93, 0x5f239572, 0x26b52249, 0x35627b53, 0xb29b5a28, 0xbb5e2ab5, 0x522295e2, 0x24360232])
def linkData_279_leaf_7 (j : Nat) : Nat := unpackF packedNum_96 20 (Nat.sub j 112)
set_option maxRecDepth 10000 in
def packedNum_97 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x93c2505a, 0x82335022, 0x635a25b5, 0x2d271252, 0x2885c231, 0x1252915c, 0x42b24c2a, 0xb45e2c24, 0x562d0262, 0x2f85e2f0])
def linkData_279_leaf_8 (j : Nat) : Nat := unpackF packedNum_97 20 (Nat.sub j 128)
set_option maxRecDepth 10000 in
def packedNum_98 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa5f31257, 0xe3235631, 0xe2522d95, 0x442eb562, 0x302562c2, 0x82430b5c, 0xe2e8262d, 0xc05c3004, 0x36330262, 0x3705e348])
def linkData_279_leaf_9 (j : Nat) : Nat := unpackF packedNum_98 20 (Nat.sub j 144)
set_option maxRecDepth 10000 in
def packedNum_99 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x95601126, 0xf39a5737, 0xbb453a25, 0x453395e3, 0x3513d343, 0xa443595f, 0xf3624436, 0xc2443614, 0x5d3805c2, 0x38847391])
def linkData_279_leaf_10 (j : Nat) : Nat := unpackF packedNum_99 20 (Nat.sub j 160)
set_option maxRecDepth 10000 in
def packedNum_100 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x83633824, 0x40292435, 0xb3453a95, 0x24360343, 0x34026039, 0x92636834, 0x23b25f04, 0xc84e3784, 0x5e3705d3, 0x3d14f3c8])
def linkData_279_leaf_11 (j : Nat) : Nat := unpackF packedNum_100 20 (Nat.sub j 176)
set_option maxRecDepth 10000 in
def packedNum_101 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x15d14955, 0x53ea353e, 0x24d3fa4, 0x5d282554, 0x3dc6c40a, 0x24439052, 0x43f2343f, 0x60264182, 0x56478364, 0x4895e480])
def linkData_279_leaf_12 (j : Nat) : Nat := unpackF packedNum_101 20 (Nat.sub j 192)
set_option maxRecDepth 10000 in
def packedNum_102 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3454ba5f, 0xf4204e4c, 0x5a350814, 0x3b428374, 0x44936430, 0xa4445236, 0x94434443, 0x40294382, 0x5e4685e4, 0x47345081])
def linkData_279_leaf_13 (j : Nat) : Nat := unpackF packedNum_102 20 (Nat.sub j 208)
set_option maxRecDepth 10000 in
def packedNum_103 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x81642014, 0x63804446, 0xaa464904, 0x344b3464, 0x4a234499, 0x83444814, 0x44501449, 0x80244a03, 0x26458240, 0x5016470])
def linkData_279_leaf_14 (j : Nat) : Nat := unpackF packedNum_103 20 (Nat.sub j 224)
set_option maxRecDepth 10000 in
def packedNum_104 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x452081a, 0x63c84648, 0x885a3c85, 0x4d4d1454, 0x4e157171, 0xa355015f, 0x55524451, 0x724656a4, 0x4d5824a5, 0x592552ba])
def linkData_279_leaf_15 (j : Nat) : Nat := unpackF packedNum_104 20 (Nat.sub j 240)
set_option maxRecDepth 10000 in
def packedNum_105 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa5d59a57, 0x45c25f5b, 0xdb465cb4, 0x444d94e5, 0x4f3444ea, 0x8144fc6c, 0x44d95405, 0x135450a5, 0x54522445, 0x53a5652a])
def linkData_279_leaf_16 (j : Nat) : Nat := unpackF packedNum_105 20 (Nat.sub j 256)
set_option maxRecDepth 10000 in
def packedNum_106 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x23854b48, 0x45435c53, 0x584e5324, 0x3f4e9375, 0x56246509, 0x84a52234, 0x457a344a, 0x8b442c24, 0x6c52a345, 0x53a345a1])
def linkData_279_leaf_17 (j : Nat) : Nat := unpackF packedNum_106 20 (Nat.sub j 272)
set_option maxRecDepth 10000 in
def packedNum_107 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xb565b46c, 0x7543445a, 0x113f4f13, 0x4a5d24d5, 0x57a344b0, 0x1558a38, 0xd0c83506, 0xf2565e83, 0x5660b525, 0x62b5a613])
def linkData_279_leaf_18 (j : Nat) : Nat := unpackF packedNum_107 20 (Nat.sub j 288)
set_option maxRecDepth 10000 in
def packedNum_108 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa426335e, 0x66025c5f, 0x185c5fb5, 0x276215c6, 0x3102b238, 0x4f39843, 0x5640534e, 0x485d1485, 0x4e6585f6, 0x6615e661])
def linkData_279_leaf_19 (j : Nat) : Nat := unpackF packedNum_108 20 (Nat.sub j 304)
set_option maxRecDepth 10000 in
def packedNum_109 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x25566a35, 0xe6725d61, 0x516c6514, 0x156505d6, 0x24827068, 0x433182b, 0x76984568, 0xa84b6a04, 0x4f1704d6, 0x3a0536c8])
def linkData_279_leaf_20 (j : Nat) : Nat := unpackF packedNum_109 20 (Nat.sub j 320)
set_option maxRecDepth 10000 in
def packedNum_110 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x85b3d057, 0x65005f4b, 0x61566614, 0x456ea356, 0x7124770a, 0xa4f6324d, 0xf7225771, 0x382473a5, 0x4c689543, 0x3a852690])
def linkData_279_leaf_21 (j : Nat) : Nat := unpackF packedNum_110 20 (Nat.sub j 336)
set_option maxRecDepth 10000 in
def packedNum_111 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x84007014, 0x60802468, 0x79246b03, 0x5c251360, 0x6c3456b9, 0x85869044, 0x44d9446b, 0xdb446d24, 0x156e46c6, 0x6c04b0a0])
def linkData_279_leaf_22 (j : Nat) : Nat := unpackF packedNum_111 20 (Nat.sub j 352)
set_option maxRecDepth 10000 in
def packedNum_112 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2443b053, 0x66fa466f, 0xa8157025, 0x346f2340, 0xb8156fa, 0x6c72860, 0x77023473, 0x101b1801, 0x3f748332, 0x3b843760])
def linkData_279_leaf_23 (j : Nat) : Nat := unpackF packedNum_112 20 (Nat.sub j 368)
set_option maxRecDepth 10000 in
def packedNum_113 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4b3e847, 0xf5184f4c, 0x69477693, 0x466e94f6, 0x7bb43772, 0x247cb4b, 0x77582675, 0xf0351881, 0x3f5283d3, 0x77842538])
def linkData_279_leaf_24 (j : Nat) : Nat := unpackF packedNum_113 20 (Nat.sub j 384)
set_option maxRecDepth 10000 in
def packedNum_114 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x13f7884e, 0xe7914270, 0xa14f7994, 0x397aa317, 0x781407b2, 0x81778040, 0x47c13519, 0xa8177aa5, 0x547d1351, 0x1b8177b2])
def linkData_279_leaf_25 (j : Nat) : Nat := unpackF packedNum_114 20 (Nat.sub j 400)
set_option maxRecDepth 10000 in
def packedNum_115 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x84532029, 0xf5904d3f, 0xe0505984, 0x557e8527, 0x8085c280, 0x5e8185d, 0xf5f12582, 0x41527214, 0x5c611558, 0x8615d849])
def linkData_279_leaf_26 (j : Nat) : Nat := unpackF packedNum_115 20 (Nat.sub j 416)
set_option maxRecDepth 10000 in
def packedNum_116 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x15f8695e, 0xe7723487, 0x7a5e87a4, 0x5c7294f8, 0x7f150288, 0x15d7f95c, 0x477a3480, 0x303f7823, 0x46559467, 0x2c254812])
def linkData_279_leaf_27 (j : Nat) : Nat := unpackF packedNum_116 20 (Nat.sub j 432)
set_option maxRecDepth 10000 in
def packedNum_117 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5c82850, 0x48385d83, 0xf0507892, 0x5c8285c7, 0x79234621, 0x475a03f, 0x98584f85, 0xc0151334, 0x5c7f8501, 0x79924830])
def linkData_279_leaf_28 (j : Nat) : Nat := unpackF packedNum_117 20 (Nat.sub j 448)
set_option maxRecDepth 10000 in
def packedNum_118 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x86c80060, 0x77a23483, 0x88451d01, 0x552b84d8, 0x5b85d400, 0x1455c05f, 0xf6314d89, 0x7a467395, 0x87a568])
def linkData_279_leaf_29 (j : Nat) : Nat := unpackF packedNum_118 20 (Nat.sub j 464)
def linkData_279_node_0 (j : Nat) : Nat := Bool.rec (linkData_279_leaf_2 j) (linkData_279_leaf_1 j) (Nat.blt j 32)
def linkData_279_node_1 (j : Nat) : Nat := Bool.rec (linkData_279_node_0 j) (linkData_279_leaf_0 j) (Nat.blt j 16)
def linkData_279_node_2 (j : Nat) : Nat := Bool.rec (linkData_279_leaf_4 j) (linkData_279_leaf_3 j) (Nat.blt j 64)
def linkData_279_node_3 (j : Nat) : Nat := Bool.rec (linkData_279_leaf_6 j) (linkData_279_leaf_5 j) (Nat.blt j 96)
def linkData_279_node_4 (j : Nat) : Nat := Bool.rec (linkData_279_node_3 j) (linkData_279_node_2 j) (Nat.blt j 80)
def linkData_279_node_5 (j : Nat) : Nat := Bool.rec (linkData_279_node_4 j) (linkData_279_node_1 j) (Nat.blt j 48)
def linkData_279_node_6 (j : Nat) : Nat := Bool.rec (linkData_279_leaf_8 j) (linkData_279_leaf_7 j) (Nat.blt j 128)
def linkData_279_node_7 (j : Nat) : Nat := Bool.rec (linkData_279_leaf_10 j) (linkData_279_leaf_9 j) (Nat.blt j 160)
def linkData_279_node_8 (j : Nat) : Nat := Bool.rec (linkData_279_node_7 j) (linkData_279_node_6 j) (Nat.blt j 144)
def linkData_279_node_9 (j : Nat) : Nat := Bool.rec (linkData_279_leaf_12 j) (linkData_279_leaf_11 j) (Nat.blt j 192)
def linkData_279_node_10 (j : Nat) : Nat := Bool.rec (linkData_279_leaf_14 j) (linkData_279_leaf_13 j) (Nat.blt j 224)
def linkData_279_node_11 (j : Nat) : Nat := Bool.rec (linkData_279_node_10 j) (linkData_279_node_9 j) (Nat.blt j 208)
def linkData_279_node_12 (j : Nat) : Nat := Bool.rec (linkData_279_node_11 j) (linkData_279_node_8 j) (Nat.blt j 176)
def linkData_279_node_13 (j : Nat) : Nat := Bool.rec (linkData_279_node_12 j) (linkData_279_node_5 j) (Nat.blt j 112)
def linkData_279_node_14 (j : Nat) : Nat := Bool.rec (linkData_279_leaf_17 j) (linkData_279_leaf_16 j) (Nat.blt j 272)
def linkData_279_node_15 (j : Nat) : Nat := Bool.rec (linkData_279_node_14 j) (linkData_279_leaf_15 j) (Nat.blt j 256)
def linkData_279_node_16 (j : Nat) : Nat := Bool.rec (linkData_279_leaf_19 j) (linkData_279_leaf_18 j) (Nat.blt j 304)
def linkData_279_node_17 (j : Nat) : Nat := Bool.rec (linkData_279_leaf_21 j) (linkData_279_leaf_20 j) (Nat.blt j 336)
def linkData_279_node_18 (j : Nat) : Nat := Bool.rec (linkData_279_node_17 j) (linkData_279_node_16 j) (Nat.blt j 320)
def linkData_279_node_19 (j : Nat) : Nat := Bool.rec (linkData_279_node_18 j) (linkData_279_node_15 j) (Nat.blt j 288)
def linkData_279_node_20 (j : Nat) : Nat := Bool.rec (linkData_279_leaf_23 j) (linkData_279_leaf_22 j) (Nat.blt j 368)
def linkData_279_node_21 (j : Nat) : Nat := Bool.rec (linkData_279_leaf_25 j) (linkData_279_leaf_24 j) (Nat.blt j 400)
def linkData_279_node_22 (j : Nat) : Nat := Bool.rec (linkData_279_node_21 j) (linkData_279_node_20 j) (Nat.blt j 384)
def linkData_279_node_23 (j : Nat) : Nat := Bool.rec (linkData_279_leaf_27 j) (linkData_279_leaf_26 j) (Nat.blt j 432)
def linkData_279_node_24 (j : Nat) : Nat := Bool.rec (linkData_279_leaf_29 j) (linkData_279_leaf_28 j) (Nat.blt j 464)
def linkData_279_node_25 (j : Nat) : Nat := Bool.rec (linkData_279_node_24 j) (linkData_279_node_23 j) (Nat.blt j 448)
def linkData_279_node_26 (j : Nat) : Nat := Bool.rec (linkData_279_node_25 j) (linkData_279_node_22 j) (Nat.blt j 416)
def linkData_279_node_27 (j : Nat) : Nat := Bool.rec (linkData_279_node_26 j) (linkData_279_node_19 j) (Nat.blt j 352)
def linkData_279_node_28 (j : Nat) : Nat := Bool.rec (linkData_279_node_27 j) (linkData_279_node_13 j) (Nat.blt j 240)
def linkData_279 (j : Nat) : Nat := forceW j (fun q => linkData_279_node_28 q)
def l_279 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_279 linkData_279 5 11 6 p t))
set_option maxRecDepth 10000 in
def packedNum_119 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5550555, 0x0, 0x2222000, 0x44000000, 0x444444, 0xaa800000, 0x888aa, 0x15500000, 0x11551, 0x88880000, 0x8888, 0x15554000, 0x1111, 0x2a80000, 0x2a8, 0x55000000, 0x55, 0xaaaaaaa0, 0xa, 0x44004444, 0x80004444, 0x88888888, 0x50000888, 0x14444555, 0xaa000111, 0xaa000022, 0x55400022, 0x55445544, 0xaaa80004, 0x2220888a, 0x2])
def cacheDict_279_leaf_0 (j : Nat) : Nat := unpackF packedNum_119 61 (Nat.sub j 0)
set_option maxRecDepth 10000 in
def packedNum_120 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x44444444, 0xa0004444, 0x88888aaa, 0x44000888, 0x45444544, 0x22000144, 0x222a222a, 0x5000002a, 0x50055005, 0xaaaa0005, 0xaaaa0000, 0x55554000, 0x15554155, 0x8aaaa800, 0x2aaa888, 0x44444400, 0x555544, 0x888aaaa0, 0xaaaa8, 0x54015554, 0x80015555, 0xaaaaaaaa, 0x2aaa, 0x1111000, 0x22011000, 0x22222200, 0x44402200, 0x4444444, 0xaaa80440, 0x2a8888a, 0x88])
def cacheDict_279_leaf_1 (j : Nat) : Nat := unpackF packedNum_120 61 (Nat.sub j 16)
set_option maxRecDepth 10000 in
def packedNum_121 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x111111, 0x20111111, 0x22222222, 0x54022222, 0x54444555, 0x2a804555, 0x22002a80, 0x14402200, 0x4411441, 0x22aa0440, 0x8822aa, 0x11110088, 0x111111, 0x22aaa811, 0x2002aa22, 0x44444402, 0x44444400, 0x888aaaa0, 0x88aaaa8, 0x45540000, 0x1540000, 0x2aaa8000, 0x502a8000, 0x50055005, 0xaa055005, 0xaa22aa22, 0x1540aa00, 0x15511551, 0xaaa81540, 0x2aa22aa, 0x2a8])
def cacheDict_279_leaf_2 (j : Nat) : Nat := unpackF packedNum_121 61 (Nat.sub j 32)
set_option maxRecDepth 10000 in
def packedNum_122 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55550055, 0xa0550055, 0xaaaaaaaa, 0x540aa00a, 0x54455445, 0x15445, 0xaa800000, 0x55502aaa, 0x55500555, 0xaaaa0555, 0xaaaaaaaa, 0x404440aa, 0x40444044, 0x8aaaa844, 0x8aaaa808, 0x44044408, 0x44044404, 0xaaa0aaa4, 0x88808880, 0x11115554, 0x91115554, 0x82828282, 0x2828282, 0x555000, 0x555000, 0xaa000000, 0x554aaa0a, 0x55415541, 0x15541, 0x8800, 0x8800])
def cacheDict_279_leaf_3 (j : Nat) : Nat := unpackF packedNum_122 61 (Nat.sub j 48)
set_option maxRecDepth 10000 in
def packedNum_123 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x11001100, 0x2200220, 0x2200220, 0x1540154, 0xaac40044, 0x802aaaaa, 0x50088008, 0x50011005, 0xaaab1005, 0xaaaa2200, 0x2200, 0x40000000, 0x88000444, 0x88000088, 0x44555588, 0x11000044, 0xaaa00011, 0x2220000a, 0x55555556, 0x44440001, 0x80000000, 0x18888888, 0x10000111, 0x23111111, 0x22002200, 0x44622222, 0x44444444, 0x22244444, 0x888a2222, 0x8888])
def cacheDict_279_leaf_4 (j : Nat) : Nat := unpackF packedNum_123 61 (Nat.sub j 64)
set_option maxRecDepth 10000 in
def packedNum_124 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55115511, 0x31111111, 0x2aaaa222, 0x56222222, 0x45555555, 0x444444, 0xaa800000, 0x555888aa, 0x55500005, 0xaaab1115, 0xaaaa2222, 0x15556222, 0x55555111, 0xaaaaac44, 0x8aaaaaaa, 0x44004488, 0x44004411, 0x11, 0x2aa00000, 0x45540002, 0x45540000, 0x2aaa8000, 0x58aa8000, 0x5555555, 0xab155000, 0xaa00aa00, 0x1562aa00, 0x15445540, 0x45540, 0x88888aa8, 0x8aa8])
def cacheDict_279_leaf_5 (j : Nat) : Nat := unpackF packedNum_124 61 (Nat.sub j 80)
set_option maxRecDepth 10000 in
def packedNum_125 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xb1551155, 0xa00aa00a, 0x562aa22a, 0x54015445, 0xaac55445, 0xaa88aa88, 0x5558aa88, 0x15555555, 0x11551, 0xaaaa0000, 0x555562aa, 0x55554455, 0x280455, 0xa80028, 0x50505a8, 0x15050505, 0xa0a0a0b5, 0xa2a2a2a0, 0x14141416, 0xd5545554, 0x82aa82aa, 0xaaa8aaa])
def cacheDict_279_leaf_6 (j : Nat) : Nat := unpackF packedNum_125 61 (Nat.sub j 96)
def cacheDict_279_node_0 (j : Nat) : Nat := Bool.rec (cacheDict_279_leaf_2 j) (cacheDict_279_leaf_1 j) (Nat.blt j 32)
def cacheDict_279_node_1 (j : Nat) : Nat := Bool.rec (cacheDict_279_node_0 j) (cacheDict_279_leaf_0 j) (Nat.blt j 16)
def cacheDict_279_node_2 (j : Nat) : Nat := Bool.rec (cacheDict_279_leaf_4 j) (cacheDict_279_leaf_3 j) (Nat.blt j 64)
def cacheDict_279_node_3 (j : Nat) : Nat := Bool.rec (cacheDict_279_leaf_6 j) (cacheDict_279_leaf_5 j) (Nat.blt j 96)
def cacheDict_279_node_4 (j : Nat) : Nat := Bool.rec (cacheDict_279_node_3 j) (cacheDict_279_node_2 j) (Nat.blt j 80)
def cacheDict_279_node_5 (j : Nat) : Nat := Bool.rec (cacheDict_279_node_4 j) (cacheDict_279_node_1 j) (Nat.blt j 48)
def cacheDict_279 (j : Nat) : Nat := forceW j (fun q => cacheDict_279_node_5 q)
set_option maxRecDepth 10000 in
def packedNum_126 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xb0a89059, 0x4e76, 0x0, 0x0, 0x68000000, 0x586ca891, 0x5126e73b, 0x1, 0x0, 0x22670000, 0x3b586ca8, 0xdce120a7, 0x2a24, 0x0, 0xc1536600, 0x273b586c, 0x2411b046, 0x5449b9c, 0x0, 0xb0d98465, 0xb1e74776, 0x3608c4e2, 0x93738482, 0x660000a8, 0x76b0d823, 0xe2b1e747, 0x9b9c2414, 0x544, 0x24650000, 0xbb586c80, 0x3ce36423, 0x84829c56, 0xa89373, 0xd8246500, 0xa7477cb0, 0x563bb58f, 0x7384829c, 0xa893, 0x54802376, 0x139dac36, 0x120a71b2, 0x2a24dce, 0x66000000, 0x586ca823, 0xb58fa73e, 0x9b9c2413, 0x544, 0x52670000, 0x4b76b0d9, 0xdce132e7, 0x2a24, 0x0, 0x61b36600, 0xe74b8eed, 0x265ce2b1, 0x5449b9c, 0x0, 0xb0d89267, 0xad273b68, 0x2a24dac2, 0x0, 0x67000000, 0x76b0d892, 0xe2b1e747, 0x2a24dc, 0x0, 0xb3660000, 0x4a8eed61, 0x3c7132a7, 0x449b9c56, 0x5, 0xd8636600, 0xa74776b0, 0x563c7121, 0x5449b9c])
def cacheRows_279_leaf_0 (j : Nat) : Nat := unpackF packedNum_126 152 (Nat.sub j 0)
set_option maxRecDepth 10000 in
def packedNum_127 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xb0c89366, 0x66674776, 0x9c563c73, 0x5449b, 0x66000000, 0x586c5893, 0xe362e3bb, 0x9b9c563c, 0x544, 0x93660000, 0xbb586c80, 0x3ce36423, 0x449b9c56, 0x5, 0x80937600, 0xa3bb586c, 0x1e71b213, 0xa24dce2b, 0x2, 0xb0d89366, 0x8fa7477c, 0x9c563bb5, 0x5449b, 0x65000000, 0x8ef8d894, 0xe598f1ce, 0xc776b1f4, 0xa893738a, 0x95540000, 0x4e8ef870, 0x663c66c7, 0xddac7d39, 0x24dce2b1, 0xd893762a, 0xe74776b0, 0x1e72cc78, 0xa24dce2b, 0x2, 0xb0709465, 0x63a74776, 0x9cb31e33, 0x93738ac7, 0x670000a8, 0x6ab0a892, 0xc36d673b, 0x2a24da, 0x0, 0x93660000, 0x3b5884a8, 0xace6a867, 0x449b586d, 0x5, 0xa0926700, 0x273b5854, 0x24dac365, 0x2a, 0x0, 0x54a09356, 0x6b1f4e7c, 0x36b0d947, 0xa89, 0x67000000, 0x58545892, 0xe362e73b, 0x2a24dc, 0x0, 0x93760000, 0xb2585458, 0x60b6539d, 0x4dce362d, 0x2a2, 0x58946500, 0xa73b58a8, 0x2d9322aa, 0x738d8b58, 0xa893])
def cacheRows_279_leaf_1 (j : Nat) : Nat := unpackF packedNum_127 152 (Nat.sub j 16)
set_option maxRecDepth 10000 in
def packedNum_128 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x54589465, 0x8fa73e64, 0x582d93b5, 0x93738d8b, 0x660000a8, 0x58545893, 0xb58fa73e, 0x9b9c6c5b, 0x544, 0x94650000, 0xce7c5458, 0xf4e598f1, 0x8d8b76b1, 0xa89373, 0x58946500, 0x9f365854, 0xb1f4e7cd, 0x738d8b76, 0xa893, 0x54589465, 0xce1f3858, 0x76b1f4e7, 0x93738d8b, 0x760000a8, 0x58545893, 0xcc78e73b, 0xce362e72, 0x2a24d, 0x94650000, 0x4e76b058, 0x1e32b6ad, 0x8d8b9cb3, 0xa89373, 0x58927700, 0x9dac3654, 0x6e71b173, 0x1512, 0x0, 0x40589376, 0x139dac2a, 0x362cd8b2, 0x2a24dce, 0x67000000, 0x76b0a892, 0xe375ebce, 0x2a24dc, 0x0, 0x92670000, 0x3b585480, 0xdce36427, 0x2a24, 0x0, 0x80927700, 0x9dac3654, 0x6e71b213, 0x1512, 0x0, 0x64809376, 0x339dac36, 0x3640a903, 0x2a24dce, 0x66000000, 0x58545893, 0xb202e73b, 0x9b9c6c81, 0x544, 0x92670000, 0x4676b0a8, 0xdce371a7, 0x2a24, 0x0, 0xa8935600, 0x2edd9cec, 0x38dc68cb, 0xa8937])
def cacheRows_279_leaf_2 (j : Nat) : Nat := unpackF packedNum_128 152 (Nat.sub j 32)
set_option maxRecDepth 10000 in
def packedNum_129 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x6ca89267, 0x8fa73e58, 0x2a24dbb5, 0x0, 0x66000000, 0x7c6ca893, 0xe598f1ce, 0x9b76b1f4, 0x544, 0x94550000, 0x4e7c5470, 0x663c66c7, 0xddac7d39, 0x15126, 0xa8937600, 0x9f36586c, 0xfa73e6d3, 0xa24dbb58, 0x2, 0x54989465, 0x64e73e58, 0x9cf9b363, 0x936ed63e, 0x760000a8, 0x586ca893, 0xe7139f38, 0xbb58fa73, 0x2a24d, 0x94650000, 0x3e585490, 0xc38364a7, 0xd63e9cf9, 0xa8936e, 0xa8927700, 0xe73b586c, 0x6e72cc78, 0x1512, 0x0, 0xb0d89366, 0xb6ad4e76, 0x9cb31e32, 0x5449b, 0x66000000, 0x58547093, 0x3363a73b, 0x9b9cb31e, 0x544, 0x92770000, 0xbb586ca8, 0x72c833a0, 0x15126e, 0x0, 0x48816800, 0x273b5854, 0x15122, 0x0, 0x0, 0xb0a89267, 0xc273b60, 0x2a2442c1, 0x0, 0x66000000, 0x5874a893, 0xe607673b, 0x88582184, 0x544, 0x92670000, 0xce76b0a8, 0x44e11468, 0x2a24, 0x0, 0xa8926700, 0x274c76b0, 0x2444e113, 0x2a])
def cacheRows_279_leaf_3 (j : Nat) : Nat := unpackF packedNum_129 152 (Nat.sub j 48)
set_option maxRecDepth 10000 in
def packedNum_130 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xeca89356, 0x8b31629c, 0x113844c9, 0xa89, 0x67000000, 0x76b0a882, 0xe132e74b, 0x2a2444, 0x0, 0x82670000, 0x3e585448, 0x43b58fa7, 0x2a24, 0x0, 0xa8916800, 0x673b62b0, 0x2c12c, 0x0, 0x0, 0xaca89267, 0xaae73b58, 0x58258b12, 0x0, 0x66000000, 0x76b15893, 0xe2b1e747, 0xb162555c, 0xb04, 0x93660000, 0x3b5870a8, 0x5ce56727, 0x4b16255, 0xb, 0xa8927700, 0x673b62b0, 0xc6715ab5, 0x2c12, 0x0, 0x7ca89366, 0x27e73b58, 0x9c56ad56, 0xb04b1, 0x77000000, 0x62b0a892, 0x58f3a3bb, 0x2c12c671, 0x0, 0x63760000, 0xbb62b0a8, 0x3890d3a3, 0x58ce2b1e, 0x582, 0xa8936600, 0xe73b589c, 0x563c7629, 0xb04b19c, 0x0, 0x9ca89376, 0xf3a3bb58, 0x2b1e3b14, 0x58258ce, 0x67000000, 0x5878a892, 0xe627a73b, 0x58258c, 0x0, 0x93660000, 0x3b5888a8, 0xf1e2a8a7, 0x4b19cc4, 0xb, 0xa8927700, 0x9db15878, 0xc67313d3, 0x2c12])
def cacheRows_279_leaf_4 (j : Nat) : Nat := unpackF packedNum_130 152 (Nat.sub j 64)
set_option maxRecDepth 10000 in
def packedNum_131 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xb0a89267, 0x39324e76, 0x58258ce6, 0x0, 0x56000000, 0x9ced6153, 0x4c827060, 0x963398e, 0x16, 0x93560000, 0xdb9ced60, 0x8e4c856d, 0x16096339, 0x0, 0xa8926700, 0xa73b5898, 0x258ce629, 0x58, 0x0, 0xa4a89366, 0xaa673b58, 0x9cc53262, 0xb04b1, 0x77000000, 0x5898a892, 0x14d39db1, 0x2c12c673, 0x0, 0x93660000, 0x3b5878a8, 0x3314c7a7, 0x4b19cc5, 0xb, 0xa8926700, 0x274076b0, 0x258ce630, 0x58, 0x0, 0xeca89356, 0xb30e19c, 0x63398c08, 0x1609, 0x68000000, 0x58544871, 0xc121e73b, 0x2, 0x0, 0x92670000, 0x3b5868a8, 0x3950e6a7, 0x5824, 0x0, 0xd0936600, 0xe74776b0, 0x1cd4e2b1, 0xb04872a, 0x0, 0x54509366, 0x42a73b58, 0x2a1cd4e3, 0xb0487, 0x66000000, 0x7668a893, 0xe598f1ce, 0x872a1cd4, 0xb04, 0x92670000, 0x4e76b0a8, 0x3ce0f428, 0x5824, 0x0, 0xa8926700, 0x674d76b0, 0x243ce0f3, 0x58])
def cacheRows_279_leaf_5 (j : Nat) : Nat := unpackF packedNum_131 152 (Nat.sub j 80)
set_option maxRecDepth 10000 in
def packedNum_132 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xeca89366, 0x98f1ce9a, 0x9c1e6ce5, 0xb0487, 0x55000000, 0x7690a894, 0x3c73524e, 0x79b3966, 0x2c121e7, 0x72770000, 0x3b585448, 0x715ab567, 0x2c121e, 0x0, 0x48727700, 0xa3bb5854, 0x1e7158f3, 0x2c12, 0x0, 0x54487267, 0x98f1ce76, 0x58243ce5, 0x0, 0x68000000, 0x58544821, 0xe120a73b, 0x4, 0x0, 0x92670000, 0x3b585ca8, 0x115045e7, 0x9c24, 0x0, 0xb8936600, 0xe74776b0, 0x8bce2b1, 0x1384822a, 0x0, 0x5ca89366, 0x8fa73e58, 0x2a08bbb5, 0x138482, 0x67000000, 0x5ab0a892, 0xc04b673b, 0x9c2412, 0x0, 0x93660000, 0x3b58a8a8, 0x6ad2aaa7, 0x84825809, 0x13, 0xa8937600, 0xa3bb5ab0, 0xb67158f3, 0xc2412c04, 0x9, 0xb4a89465, 0x8fa7477c, 0x9c563bb5, 0x904b012d, 0x56000270, 0x7cb4a893, 0xd76b1f4e, 0x904b012, 0x27, 0x92670000, 0x4b76b0a8, 0x14e052e7, 0x9c24, 0x0, 0xa8226700, 0xa94e76b0, 0x2414e134, 0x9c])
def cacheRows_279_leaf_6 (j : Nat) : Nat := unpackF packedNum_132 152 (Nat.sub j 96)
set_option maxRecDepth 10000 in
def packedNum_133 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xed615356, 0x40a7cf9c, 0x5384d2a, 0x2709, 0x65000000, 0x9ced6154, 0xf2b5ab4f, 0xd2a40a7c, 0x70905384, 0x23660002, 0x4976b0a8, 0x9522b267, 0x84829c26, 0x13, 0x48227700, 0x673b5854, 0xa715ab5, 0x4e12, 0x0, 0x54482277, 0xf3a3bb58, 0x120a7158, 0x4e, 0x66000000, 0x76b0a823, 0x7132a74a, 0x829c563c, 0x1384, 0x23760000, 0xbe585448, 0xdac7d3a3, 0x414e2b1d, 0x9c2, 0x48226700, 0xa73e5854, 0x2413b58f, 0x9c, 0x0, 0xb0a89168, 0x34a94e76, 0x4e1, 0x0, 0x67000000, 0x96ed6152, 0xe132e94e, 0x9c2694, 0x0, 0x92770000, 0x4776b0a8, 0x7158f4a7, 0x4e134a, 0x0, 0x60936600, 0x273b5854, 0x563d28e3, 0x1384d29c, 0x0, 0xb0a89267, 0xb2674976, 0x9c269522, 0x0, 0x67000000, 0x7cb0a892, 0xb58fa94e, 0x9c2693, 0x0, 0x93560000, 0xe3a4f8a8, 0x63e9cb31, 0x2709a4ed, 0x0, 0xa8926700, 0xf1d276b0, 0x2694e598, 0x9c])
def cacheRows_279_leaf_7 (j : Nat) : Nat := unpackF packedNum_133 152 (Nat.sub j 112)
set_option maxRecDepth 10000 in
def packedNum_134 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xb0a89267, 0x90694176, 0x9c2694e5, 0x0, 0x67000000, 0x76b0a892, 0x2590a742, 0x9c2695, 0x0, 0x51680000, 0x3b585448, 0x4e12167, 0x0, 0x0, 0xc8925700, 0x4cce76b0, 0x384852a1, 0x1, 0x0, 0xed619356, 0xc265ce96, 0xa542999, 0x2709, 0x65000000, 0x96ed6194, 0xb335ab4e, 0x999c265c, 0x7090a542, 0x14650002, 0x4b76b0c9, 0x5cb32467, 0x42999c26, 0x27090a5, 0xc9155400, 0x30e19cec, 0x2cc9196b, 0xa6670997, 0x9c242950, 0xb0c91554, 0x6ef4e99c, 0x972cc919, 0x50a66709, 0x559c2429, 0x9d2dd994, 0xb96b30e1, 0x8533384c, 0x4e1214a, 0x94550000, 0xe99d2d61, 0x4cb96ef4, 0x4a853338, 0x4e121, 0xc8935600, 0x1f4e7cb0, 0x5429976b, 0x27090a, 0x0, 0x64a89267, 0xa6673b58, 0x9c242950, 0x0, 0x66000000, 0x76b0c953, 0xe132e74b, 0x852a14cc, 0x1384, 0x93660000, 0x3e5864a8, 0xcbb58fa7, 0x84852a14, 0x13, 0xa8926700, 0xa73b5cb0, 0x242ac0ab, 0x9c])
def cacheRows_279_leaf_8 (j : Nat) : Nat := unpackF packedNum_134 152 (Nat.sub j 128)
set_option maxRecDepth 10000 in
def packedNum_135 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xb0a89267, 0xb4a94e76, 0x9c242ce0, 0x0, 0x67000000, 0x76b0a852, 0xe132e74b, 0x9c242c, 0x0, 0x53660000, 0xce96ed61, 0x5cb0b3e7, 0x84859c26, 0x13, 0xd9545500, 0x30e19f39, 0x2c2cf96b, 0x21670997, 0x4e1, 0x39615455, 0x6ef4e99f, 0x972c2cf9, 0xe1216709, 0x66000004, 0x96eca853, 0xb59870ce, 0x859c265c, 0x1384, 0x53660000, 0xce96b0a8, 0x5cb77a74, 0x84859c26, 0x13, 0x48527700, 0xa3bb5854, 0x167158f3, 0x4e12, 0x0, 0x54485267, 0x8fa73e58, 0x9c242bb5, 0x0, 0x68000000, 0x76b0a891, 0xe132e74b, 0x4, 0x0, 0x92670000, 0x4e76b0a8, 0x5cb2b52a, 0x9c26, 0x0, 0x60936600, 0xea4e8eed, 0x56a4e2b1, 0x1384cb96, 0x0, 0xb0a89277, 0xb5674b76, 0x132e715a, 0x4e, 0x66000000, 0x9ceca893, 0xb59870d5, 0xcb9c56ac, 0x1384, 0x93660000, 0xd59cb0a8, 0xacb77a74, 0x84cb9c56, 0x13, 0x78936600, 0xe73b5854, 0x56ad5963, 0x1384cb9c])
def cacheRows_279_leaf_9 (j : Nat) : Nat := unpackF packedNum_135 152 (Nat.sub j 144)
set_option maxRecDepth 10000 in
def packedNum_136 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xb0a89277, 0xf3a5c776, 0x132e7158, 0x4e, 0x66000000, 0x8eeca893, 0xb59870ce, 0xcb9c563c, 0x1384, 0x93660000, 0xce8eb0a8, 0x3cb77a74, 0x84cb9c56, 0x13, 0xa8926700, 0xa74b7cb0, 0x265bb58f, 0x9c, 0x0, 0xf8a89356, 0x6b30e19c, 0x96ed63e9, 0x2709, 0x56000000, 0x96f8a893, 0xe9cb31e3, 0x996ed63, 0x27, 0x94450000, 0x39c6e4a8, 0x72cc72df, 0x65bb58fa, 0x9c2, 0xa8936600, 0xf1ce96f8, 0xb1f4e598, 0x1384cb76, 0x0, 0x94a89455, 0x72d2ce7c, 0x7d39663c, 0xe132ddac, 0x56000004, 0x72b0a893, 0xe96f9cce, 0x996ed63, 0x27, 0x92570000, 0xe19ceca8, 0x4cb96b30, 0x138, 0x0, 0xd9535600, 0x7061c139, 0x2d661c22, 0x270997, 0x0, 0x38a89356, 0x2ef5ebc3, 0x972d661c, 0x2709, 0x67000000, 0x76b0a892, 0xb59870ce, 0x9c265c, 0x0, 0x92670000, 0xce96eca8, 0x5cb59870, 0x9c26, 0x0, 0xa8935600, 0xf4e9c338, 0x2d66196e, 0x270997])
def cacheRows_279_leaf_10 (j : Nat) : Nat := unpackF packedNum_136 152 (Nat.sub j 160)
set_option maxRecDepth 10000 in
def packedNum_137 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8ca89267, 0x88e74b76, 0x9c265cb5, 0x0, 0x56000000, 0x9c8ca893, 0x396ef4e9, 0x9972d62, 0x27, 0x92670000, 0xcb76b0a8, 0x5ce598f1, 0x9c26, 0x0, 0xa8927700, 0xe74b76b0, 0x2e72cc78, 0x4e13, 0x0, 0xed609366, 0xb6ad4e96, 0x9cb31e32, 0x1384cb, 0x65000000, 0x9ced6094, 0xa977efda, 0x63c656d5, 0x70997396, 0x93660002, 0x3b5894a8, 0x1e396967, 0x84cb9cb3, 0x13, 0xa8926700, 0x65c176b0, 0x265ce590, 0x9c, 0x0, 0xb0a89277, 0x33a5c176, 0x132e72c8, 0x4e, 0x57000000, 0x9cb0a892, 0xb96ef4e9, 0x1384c, 0x0, 0x93560000, 0xe79cb0a8, 0xde9d2b33, 0x2709972d, 0x0, 0xa8926700, 0x74ce96b0, 0x265cb77a, 0x9c, 0x0, 0xb0a89168, 0xad273b68, 0x2c2, 0x0, 0x67000000, 0x66b0a892, 0x412ce73b, 0x5855a3, 0x0, 0x92670000, 0xce76d0a8, 0xa4e598f1, 0x5855, 0x0, 0xa8936600, 0x31ce7680, 0xb31ce688, 0xb0ab49c])
def cacheRows_279_leaf_11 (j : Nat) : Nat := unpackF packedNum_137 152 (Nat.sub j 176)
set_option maxRecDepth 10000 in
def packedNum_138 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xeca89455, 0x682c589c, 0xc739a20c, 0xc2ad272c, 0x67000002, 0x5880a892, 0xe688273b, 0x5855a4, 0x0, 0x92670000, 0x4e76b0a8, 0xa4e699b3, 0x5855, 0x0, 0x61535600, 0x72e59ced, 0x39a66cc2, 0x161569, 0x0, 0xed609356, 0xc56d5a9c, 0x6939a66c, 0x1615, 0x67000000, 0x58a0a892, 0xe68a273b, 0x5855a4, 0x0, 0x92670000, 0x3f76b0a8, 0xa4e68fe7, 0x5855, 0x0, 0xa8916800, 0x6ace76b0, 0x4e2b5, 0x0, 0x0, 0x54483277, 0x75673b58, 0x2b56a890, 0x4e, 0x67000000, 0x76b0a892, 0x5134e9ce, 0x9c56ad, 0x0, 0x93660000, 0xce8eed60, 0x9ce2b1e9, 0x8ad5aa26, 0x13, 0xa8927700, 0x69ce76b0, 0x56a89a75, 0x4e2b, 0x0, 0xed609267, 0xb1eace8e, 0x9c56ace2, 0x0, 0x67000000, 0x7cb0a892, 0xb58faace, 0x9c56ab, 0x0, 0x92670000, 0x4476b0a8, 0xad559127, 0x9c56, 0x0, 0xa8916800, 0xe74776b0, 0x4e2b1])
def cacheRows_279_leaf_12 (j : Nat) : Nat := unpackF packedNum_138 152 (Nat.sub j 192)
set_option maxRecDepth 10000 in
def packedNum_139 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x54481277, 0x33a3bb58, 0x2b1e3890, 0x4e, 0x66000000, 0x76b0a813, 0x7132a74a, 0xc78e240c, 0x138a, 0x54550000, 0x4e90ed61, 0x4ca94064, 0xe389031c, 0x4e2b1, 0xa8926700, 0xa74a76b0, 0x563c7132, 0x9c, 0x0, 0xb0a89277, 0x53a54776, 0x2b1e3899, 0x4e, 0x77000000, 0x58544862, 0x90d3a3bb, 0x4e2b1e38, 0x0, 0x93760000, 0xbb5eb0a8, 0x6065f3a3, 0x63c71219, 0x9c5, 0xa8636600, 0xa74676b0, 0x24347131, 0x138ac78e, 0x0, 0x54486376, 0xd3a3be58, 0x1219dac7, 0x9c563c7, 0x77000000, 0x76b0a892, 0x98d3a3c6, 0x4e2b1e38, 0x0, 0x93660000, 0xce8eeca8, 0x3465976e, 0x8ac78e26, 0x13, 0xa8936600, 0x344e8eb0, 0x2634677a, 0x138ac78e, 0x0, 0x54589366, 0xc2e3bb58, 0x8e2634e8, 0x138ac7, 0x67000000, 0x7cb0a892, 0xb58fa747, 0x9c563b, 0x0, 0x93560000, 0x5e9cf8a8, 0x63e8eb2f, 0x27158eed, 0x0, 0xa8936600, 0xaf4e8ef8, 0xb1f47597, 0x138ac776])
def cacheRows_279_leaf_13 (j : Nat) : Nat := unpackF packedNum_139 152 (Nat.sub j 208)
set_option maxRecDepth 10000 in
def packedNum_140 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf8a89366, 0x98f1ce8e, 0x76b1f4e5, 0x138ac7, 0x67000000, 0x76b0a892, 0x7597af4e, 0x9c563c, 0x0, 0x92770000, 0x4776b0a8, 0x3acbd7a7, 0x4e2b1e, 0x0, 0xa8927700, 0xa3bf76b0, 0x1e3ac7f3, 0x4e2b, 0x0, 0xb0a89277, 0x78e74776, 0x2b1e72cc, 0x4e, 0x66000000, 0x76b0a843, 0x31212747, 0xc79cb31e, 0x138a, 0x53660000, 0x4e8eed61, 0x1e313830, 0x8ac79cb3, 0x13, 0xa8927700, 0xa3c176b0, 0x1e72c833, 0x4e2b, 0x0, 0xb0a89158, 0x6b1f4e7c, 0x7, 0x0, 0x67000000, 0x58544802, 0xe120273e, 0x76b1f3, 0x0, 0x93560000, 0x4e7cb0b0, 0x4802a00b, 0x1dac7cf8, 0x0, 0xa8936600, 0xa73e5858, 0x24015005, 0xed63e7c, 0x0, 0xb0a89267, 0x2f673e7a, 0x76b1f3e1, 0x0, 0x67000000, 0x78b0a892, 0xe2af273e, 0x76b1f3, 0x0, 0x92570000, 0xe39cf8a8, 0x63e9cb31, 0xed, 0x0, 0xa8435600, 0x42639cf8, 0x39663c62, 0x1dac7d])
def cacheRows_279_leaf_14 (j : Nat) : Nat := unpackF packedNum_140 152 (Nat.sub j 224)
set_option maxRecDepth 10000 in
def packedNum_141 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf8684445, 0x98ca8d9c, 0x598f1890, 0x76b1f4e, 0x56000000, 0xc139f153, 0x3c627063, 0xac7d3966, 0x1d, 0x93560000, 0xe39cf868, 0x663c6546, 0x1dac7d39, 0x0, 0xf0935600, 0x6d63b539, 0x39663c65, 0x1dac7d, 0x0, 0xf8a89366, 0xb6b1da9c, 0x9cb31e32, 0xed63e, 0x56000000, 0x7cd8a893, 0x39cf9b63, 0xac7d3966, 0x1d, 0x93560000, 0x637ce0a8, 0x6639cf9c, 0x1dac7d39, 0x0, 0xa8926700, 0xa73e6cb0, 0xb1f4e7cd, 0x76, 0x0, 0xb0a89366, 0xade73e6e, 0x9cf9b362, 0xed63e, 0x67000000, 0x70b0a892, 0xe7ce273e, 0x76b1f4, 0x0, 0x93660000, 0x3e74b0a8, 0xc382aea7, 0xd63e9cf9, 0xe, 0xa8916800, 0xf1ce76b0, 0x4e598, 0x0, 0x0, 0xb0a84257, 0x62424e76, 0x139663c, 0x0, 0x67000000, 0x76b0a842, 0x312131ce, 0x9cb31e, 0x0, 0x43560000, 0xce76b068, 0x484c6546, 0x272cc78c, 0x0, 0x60435600, 0x6d5a9ced, 0x8c484c65, 0x272cc7])
def cacheRows_279_leaf_15 (j : Nat) : Nat := unpackF packedNum_141 152 (Nat.sub j 240)
set_option maxRecDepth 10000 in
def packedNum_142 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xb0a84366, 0xb6ad4e76, 0xc6242632, 0x139663, 0x57000000, 0x9ced6152, 0x3c627060, 0x13966, 0x0, 0x53560000, 0x6ac13961, 0x4e0c0ef5, 0x272cc78c, 0x0, 0xa8926700, 0x304e76b0, 0xb31e3138, 0x9c, 0x0, 0xed615267, 0x3831e09c, 0x9cb31e31, 0x0, 0x56000000, 0x9ced60d3, 0xc6546e0, 0x2cc78c4e, 0x27, 0xc3560000, 0x60b539da, 0x4e0c656d, 0x272cc78c, 0x0, 0x61536600, 0xb05a9ced, 0x270632b6, 0x139663c6, 0x0, 0xb0689267, 0xa371ce76, 0x9cb31e32, 0x0, 0x57000000, 0x9ced6092, 0x3c656d5a, 0x13966, 0x0, 0x93660000, 0x5a9ced60, 0xd5a1372e, 0x9663c656, 0x13, 0x60936600, 0x6d599ced, 0x56d5a136, 0x139663c6, 0x0, 0xb0a89267, 0xb6ad4e76, 0x9cb31e32, 0x0, 0x67000000, 0x9ced6092, 0x32b6b1da, 0x9cb31e, 0x0, 0x92770000, 0x4e76b0a8, 0x195b58ed, 0x4e598f, 0x0, 0xa8926700, 0x71ce82ec, 0xb31ce590, 0x9c])
def cacheRows_279_leaf_16 (j : Nat) : Nat := unpackF packedNum_142 152 (Nat.sub j 256)
set_option maxRecDepth 10000 in
def packedNum_143 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xb0a89168, 0x90674176, 0x4e5, 0x0, 0x67000000, 0x76b0a892, 0x1130e743, 0x9cb20c, 0x0, 0x92670000, 0x4576b0a8, 0xc12b167, 0x9cb2])
def cacheRows_279_leaf_17 (j : Nat) : Nat := unpackF packedNum_143 152 (Nat.sub j 272)
def cacheRows_279_node_0 (j : Nat) : Nat := Bool.rec (cacheRows_279_leaf_1 j) (cacheRows_279_leaf_0 j) (Nat.blt j 16)
def cacheRows_279_node_1 (j : Nat) : Nat := Bool.rec (cacheRows_279_leaf_3 j) (cacheRows_279_leaf_2 j) (Nat.blt j 48)
def cacheRows_279_node_2 (j : Nat) : Nat := Bool.rec (cacheRows_279_node_1 j) (cacheRows_279_node_0 j) (Nat.blt j 32)
def cacheRows_279_node_3 (j : Nat) : Nat := Bool.rec (cacheRows_279_leaf_5 j) (cacheRows_279_leaf_4 j) (Nat.blt j 80)
def cacheRows_279_node_4 (j : Nat) : Nat := Bool.rec (cacheRows_279_leaf_8 j) (cacheRows_279_leaf_7 j) (Nat.blt j 128)
def cacheRows_279_node_5 (j : Nat) : Nat := Bool.rec (cacheRows_279_node_4 j) (cacheRows_279_leaf_6 j) (Nat.blt j 112)
def cacheRows_279_node_6 (j : Nat) : Nat := Bool.rec (cacheRows_279_node_5 j) (cacheRows_279_node_3 j) (Nat.blt j 96)
def cacheRows_279_node_7 (j : Nat) : Nat := Bool.rec (cacheRows_279_node_6 j) (cacheRows_279_node_2 j) (Nat.blt j 64)
def cacheRows_279_node_8 (j : Nat) : Nat := Bool.rec (cacheRows_279_leaf_10 j) (cacheRows_279_leaf_9 j) (Nat.blt j 160)
def cacheRows_279_node_9 (j : Nat) : Nat := Bool.rec (cacheRows_279_leaf_12 j) (cacheRows_279_leaf_11 j) (Nat.blt j 192)
def cacheRows_279_node_10 (j : Nat) : Nat := Bool.rec (cacheRows_279_node_9 j) (cacheRows_279_node_8 j) (Nat.blt j 176)
def cacheRows_279_node_11 (j : Nat) : Nat := Bool.rec (cacheRows_279_leaf_14 j) (cacheRows_279_leaf_13 j) (Nat.blt j 224)
def cacheRows_279_node_12 (j : Nat) : Nat := Bool.rec (cacheRows_279_leaf_17 j) (cacheRows_279_leaf_16 j) (Nat.blt j 272)
def cacheRows_279_node_13 (j : Nat) : Nat := Bool.rec (cacheRows_279_node_12 j) (cacheRows_279_leaf_15 j) (Nat.blt j 256)
def cacheRows_279_node_14 (j : Nat) : Nat := Bool.rec (cacheRows_279_node_13 j) (cacheRows_279_node_11 j) (Nat.blt j 240)
def cacheRows_279_node_15 (j : Nat) : Nat := Bool.rec (cacheRows_279_node_14 j) (cacheRows_279_node_10 j) (Nat.blt j 208)
def cacheRows_279_node_16 (j : Nat) : Nat := Bool.rec (cacheRows_279_node_15 j) (cacheRows_279_node_7 j) (Nat.blt j 144)
def cacheRows_279 (j : Nat) : Nat := forceW j (fun q => cacheRows_279_node_16 q)
def cacheWord_279 (code j : Nat) : Nat := cacheDict_279 (unpackF code 7 j)
def cacheState_279 (j : Nat) : Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  forceW (cacheRows_279 j) (fun row =>
    forceW (Nat.land row 15) (fun fuel =>
      forceW (Nat.land (Nat.shiftRight row 4) 15) (fun nw =>
        forceW (Nat.land (Nat.shiftRight row 8) 15) (fun nh =>
          forceW (Nat.shiftRight row 12) (fun code =>
            forceCacheWords ((List.range nw).map (cacheWord_279 code)) (fun ws =>
              forceCacheHistory ((List.range nh).map (fun h =>
                (cacheWord_279 code (nw + 3*h), cacheWord_279 code (nw + 3*h+1), cacheWord_279 code (nw + 3*h+2))))
                (fun hist => some (fuel, ws, hist))))))))
set_option maxHeartbeats 0 in
theorem cacheEqBlock_279_0 : treeBlockF 0 16 (fun j => decide (cacheState_279 j = (dagTraceF m_279 s_279 9 f_279) j)) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cacheEqBlock_279_1 : treeBlockF 16 32 (fun j => decide (cacheState_279 j = (dagTraceF m_279 s_279 9 f_279) j)) = true := by decide +kernel
theorem cacheEqJoin_279_1 : ∀ k, 0 ≤ k → k < 32 → (fun j => decide (cacheState_279 j = (dagTraceF m_279 s_279 9 f_279) j)) k = true := block_join (fun _ h1 h2 => treeBlockF_at cacheEqBlock_279_0 h1 h2) (fun _ h1 h2 => treeBlockF_at cacheEqBlock_279_1 h1 h2)
set_option maxHeartbeats 0 in
theorem cacheEqBlock_279_2 : treeBlockF 32 48 (fun j => decide (cacheState_279 j = (dagTraceF m_279 s_279 9 f_279) j)) = true := by decide +kernel
theorem cacheEqJoin_279_2 : ∀ k, 0 ≤ k → k < 48 → (fun j => decide (cacheState_279 j = (dagTraceF m_279 s_279 9 f_279) j)) k = true := block_join cacheEqJoin_279_1 (fun _ h1 h2 => treeBlockF_at cacheEqBlock_279_2 h1 h2)
set_option maxHeartbeats 0 in
theorem cacheEqBlock_279_3 : treeBlockF 48 64 (fun j => decide (cacheState_279 j = (dagTraceF m_279 s_279 9 f_279) j)) = true := by decide +kernel
theorem cacheEqJoin_279_3 : ∀ k, 0 ≤ k → k < 64 → (fun j => decide (cacheState_279 j = (dagTraceF m_279 s_279 9 f_279) j)) k = true := block_join cacheEqJoin_279_2 (fun _ h1 h2 => treeBlockF_at cacheEqBlock_279_3 h1 h2)
set_option maxHeartbeats 0 in
theorem cacheEqBlock_279_4 : treeBlockF 64 80 (fun j => decide (cacheState_279 j = (dagTraceF m_279 s_279 9 f_279) j)) = true := by decide +kernel
theorem cacheEqJoin_279_4 : ∀ k, 0 ≤ k → k < 80 → (fun j => decide (cacheState_279 j = (dagTraceF m_279 s_279 9 f_279) j)) k = true := block_join cacheEqJoin_279_3 (fun _ h1 h2 => treeBlockF_at cacheEqBlock_279_4 h1 h2)
set_option maxHeartbeats 0 in
theorem cacheEqBlock_279_5 : treeBlockF 80 96 (fun j => decide (cacheState_279 j = (dagTraceF m_279 s_279 9 f_279) j)) = true := by decide +kernel
theorem cacheEqJoin_279_5 : ∀ k, 0 ≤ k → k < 96 → (fun j => decide (cacheState_279 j = (dagTraceF m_279 s_279 9 f_279) j)) k = true := block_join cacheEqJoin_279_4 (fun _ h1 h2 => treeBlockF_at cacheEqBlock_279_5 h1 h2)
set_option maxHeartbeats 0 in
theorem cacheEqBlock_279_6 : treeBlockF 96 112 (fun j => decide (cacheState_279 j = (dagTraceF m_279 s_279 9 f_279) j)) = true := by decide +kernel
theorem cacheEqJoin_279_6 : ∀ k, 0 ≤ k → k < 112 → (fun j => decide (cacheState_279 j = (dagTraceF m_279 s_279 9 f_279) j)) k = true := block_join cacheEqJoin_279_5 (fun _ h1 h2 => treeBlockF_at cacheEqBlock_279_6 h1 h2)
set_option maxHeartbeats 0 in
theorem cacheEqBlock_279_7 : treeBlockF 112 128 (fun j => decide (cacheState_279 j = (dagTraceF m_279 s_279 9 f_279) j)) = true := by decide +kernel
theorem cacheEqJoin_279_7 : ∀ k, 0 ≤ k → k < 128 → (fun j => decide (cacheState_279 j = (dagTraceF m_279 s_279 9 f_279) j)) k = true := block_join cacheEqJoin_279_6 (fun _ h1 h2 => treeBlockF_at cacheEqBlock_279_7 h1 h2)
set_option maxHeartbeats 0 in
theorem cacheEqBlock_279_8 : treeBlockF 128 144 (fun j => decide (cacheState_279 j = (dagTraceF m_279 s_279 9 f_279) j)) = true := by decide +kernel
theorem cacheEqJoin_279_8 : ∀ k, 0 ≤ k → k < 144 → (fun j => decide (cacheState_279 j = (dagTraceF m_279 s_279 9 f_279) j)) k = true := block_join cacheEqJoin_279_7 (fun _ h1 h2 => treeBlockF_at cacheEqBlock_279_8 h1 h2)
set_option maxHeartbeats 0 in
theorem cacheEqBlock_279_9 : treeBlockF 144 160 (fun j => decide (cacheState_279 j = (dagTraceF m_279 s_279 9 f_279) j)) = true := by decide +kernel
theorem cacheEqJoin_279_9 : ∀ k, 0 ≤ k → k < 160 → (fun j => decide (cacheState_279 j = (dagTraceF m_279 s_279 9 f_279) j)) k = true := block_join cacheEqJoin_279_8 (fun _ h1 h2 => treeBlockF_at cacheEqBlock_279_9 h1 h2)
set_option maxHeartbeats 0 in
theorem cacheEqBlock_279_10 : treeBlockF 160 176 (fun j => decide (cacheState_279 j = (dagTraceF m_279 s_279 9 f_279) j)) = true := by decide +kernel
theorem cacheEqJoin_279_10 : ∀ k, 0 ≤ k → k < 176 → (fun j => decide (cacheState_279 j = (dagTraceF m_279 s_279 9 f_279) j)) k = true := block_join cacheEqJoin_279_9 (fun _ h1 h2 => treeBlockF_at cacheEqBlock_279_10 h1 h2)
set_option maxHeartbeats 0 in
theorem cacheEqBlock_279_11 : treeBlockF 176 192 (fun j => decide (cacheState_279 j = (dagTraceF m_279 s_279 9 f_279) j)) = true := by decide +kernel
theorem cacheEqJoin_279_11 : ∀ k, 0 ≤ k → k < 192 → (fun j => decide (cacheState_279 j = (dagTraceF m_279 s_279 9 f_279) j)) k = true := block_join cacheEqJoin_279_10 (fun _ h1 h2 => treeBlockF_at cacheEqBlock_279_11 h1 h2)
set_option maxHeartbeats 0 in
theorem cacheEqBlock_279_12 : treeBlockF 192 208 (fun j => decide (cacheState_279 j = (dagTraceF m_279 s_279 9 f_279) j)) = true := by decide +kernel
theorem cacheEqJoin_279_12 : ∀ k, 0 ≤ k → k < 208 → (fun j => decide (cacheState_279 j = (dagTraceF m_279 s_279 9 f_279) j)) k = true := block_join cacheEqJoin_279_11 (fun _ h1 h2 => treeBlockF_at cacheEqBlock_279_12 h1 h2)
set_option maxHeartbeats 0 in
theorem cacheEqBlock_279_13 : treeBlockF 208 224 (fun j => decide (cacheState_279 j = (dagTraceF m_279 s_279 9 f_279) j)) = true := by decide +kernel
theorem cacheEqJoin_279_13 : ∀ k, 0 ≤ k → k < 224 → (fun j => decide (cacheState_279 j = (dagTraceF m_279 s_279 9 f_279) j)) k = true := block_join cacheEqJoin_279_12 (fun _ h1 h2 => treeBlockF_at cacheEqBlock_279_13 h1 h2)
set_option maxHeartbeats 0 in
theorem cacheEqBlock_279_14 : treeBlockF 224 240 (fun j => decide (cacheState_279 j = (dagTraceF m_279 s_279 9 f_279) j)) = true := by decide +kernel
theorem cacheEqJoin_279_14 : ∀ k, 0 ≤ k → k < 240 → (fun j => decide (cacheState_279 j = (dagTraceF m_279 s_279 9 f_279) j)) k = true := block_join cacheEqJoin_279_13 (fun _ h1 h2 => treeBlockF_at cacheEqBlock_279_14 h1 h2)
set_option maxHeartbeats 0 in
theorem cacheEqBlock_279_15 : treeBlockF 240 256 (fun j => decide (cacheState_279 j = (dagTraceF m_279 s_279 9 f_279) j)) = true := by decide +kernel
theorem cacheEqJoin_279_15 : ∀ k, 0 ≤ k → k < 256 → (fun j => decide (cacheState_279 j = (dagTraceF m_279 s_279 9 f_279) j)) k = true := block_join cacheEqJoin_279_14 (fun _ h1 h2 => treeBlockF_at cacheEqBlock_279_15 h1 h2)
set_option maxHeartbeats 0 in
theorem cacheEqBlock_279_16 : treeBlockF 256 272 (fun j => decide (cacheState_279 j = (dagTraceF m_279 s_279 9 f_279) j)) = true := by decide +kernel
theorem cacheEqJoin_279_16 : ∀ k, 0 ≤ k → k < 272 → (fun j => decide (cacheState_279 j = (dagTraceF m_279 s_279 9 f_279) j)) k = true := block_join cacheEqJoin_279_15 (fun _ h1 h2 => treeBlockF_at cacheEqBlock_279_16 h1 h2)
set_option maxHeartbeats 0 in
theorem cacheEqBlock_279_17 : treeBlockF 272 275 (fun j => decide (cacheState_279 j = (dagTraceF m_279 s_279 9 f_279) j)) = true := by decide +kernel
theorem cacheEqJoin_279_17 : ∀ k, 0 ≤ k → k < 275 → (fun j => decide (cacheState_279 j = (dagTraceF m_279 s_279 9 f_279) j)) k = true := block_join cacheEqJoin_279_16 (fun _ h1 h2 => treeBlockF_at cacheEqBlock_279_17 h1 h2)
theorem cacheState_eq_279 (j : Nat) (hj : j < 275) : cacheState_279 j = (dagTraceF m_279 s_279 9 f_279) j := by
  exact of_decide_eq_true (cacheEqJoin_279_17 j (Nat.zero_le j) hj)
def cachedTrace_279 (j : Nat) : Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  forceW j (fun q => if q < 275 then cacheState_279 q else (dagTraceF m_279 s_279 9 f_279) q)
theorem cachedTrace_eq_279 : cachedTrace_279 = (dagTraceF m_279 s_279 9 f_279) := by
  funext j
  unfold cachedTrace_279
  rw [forceW_eq]
  split
  · exact cacheState_eq_279 j (by assumption)
  · rfl
set_option maxHeartbeats 0 in
theorem rc_279 : dagCheckRootsF m_279 g_279 bds_279 (dagRefF 275 cachedTrace_279 l_279 0) s_279 9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_0 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_1 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_2 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_3 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_4 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_5 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_6 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_7 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_8 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_9 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_10 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_11 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_12 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 12 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_13 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 13 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_14 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 14 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_15 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 15 = true := by decide +kernel
theorem nb_279_0 : ∀ k, 0 ≤ k → k < 16 → (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_279_0
  · exact nd_279_1
  · exact nd_279_2
  · exact nd_279_3
  · exact nd_279_4
  · exact nd_279_5
  · exact nd_279_6
  · exact nd_279_7
  · exact nd_279_8
  · exact nd_279_9
  · exact nd_279_10
  · exact nd_279_11
  · exact nd_279_12
  · exact nd_279_13
  · exact nd_279_14
  · exact nd_279_15

set_option maxHeartbeats 0 in
theorem nd_279_16 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 16 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_17 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 17 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_18 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 18 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_19 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 19 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_20 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 20 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_21 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 21 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_22 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_23 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 23 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_24 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 24 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_25 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 25 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_26 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 26 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_27 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 27 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_28 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 28 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_29 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 29 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_30 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 30 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_31 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 31 = true := by decide +kernel
theorem nb_279_1 : ∀ k, 16 ≤ k → k < 32 → (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_279_16
  · exact nd_279_17
  · exact nd_279_18
  · exact nd_279_19
  · exact nd_279_20
  · exact nd_279_21
  · exact nd_279_22
  · exact nd_279_23
  · exact nd_279_24
  · exact nd_279_25
  · exact nd_279_26
  · exact nd_279_27
  · exact nd_279_28
  · exact nd_279_29
  · exact nd_279_30
  · exact nd_279_31

theorem nj_279_1 : ∀ k, 0 ≤ k → k < 32 → (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) k = true := block_join nb_279_0 nb_279_1
set_option maxHeartbeats 0 in
theorem nd_279_32 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_33 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 33 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_34 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 34 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_35 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 35 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_36 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 36 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_37 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 37 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_38 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 38 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_39 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 39 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_40 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 40 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_41 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 41 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_42 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 42 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_43 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 43 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_44 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 44 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_45 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 45 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_46 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 46 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_47 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 47 = true := by decide +kernel
theorem nb_279_2 : ∀ k, 32 ≤ k → k < 48 → (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_279_32
  · exact nd_279_33
  · exact nd_279_34
  · exact nd_279_35
  · exact nd_279_36
  · exact nd_279_37
  · exact nd_279_38
  · exact nd_279_39
  · exact nd_279_40
  · exact nd_279_41
  · exact nd_279_42
  · exact nd_279_43
  · exact nd_279_44
  · exact nd_279_45
  · exact nd_279_46
  · exact nd_279_47

theorem nj_279_2 : ∀ k, 0 ≤ k → k < 48 → (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) k = true := block_join nj_279_1 nb_279_2
set_option maxHeartbeats 0 in
theorem nd_279_48 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 48 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_49 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 49 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_50 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 50 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_51 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 51 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_52 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 52 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_53 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 53 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_54 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 54 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_55 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 55 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_56 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 56 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_57 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 57 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_58 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 58 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_59 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 59 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_60 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 60 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_61 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 61 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_62 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 62 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_63 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 63 = true := by decide +kernel
theorem nb_279_3 : ∀ k, 48 ≤ k → k < 64 → (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_279_48
  · exact nd_279_49
  · exact nd_279_50
  · exact nd_279_51
  · exact nd_279_52
  · exact nd_279_53
  · exact nd_279_54
  · exact nd_279_55
  · exact nd_279_56
  · exact nd_279_57
  · exact nd_279_58
  · exact nd_279_59
  · exact nd_279_60
  · exact nd_279_61
  · exact nd_279_62
  · exact nd_279_63

theorem nj_279_3 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) k = true := block_join nj_279_2 nb_279_3
set_option maxHeartbeats 0 in
theorem nd_279_64 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_65 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 65 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_66 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 66 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_67 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 67 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_68 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 68 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_69 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 69 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_70 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 70 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_71 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 71 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_72 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 72 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_73 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 73 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_74 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 74 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_75 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 75 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_76 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 76 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_77 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 77 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_78 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 78 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_79 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 79 = true := by decide +kernel
theorem nb_279_4 : ∀ k, 64 ≤ k → k < 80 → (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_279_64
  · exact nd_279_65
  · exact nd_279_66
  · exact nd_279_67
  · exact nd_279_68
  · exact nd_279_69
  · exact nd_279_70
  · exact nd_279_71
  · exact nd_279_72
  · exact nd_279_73
  · exact nd_279_74
  · exact nd_279_75
  · exact nd_279_76
  · exact nd_279_77
  · exact nd_279_78
  · exact nd_279_79

theorem nj_279_4 : ∀ k, 0 ≤ k → k < 80 → (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) k = true := block_join nj_279_3 nb_279_4
set_option maxHeartbeats 0 in
theorem nd_279_80 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 80 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_81 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 81 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_82 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 82 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_83 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 83 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_84 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 84 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_85 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 85 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_86 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 86 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_87 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 87 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_88 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 88 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_89 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 89 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_90 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 90 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_91 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 91 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_92 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 92 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_93 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 93 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_94 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 94 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_95 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 95 = true := by decide +kernel
theorem nb_279_5 : ∀ k, 80 ≤ k → k < 96 → (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_279_80
  · exact nd_279_81
  · exact nd_279_82
  · exact nd_279_83
  · exact nd_279_84
  · exact nd_279_85
  · exact nd_279_86
  · exact nd_279_87
  · exact nd_279_88
  · exact nd_279_89
  · exact nd_279_90
  · exact nd_279_91
  · exact nd_279_92
  · exact nd_279_93
  · exact nd_279_94
  · exact nd_279_95

theorem nj_279_5 : ∀ k, 0 ≤ k → k < 96 → (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) k = true := block_join nj_279_4 nb_279_5
set_option maxHeartbeats 0 in
theorem nd_279_96 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 96 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_97 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 97 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_98 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 98 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_99 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 99 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_100 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 100 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_101 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 101 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_102 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 102 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_103 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 103 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_104 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 104 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_105 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 105 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_106 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 106 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_107 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 107 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_108 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 108 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_109 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 109 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_110 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 110 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_111 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 111 = true := by decide +kernel
theorem nb_279_6 : ∀ k, 96 ≤ k → k < 112 → (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_279_96
  · exact nd_279_97
  · exact nd_279_98
  · exact nd_279_99
  · exact nd_279_100
  · exact nd_279_101
  · exact nd_279_102
  · exact nd_279_103
  · exact nd_279_104
  · exact nd_279_105
  · exact nd_279_106
  · exact nd_279_107
  · exact nd_279_108
  · exact nd_279_109
  · exact nd_279_110
  · exact nd_279_111

theorem nj_279_6 : ∀ k, 0 ≤ k → k < 112 → (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) k = true := block_join nj_279_5 nb_279_6
set_option maxHeartbeats 0 in
theorem nd_279_112 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 112 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_113 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 113 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_114 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 114 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_115 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 115 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_116 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 116 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_117 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 117 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_118 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 118 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_119 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 119 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_120 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 120 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_121 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 121 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_122 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 122 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_123 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 123 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_124 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 124 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_125 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 125 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_126 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 126 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_127 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 127 = true := by decide +kernel
theorem nb_279_7 : ∀ k, 112 ≤ k → k < 128 → (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_279_112
  · exact nd_279_113
  · exact nd_279_114
  · exact nd_279_115
  · exact nd_279_116
  · exact nd_279_117
  · exact nd_279_118
  · exact nd_279_119
  · exact nd_279_120
  · exact nd_279_121
  · exact nd_279_122
  · exact nd_279_123
  · exact nd_279_124
  · exact nd_279_125
  · exact nd_279_126
  · exact nd_279_127

theorem nj_279_7 : ∀ k, 0 ≤ k → k < 128 → (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) k = true := block_join nj_279_6 nb_279_7
set_option maxHeartbeats 0 in
theorem nd_279_128 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 128 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_129 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 129 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_130 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 130 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_131 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 131 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_132 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 132 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_133 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 133 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_134 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 134 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_135 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 135 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_136 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 136 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_137 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 137 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_138 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 138 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_139 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 139 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_140 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 140 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_141 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 141 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_142 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 142 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_143 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 143 = true := by decide +kernel
theorem nb_279_8 : ∀ k, 128 ≤ k → k < 144 → (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_279_128
  · exact nd_279_129
  · exact nd_279_130
  · exact nd_279_131
  · exact nd_279_132
  · exact nd_279_133
  · exact nd_279_134
  · exact nd_279_135
  · exact nd_279_136
  · exact nd_279_137
  · exact nd_279_138
  · exact nd_279_139
  · exact nd_279_140
  · exact nd_279_141
  · exact nd_279_142
  · exact nd_279_143

theorem nj_279_8 : ∀ k, 0 ≤ k → k < 144 → (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) k = true := block_join nj_279_7 nb_279_8
set_option maxHeartbeats 0 in
theorem nd_279_144 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 144 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_145 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 145 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_146 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 146 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_147 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 147 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_148 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 148 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_149 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 149 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_150 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 150 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_151 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 151 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_152 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 152 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_153 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 153 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_154 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 154 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_155 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 155 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_156 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 156 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_157 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 157 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_158 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 158 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_159 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 159 = true := by decide +kernel
theorem nb_279_9 : ∀ k, 144 ≤ k → k < 160 → (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_279_144
  · exact nd_279_145
  · exact nd_279_146
  · exact nd_279_147
  · exact nd_279_148
  · exact nd_279_149
  · exact nd_279_150
  · exact nd_279_151
  · exact nd_279_152
  · exact nd_279_153
  · exact nd_279_154
  · exact nd_279_155
  · exact nd_279_156
  · exact nd_279_157
  · exact nd_279_158
  · exact nd_279_159

theorem nj_279_9 : ∀ k, 0 ≤ k → k < 160 → (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) k = true := block_join nj_279_8 nb_279_9
set_option maxHeartbeats 0 in
theorem nd_279_160 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 160 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_161 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 161 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_162 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 162 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_163 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 163 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_164 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 164 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_165 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 165 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_166 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 166 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_167 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 167 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_168 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 168 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_169 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 169 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_170 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 170 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_171 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 171 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_172 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 172 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_173 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 173 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_174 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 174 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_175 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 175 = true := by decide +kernel
theorem nb_279_10 : ∀ k, 160 ≤ k → k < 176 → (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_279_160
  · exact nd_279_161
  · exact nd_279_162
  · exact nd_279_163
  · exact nd_279_164
  · exact nd_279_165
  · exact nd_279_166
  · exact nd_279_167
  · exact nd_279_168
  · exact nd_279_169
  · exact nd_279_170
  · exact nd_279_171
  · exact nd_279_172
  · exact nd_279_173
  · exact nd_279_174
  · exact nd_279_175

theorem nj_279_10 : ∀ k, 0 ≤ k → k < 176 → (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) k = true := block_join nj_279_9 nb_279_10
set_option maxHeartbeats 0 in
theorem nd_279_176 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 176 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_177 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 177 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_178 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 178 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_179 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 179 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_180 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 180 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_181 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 181 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_182 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 182 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_183 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 183 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_184 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 184 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_185 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 185 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_186 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 186 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_187 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 187 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_188 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 188 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_189 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 189 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_190 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 190 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_191 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 191 = true := by decide +kernel
theorem nb_279_11 : ∀ k, 176 ≤ k → k < 192 → (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_279_176
  · exact nd_279_177
  · exact nd_279_178
  · exact nd_279_179
  · exact nd_279_180
  · exact nd_279_181
  · exact nd_279_182
  · exact nd_279_183
  · exact nd_279_184
  · exact nd_279_185
  · exact nd_279_186
  · exact nd_279_187
  · exact nd_279_188
  · exact nd_279_189
  · exact nd_279_190
  · exact nd_279_191

theorem nj_279_11 : ∀ k, 0 ≤ k → k < 192 → (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) k = true := block_join nj_279_10 nb_279_11
set_option maxHeartbeats 0 in
theorem nd_279_192 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 192 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_193 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 193 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_194 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 194 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_195 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 195 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_196 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 196 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_197 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 197 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_198 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 198 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_199 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 199 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_200 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 200 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_201 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 201 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_202 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 202 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_203 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 203 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_204 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 204 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_205 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 205 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_206 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 206 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_207 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 207 = true := by decide +kernel
theorem nb_279_12 : ∀ k, 192 ≤ k → k < 208 → (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_279_192
  · exact nd_279_193
  · exact nd_279_194
  · exact nd_279_195
  · exact nd_279_196
  · exact nd_279_197
  · exact nd_279_198
  · exact nd_279_199
  · exact nd_279_200
  · exact nd_279_201
  · exact nd_279_202
  · exact nd_279_203
  · exact nd_279_204
  · exact nd_279_205
  · exact nd_279_206
  · exact nd_279_207

theorem nj_279_12 : ∀ k, 0 ≤ k → k < 208 → (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) k = true := block_join nj_279_11 nb_279_12
set_option maxHeartbeats 0 in
theorem nd_279_208 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 208 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_209 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 209 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_210 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 210 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_211 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 211 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_212 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 212 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_213 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 213 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_214 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 214 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_215 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 215 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_216 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 216 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_217 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 217 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_218 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 218 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_219 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 219 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_220 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 220 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_221 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 221 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_222 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 222 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_223 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 223 = true := by decide +kernel
theorem nb_279_13 : ∀ k, 208 ≤ k → k < 224 → (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_279_208
  · exact nd_279_209
  · exact nd_279_210
  · exact nd_279_211
  · exact nd_279_212
  · exact nd_279_213
  · exact nd_279_214
  · exact nd_279_215
  · exact nd_279_216
  · exact nd_279_217
  · exact nd_279_218
  · exact nd_279_219
  · exact nd_279_220
  · exact nd_279_221
  · exact nd_279_222
  · exact nd_279_223

theorem nj_279_13 : ∀ k, 0 ≤ k → k < 224 → (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) k = true := block_join nj_279_12 nb_279_13
set_option maxHeartbeats 0 in
theorem nd_279_224 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 224 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_225 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 225 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_226 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 226 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_227 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 227 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_228 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 228 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_229 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 229 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_230 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 230 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_231 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 231 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_232 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 232 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_233 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 233 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_234 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 234 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_235 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 235 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_236 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 236 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_237 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 237 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_238 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 238 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_239 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 239 = true := by decide +kernel
theorem nb_279_14 : ∀ k, 224 ≤ k → k < 240 → (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_279_224
  · exact nd_279_225
  · exact nd_279_226
  · exact nd_279_227
  · exact nd_279_228
  · exact nd_279_229
  · exact nd_279_230
  · exact nd_279_231
  · exact nd_279_232
  · exact nd_279_233
  · exact nd_279_234
  · exact nd_279_235
  · exact nd_279_236
  · exact nd_279_237
  · exact nd_279_238
  · exact nd_279_239

theorem nj_279_14 : ∀ k, 0 ≤ k → k < 240 → (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) k = true := block_join nj_279_13 nb_279_14
set_option maxHeartbeats 0 in
theorem nd_279_240 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 240 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_241 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 241 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_242 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 242 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_243 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 243 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_244 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 244 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_245 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 245 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_246 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 246 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_247 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 247 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_248 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 248 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_249 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 249 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_250 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 250 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_251 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 251 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_252 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 252 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_253 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 253 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_254 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 254 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_255 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 255 = true := by decide +kernel
theorem nb_279_15 : ∀ k, 240 ≤ k → k < 256 → (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_279_240
  · exact nd_279_241
  · exact nd_279_242
  · exact nd_279_243
  · exact nd_279_244
  · exact nd_279_245
  · exact nd_279_246
  · exact nd_279_247
  · exact nd_279_248
  · exact nd_279_249
  · exact nd_279_250
  · exact nd_279_251
  · exact nd_279_252
  · exact nd_279_253
  · exact nd_279_254
  · exact nd_279_255

theorem nj_279_15 : ∀ k, 0 ≤ k → k < 256 → (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) k = true := block_join nj_279_14 nb_279_15
set_option maxHeartbeats 0 in
theorem nd_279_256 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_257 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 257 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_258 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 258 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_259 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 259 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_260 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 260 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_261 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 261 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_262 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 262 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_263 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 263 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_264 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 264 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_265 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 265 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_266 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 266 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_267 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 267 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_268 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 268 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_269 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 269 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_270 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 270 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_271 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 271 = true := by decide +kernel
theorem nb_279_16 : ∀ k, 256 ≤ k → k < 272 → (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_279_256
  · exact nd_279_257
  · exact nd_279_258
  · exact nd_279_259
  · exact nd_279_260
  · exact nd_279_261
  · exact nd_279_262
  · exact nd_279_263
  · exact nd_279_264
  · exact nd_279_265
  · exact nd_279_266
  · exact nd_279_267
  · exact nd_279_268
  · exact nd_279_269
  · exact nd_279_270
  · exact nd_279_271

theorem nj_279_16 : ∀ k, 0 ≤ k → k < 272 → (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) k = true := block_join nj_279_15 nb_279_16
set_option maxHeartbeats 0 in
theorem nd_279_272 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 272 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_273 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 273 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_279_274 : (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) 274 = true := by decide +kernel
theorem nb_279_17 : ∀ k, 272 ≤ k → k < 275 → (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_279_272
  · exact nd_279_273
  · exact nd_279_274

theorem nj_279_17 : ∀ k, 0 ≤ k → k < 275 → (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) k = true := block_join nj_279_16 nb_279_17
theorem nc_279 : ∀ k, 0 ≤ k → k < 275 → (dagCheckNodeF m_279 g_279 bds_279 275 cachedTrace_279 l_279) k = true := nj_279_17
theorem lb_279 : LowerBin m_279 s_279 g_279 10 :=
  lowerDagF (forest := f_279) (links := l_279) (count := 275) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_279 sub_279 gl_279
    (by simpa only [cachedTrace_eq_279] using rc_279)
    (by simpa only [cachedTrace_eq_279] using nc_279)

def m_286 : Nat := 0xffffffffffffffff
def s_286 : List Nat := [0x5555555555555555, 0x3333333333333333, 0xf0f0f0f0f0f0f0f, 0xff00ff00ff00ff, 0xffff0000ffff, 0xffffffff]
def g_286 : Nat := 0xeee3f333e000e00
def bds_286 : List (Nat × List Nat × Nat × Nat) := [(m_279, s_279, 10, g_279)]
theorem kn_286 : KnownBin bds_286 := by
  intro b hb; simp only [bds_286, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_279

theorem sub_286 : ∀ b ∈ bds_286, m_286 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_286, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_286 : ∀ b ∈ bds_286, canon b.1 g_286 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_286, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_286 (_ : Nat) : Nat := 0
def f_286 (j : Nat) : Nat × Nat := forceW (forestCodes_286 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_286_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_286 (j : Nat) : Nat := forceW j (fun q => linkIndex_286_leaf_0 q)
def linkData_286 (_ : Nat) : Nat := 0
def l_286 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_286 linkData_286 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_286 : dagCheckRootsF m_286 g_286 bds_286 (dagRefF 0 (dagTraceF m_286 s_286 10 f_286) l_286 0) s_286 10 = true := by decide +kernel
theorem nc_286 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_286 g_286 bds_286 0 (dagTraceF m_286 s_286 10 f_286) l_286) k = true := by omega
theorem lb_286 : LowerBin m_286 s_286 g_286 11 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_286 sub_286 gl_286 rc_286 nc_286

theorem root_lb : LowerBin fullMask rootStock (canon fullMask 1075866850304200192) 11 := by
  exact lb_286

end PEqualNP.Outside.L_meta_147748_aux

namespace PEqualNP.Outside.L_meta_147748_aux.Rank
open PEqualNP.CircuitLowerBounds

private def run (gs : List Gate) (w : List Bool) := gs.foldl
  (fun a g => a ++ [g.op.eval (g.inputs.map fun i => a.getD i false)]) w

private def tick (w : List Bool) (g : Gate) :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private def code : List Gate → List Bool → List Bool
  | [], _ => []
  | g::gs, w =>
    let a := tick w g
    match g.op with
    | .not => (g.op.eval (g.inputs.map fun i => w.getD i false)) :: code gs a
    | _ => code gs a

private def mark (g : Gate) : Bool := match g.op with | .not => true | _ => false

private theorem code_len (gs : List Gate) (w : List Bool) :
    (code gs w).length = (gs.filter mark).length := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    cases h : g.op <;> simp [code,h,mark,List.filter_cons,ih]

private def ordered (x y : List Bool) :=
  x.length=y.length ∧ ∀ i, x.getD i false=true → y.getD i false=true

private theorem extend_order {x y : List Bool} (w : ordered x y) {a b : Bool}
    (ab : a=true → b=true) : ordered (x++[a]) (y++[b]) := by
  refine ⟨by simp [w.1],?_⟩
  intro i
  by_cases before : i < x.length
  · rw [List.getD_append _ _ _ _ before,List.getD_append _ _ _ _ (w.1 ▸ before)]
    exact w.2 i
  · rw [List.getD_append_right _ _ _ _ (by omega),List.getD_append_right _ _ _ _ (by rw [←w.1]; omega),←w.1]
    cases i-x.length <;> simpa using ab <;> simp

private theorem output_order {gs : List Gate}
    (ops : ∀ g∈gs, g.op = .and ∨ g.op = .or ∨ g.op = .not)
    {x y : List Bool} (w : ordered x y) (same : code gs x=code gs y) :
    ordered (run gs x) (run gs y) := by
  induction gs generalizing x y with
  | nil => exact w
  | cons g gs ih =>
    have rest (a) (ha : a∈gs) := ops a (List.mem_cons_of_mem _ ha)
    change ordered (run gs (tick x g)) (run gs (tick y g))
    have casesG := ops g (List.mem_cons_self ..)
    rcases casesG with h|h|h
    · apply ih rest (extend_order w ?_) (by simpa only [code,tick,h] using same)
      simp only [h,GateOp.eval,List.all_eq_true,List.mem_map,forall_exists_index,and_imp]
      intro all z i hi ei
      subst z
      exact w.2 i (all _ _ hi rfl)
    · apply ih rest (extend_order w ?_) (by simpa only [code,tick,h] using same)
      simp only [h,GateOp.eval,List.any_eq_true,List.mem_map]
      rintro ⟨z,⟨i,hi,rfl⟩,yes⟩
      exact ⟨_,⟨i,hi,rfl⟩,w.2 i yes⟩
    · simp only [code,h,List.cons.injEq] at same
      apply ih rest (extend_order w ?_) same.2
      rw [h]
      exact fun e => same.1.symm.trans e

private theorem input_order {n : Nat} {x y : Fin n → Bool} (xy : ∀ i, x i=true → y i=true) :
    ordered (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp,?_⟩
  intro i
  by_cases hi : i<n
  · simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem,hi] using xy ⟨i,hi⟩
  · rw [List.getD_eq_default _ _ (by simpa using Nat.le_of_not_gt hi),
        List.getD_eq_default _ _ (by simpa using Nat.le_of_not_gt hi)]
    simp

private def driverNumber : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 0 else 2^bs.length) + driverNumber bs

private theorem driver_bound (l : List Bool) : driverNumber l < 2^l.length := by
  induction l with
  | nil => decide
  | cons b bs ih => cases b <;> simp [driverNumber,pow_succ] <;> omega

private theorem driver_injective {a b : List Bool} (len : a.length=b.length)
    (num : driverNumber a=driverNumber b) : a=b := by
  induction a generalizing b with
  | nil => simpa using len.symm
  | cons x xs ih =>
    cases b with
    | nil => simp at len
    | cons y ys =>
      have sz : xs.length=ys.length := by simpa using len
      have h₁ := driver_bound xs
      have h₂ := driver_bound ys
      rw [sz] at h₁
      cases x <;> cases y <;> simp [driverNumber,sz] at num ⊢ <;> first | exact ih sz num | omega

private theorem driver_mono (gs : List Gate) (ops : ∀ g∈gs, g.op=.and ∨ g.op=.or ∨ g.op=.not)
    {a b : List Bool} (ab : ordered a b) :
    driverNumber (code gs a) ≤ driverNumber (code gs b) := by
  induction gs generalizing a b with
  | nil => rfl
  | cons g gs ih =>
    have tailops := fun h (hh : h∈gs) => ops h (by simp [hh])
    have oneops : ∀ u ∈ [g], u.op=.and ∨ u.op=.or ∨ u.op=.not := by
      simpa using ops g (by simp)
    have growth (same : code [g] a=code [g] b) : ordered (tick a g) (tick b g) :=
      output_order oneops ab same
    rcases ops g (by simp) with eq|eq|eq
    · simp only [code,eq]
      exact ih tailops (growth (by simp [code,eq]))
    · simp only [code,eq]
      exact ih tailops (growth (by simp [code,eq]))
    · let out (w : List Bool) := g.op.eval (g.inputs.map fun i => w.getD i false)
      have anti : out b=true → out a=true := by
        cases inp : g.inputs with
        | nil => simp [out,eq,inp,GateOp.eval]
        | cons i more =>
          simp only [out,eq,inp,GateOp.eval,List.map_cons,List.headD_cons,Bool.not_eq_true']
          intro bz
          cases az : a.getD i false
          · rfl
          · have := ab.2 i az
            simp_all
      have len : (code gs (tick a g)).length=(code gs (tick b g)).length := by simp [code_len]
      change driverNumber (code (g::gs) a) ≤ driverNumber (code (g::gs) b)
      simp only [code,eq]
      rw [←eq]
      change driverNumber (out a :: code gs (tick a g)) ≤ driverNumber (out b :: code gs (tick b g))
      by_cases same : out a=out b
      · have next : ordered (tick a g) (tick b g) := extend_order ab (by change out a=true → out b=true; rw [same]; exact id)
        simpa only [driverNumber,same,len,Nat.add_le_add_iff_left] using
          Nat.add_le_add_left (ih tailops next) (if out b then 0 else 2^(code gs (tick b g)).length)
      · have zero : out b=false := by cases hb : out b <;> simp_all
        have one : out a=true := by cases ha : out a <;> simp_all
        have bound := driver_bound (code gs (tick a g))
        rw [len] at bound
        simp only [driverNumber,one,zero,Bool.false_eq_true,if_false,if_true,Nat.zero_add]
        omega

theorem circuit_rank {n : Nat} (C : Circuit) (fan : PEqualNP.MetaComplexity.FanInTwo C) :
    ∃ h : (Fin n → Bool) → Nat, Monotone h ∧ (∀ x, h x < 2^PEqualNP.NotBracket.notCount C) ∧
      ∀ x y, x ≤ y → h x = h y → ∀ w,
        (C.wires (List.ofFn x)).getD w false=true →
        (C.wires (List.ofFn y)).getD w false=true := by
  let raw (x : Fin n → Bool) := List.ofFn x
  let h (x : Fin n → Bool) := driverNumber (code C.gates (raw x))
  have ops (g : Gate) (mem : g ∈ C.gates) := (fan g mem).1
  have order {x y : Fin n → Bool} (xy : x ≤ y) : ordered (raw x) (raw y) := by
    apply input_order
    intro i hi
    have v := xy i
    rw [hi] at v
    exact le_antisymm (by cases y i <;> decide) v
  have size : (C.gates.filter mark).length = PEqualNP.NotBracket.notCount C := by
    unfold PEqualNP.NotBracket.notCount
    congr 1
    apply List.filter_congr
    intro g _
    cases eq : g.op <;> simp [mark,eq]
  refine ⟨h,fun x y xy => driver_mono _ ops (order xy),?_,?_⟩
  · intro x
    simpa only [h,code_len,size] using driver_bound (code C.gates (raw x))
  · intro x y xy eq w
    have same : code C.gates (raw x)=code C.gates (raw y) := driver_injective (by simp [code_len]) eq
    exact (output_order ops (order xy) same).2 w

end PEqualNP.Outside.L_meta_147748_aux.Rank

namespace PEqualNP.Outside.L_meta_147748_aux.Rank
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def inp (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem not_two (C : Circuit) (fan : FanInTwo C)
    (hc : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
      (1075866850304200192 : Nat).testBit (tableIndex x)) :
    2 ≤ PEqualNP.NotBracket.notCount C := by
  obtain ⟨h,hm,hcap,ho⟩ := circuit_rank (n:=6) C fan
  have fall (x y : Fin 6 → Bool) (xy : x≤y)
      (hx : C.eval (List.ofFn x)=true) (hy : C.eval (List.ofFn y)=false) : h x<h y := by
    apply lt_of_le_of_ne (hm xy)
    intro same
    have bad := ho x y xy same C.output hx
    exact Bool.noConfusion (bad.symm.trans hy)
  have v37 : C.eval (List.ofFn (inp 37))=true := (hc _).trans (by decide +kernel)
  have v39 : C.eval (List.ofFn (inp 39))=false := (hc _).trans (by decide +kernel)
  have v55 : C.eval (List.ofFn (inp 55))=true := (hc _).trans (by decide +kernel)
  have v63 : C.eval (List.ofFn (inp 63))=false := (hc _).trans (by decide +kernel)
  have d1 := fall (inp 37) (inp 39) (by decide +kernel) v37 v39
  have middle := hm (show inp 39 ≤ inp 55 by decide +kernel)
  have d2 := fall (inp 55) (inp 63) (by decide +kernel) v55 v63
  have cap := hcap (inp 63)
  by_contra small
  have cases : PEqualNP.NotBracket.notCount C = 0 ∨ PEqualNP.NotBracket.notCount C = 1 := by omega
  rcases cases with z|z <;> simp [z] at cap <;> omega

end PEqualNP.Outside.L_meta_147748_aux.Rank

namespace PEqualNP.Outside.L_meta_147748_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem cost_split_without_attribute (gs : List Gate) :
    binaryCost gs + PEqualNP.NotBracket.notCount ⟨gs, 0⟩ = gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    cases g with
    | mk op ins =>
      cases op <;> simp_all [binaryCost, isBinary, PEqualNP.NotBracket.notCount, List.filter_cons] <;> omega

open PEqualNP.MetaComplexity

theorem floor13 (C : Circuit) (fan : FanInTwo C)
    (hc : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
      (1075866850304200192 : Nat).testBit (tableIndex x)) : 13 ≤ C.size := by
  have binary := binaryCost_from_lowerBin 1075866850304200192 11 root_lb C fan hc
  have neg := PEqualNP.Outside.L_meta_147748_aux.Rank.not_two C fan hc
  have sum := cost_split_without_attribute C.gates
  change binaryCost C.gates + PEqualNP.NotBracket.notCount C = C.size at sum
  omega

end PEqualNP.Outside.L_meta_147748_aux

theorem PEqualNP.Outside.L_meta_147748 : ¬ (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1075866850304200192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  rintro ⟨C, fan, size, hc⟩
  have low := PEqualNP.Outside.L_meta_147748_aux.floor13 C fan hc
  omega
