import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_23144_aux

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

def m_26 : Nat := 0x30003000
def s_26 : List Nat := [0x10001000, 0x3000]
def g_26 : Nat := 0x10002000
def bds_26 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_26 : KnownBin bds_26 := by intro b hb; simp [bds_26] at hb
theorem sub_26 : ∀ b ∈ bds_26, m_26 &&& b.1 = b.1 := by intro b hb; simp [bds_26] at hb
theorem gl_26 : ∀ b ∈ bds_26, canon b.1 g_26 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_26] at hb
def forestCodes_26_leaf_0 (j : Nat) : Nat := unpackF 0x3 3 (Nat.sub j 0)
def forestCodes_26 (j : Nat) : Nat := forceW j (fun q => forestCodes_26_leaf_0 q)
def f_26 (j : Nat) : Nat × Nat := forceW (forestCodes_26 j) (fun code => (Nat.shiftRight code 2, Nat.land code (Nat.sub (Nat.shiftLeft 1 2) 1)))
def linkIndex_26_leaf_0 (j : Nat) : Nat := unpackF 0x9 2 (Nat.sub j 0)
def linkIndex_26 (j : Nat) : Nat := forceW j (fun q => linkIndex_26_leaf_0 q)
def linkData_26_leaf_0 (j : Nat) : Nat := unpackF 0x3 3 (Nat.sub j 0)
def linkData_26 (j : Nat) : Nat := forceW j (fun q => linkData_26_leaf_0 q)
def l_26 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_26 linkData_26 1 2 2 p t))
set_option maxHeartbeats 0 in
theorem rc_26 : dagCheckRootsF m_26 g_26 bds_26 (dagRefF 1 (dagTraceF m_26 s_26 2 f_26) l_26 0) s_26 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_0 : treeBlockF 0 1 (dagCheckNodeF m_26 g_26 bds_26 1 (dagTraceF m_26 s_26 2 f_26) l_26) = true := by decide +kernel
theorem nc_26 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_26 g_26 bds_26 1 (dagTraceF m_26 s_26 2 f_26) l_26) k = true := (fun _ h1 h2 => treeBlockF_at nb_26_0 h1 h2)
theorem lb_26 : LowerBin m_26 s_26 g_26 3 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_26 sub_26 gl_26 rc_26 nc_26

def m_32 : Nat := 0xc000c000
def s_32 : List Nat := [0x40004000, 0xc000]
def g_32 : Nat := 0x40008000
def bds_32 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_32 : KnownBin bds_32 := by intro b hb; simp [bds_32] at hb
theorem sub_32 : ∀ b ∈ bds_32, m_32 &&& b.1 = b.1 := by intro b hb; simp [bds_32] at hb
theorem gl_32 : ∀ b ∈ bds_32, canon b.1 g_32 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_32] at hb
def forestCodes_32_leaf_0 (j : Nat) : Nat := unpackF 0x3 3 (Nat.sub j 0)
def forestCodes_32 (j : Nat) : Nat := forceW j (fun q => forestCodes_32_leaf_0 q)
def f_32 (j : Nat) : Nat × Nat := forceW (forestCodes_32 j) (fun code => (Nat.shiftRight code 2, Nat.land code (Nat.sub (Nat.shiftLeft 1 2) 1)))
def linkIndex_32_leaf_0 (j : Nat) : Nat := unpackF 0x9 2 (Nat.sub j 0)
def linkIndex_32 (j : Nat) : Nat := forceW j (fun q => linkIndex_32_leaf_0 q)
def linkData_32_leaf_0 (j : Nat) : Nat := unpackF 0x3 3 (Nat.sub j 0)
def linkData_32 (j : Nat) : Nat := forceW j (fun q => linkData_32_leaf_0 q)
def l_32 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_32 linkData_32 1 2 2 p t))
set_option maxHeartbeats 0 in
theorem rc_32 : dagCheckRootsF m_32 g_32 bds_32 (dagRefF 1 (dagTraceF m_32 s_32 2 f_32) l_32 0) s_32 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_0 : treeBlockF 0 1 (dagCheckNodeF m_32 g_32 bds_32 1 (dagTraceF m_32 s_32 2 f_32) l_32) = true := by decide +kernel
theorem nc_32 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_32 g_32 bds_32 1 (dagTraceF m_32 s_32 2 f_32) l_32) k = true := (fun _ h1 h2 => treeBlockF_at nb_32_0 h1 h2)
theorem lb_32 : LowerBin m_32 s_32 g_32 3 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_32 sub_32 gl_32 rc_32 nc_32

def m_75 : Nat := 0x3333
def s_75 : List Nat := [0x1111, 0x303, 0x33]
def g_75 : Nat := 0x1103
def bds_75 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_75 : KnownBin bds_75 := by intro b hb; simp [bds_75] at hb
theorem sub_75 : ∀ b ∈ bds_75, m_75 &&& b.1 = b.1 := by intro b hb; simp [bds_75] at hb
theorem gl_75 : ∀ b ∈ bds_75, canon b.1 g_75 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_75] at hb
def forestCodes_75_leaf_0 (j : Nat) : Nat := unpackF 0x7 4 (Nat.sub j 0)
def forestCodes_75 (j : Nat) : Nat := forceW j (fun q => forestCodes_75_leaf_0 q)
def f_75 (j : Nat) : Nat × Nat := forceW (forestCodes_75 j) (fun code => (Nat.shiftRight code 3, Nat.land code (Nat.sub (Nat.shiftLeft 1 3) 1)))
def linkIndex_75_leaf_0 (j : Nat) : Nat := unpackF 0x9 2 (Nat.sub j 0)
def linkIndex_75 (j : Nat) : Nat := forceW j (fun q => linkIndex_75_leaf_0 q)
def linkData_75_leaf_0 (j : Nat) : Nat := unpackF 0x7 4 (Nat.sub j 0)
def linkData_75 (j : Nat) : Nat := forceW j (fun q => linkData_75_leaf_0 q)
def l_75 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_75 linkData_75 1 3 2 p t))
set_option maxHeartbeats 0 in
theorem rc_75 : dagCheckRootsF m_75 g_75 bds_75 (dagRefF 1 (dagTraceF m_75 s_75 2 f_75) l_75 0) s_75 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_75_0 : treeBlockF 0 1 (dagCheckNodeF m_75 g_75 bds_75 1 (dagTraceF m_75 s_75 2 f_75) l_75) = true := by decide +kernel
theorem nc_75 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_75 g_75 bds_75 1 (dagTraceF m_75 s_75 2 f_75) l_75) k = true := (fun _ h1 h2 => treeBlockF_at nb_75_0 h1 h2)
theorem lb_75 : LowerBin m_75 s_75 g_75 3 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_75 sub_75 gl_75 rc_75 nc_75

def m_79 : Nat := 0xf0f0
def s_79 : List Nat := [0x5050, 0x3030, 0xf0]
def g_79 : Nat := 0x50c0
def bds_79 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_79 : KnownBin bds_79 := by intro b hb; simp [bds_79] at hb
theorem sub_79 : ∀ b ∈ bds_79, m_79 &&& b.1 = b.1 := by intro b hb; simp [bds_79] at hb
theorem gl_79 : ∀ b ∈ bds_79, canon b.1 g_79 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_79] at hb
def forestCodes_79_leaf_0 (j : Nat) : Nat := unpackF 0x7 4 (Nat.sub j 0)
def forestCodes_79 (j : Nat) : Nat := forceW j (fun q => forestCodes_79_leaf_0 q)
def f_79 (j : Nat) : Nat × Nat := forceW (forestCodes_79 j) (fun code => (Nat.shiftRight code 3, Nat.land code (Nat.sub (Nat.shiftLeft 1 3) 1)))
def linkIndex_79_leaf_0 (j : Nat) : Nat := unpackF 0x9 2 (Nat.sub j 0)
def linkIndex_79 (j : Nat) : Nat := forceW j (fun q => linkIndex_79_leaf_0 q)
def linkData_79_leaf_0 (j : Nat) : Nat := unpackF 0x7 4 (Nat.sub j 0)
def linkData_79 (j : Nat) : Nat := forceW j (fun q => linkData_79_leaf_0 q)
def l_79 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_79 linkData_79 1 3 2 p t))
set_option maxHeartbeats 0 in
theorem rc_79 : dagCheckRootsF m_79 g_79 bds_79 (dagRefF 1 (dagTraceF m_79 s_79 2 f_79) l_79 0) s_79 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_79_0 : treeBlockF 0 1 (dagCheckNodeF m_79 g_79 bds_79 1 (dagTraceF m_79 s_79 2 f_79) l_79) = true := by decide +kernel
theorem nc_79 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_79 g_79 bds_79 1 (dagTraceF m_79 s_79 2 f_79) l_79) k = true := (fun _ h1 h2 => treeBlockF_at nb_79_0 h1 h2)
theorem lb_79 : LowerBin m_79 s_79 g_79 3 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_79 sub_79 gl_79 rc_79 nc_79

def m_82 : Nat := 0xaa00aa
def s_82 : List Nat := [0x220022, 0xa000a, 0xaa]
def g_82 : Nat := 0x2a0020
def bds_82 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_82 : KnownBin bds_82 := by intro b hb; simp [bds_82] at hb
theorem sub_82 : ∀ b ∈ bds_82, m_82 &&& b.1 = b.1 := by intro b hb; simp [bds_82] at hb
theorem gl_82 : ∀ b ∈ bds_82, canon b.1 g_82 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_82] at hb
def forestCodes_82_leaf_0 (j : Nat) : Nat := unpackF 0x7 4 (Nat.sub j 0)
def forestCodes_82 (j : Nat) : Nat := forceW j (fun q => forestCodes_82_leaf_0 q)
def f_82 (j : Nat) : Nat × Nat := forceW (forestCodes_82 j) (fun code => (Nat.shiftRight code 3, Nat.land code (Nat.sub (Nat.shiftLeft 1 3) 1)))
def linkIndex_82_leaf_0 (j : Nat) : Nat := unpackF 0x9 2 (Nat.sub j 0)
def linkIndex_82 (j : Nat) : Nat := forceW j (fun q => linkIndex_82_leaf_0 q)
def linkData_82_leaf_0 (j : Nat) : Nat := unpackF 0x7 4 (Nat.sub j 0)
def linkData_82 (j : Nat) : Nat := forceW j (fun q => linkData_82_leaf_0 q)
def l_82 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_82 linkData_82 1 3 2 p t))
set_option maxHeartbeats 0 in
theorem rc_82 : dagCheckRootsF m_82 g_82 bds_82 (dagRefF 1 (dagTraceF m_82 s_82 2 f_82) l_82 0) s_82 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_82_0 : treeBlockF 0 1 (dagCheckNodeF m_82 g_82 bds_82 1 (dagTraceF m_82 s_82 2 f_82) l_82) = true := by decide +kernel
theorem nc_82 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_82 g_82 bds_82 1 (dagTraceF m_82 s_82 2 f_82) l_82) k = true := (fun _ h1 h2 => treeBlockF_at nb_82_0 h1 h2)
theorem lb_82 : LowerBin m_82 s_82 g_82 3 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_82 sub_82 gl_82 rc_82 nc_82

def m_91 : Nat := 0x22222222
def s_91 : List Nat := [0x2020202, 0x220022, 0x2222]
def g_91 : Nat := 0x2222220
def bds_91 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_91 : KnownBin bds_91 := by intro b hb; simp [bds_91] at hb
theorem sub_91 : ∀ b ∈ bds_91, m_91 &&& b.1 = b.1 := by intro b hb; simp [bds_91] at hb
theorem gl_91 : ∀ b ∈ bds_91, canon b.1 g_91 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_91] at hb
def forestCodes_91_leaf_0 (j : Nat) : Nat := unpackF 0x7058e09021584275a68108d09e2134083e50f0a1a041b082e24902098007 15 (Nat.sub j 0)
def forestCodes_91_leaf_1 (j : Nat) : Nat := unpackF 0xd051a090297dc18b82814ac293d2340a4714a2292042f 15 (Nat.sub j 16)
def forestCodes_91_node_0 (j : Nat) : Nat := Bool.rec (forestCodes_91_leaf_1 j) (forestCodes_91_leaf_0 j) (Nat.blt j 16)
def forestCodes_91 (j : Nat) : Nat := forceW j (fun q => forestCodes_91_node_0 q)
def f_91 (j : Nat) : Nat × Nat := forceW (forestCodes_91 j) (fun code => (Nat.shiftRight code 10, Nat.land code (Nat.sub (Nat.shiftLeft 1 10) 1)))
def linkIndex_91_leaf_0 (j : Nat) : Nat := unpackF 0xb854a834098cc2611288441e4e1703443801 9 (Nat.sub j 0)
def linkIndex_91_leaf_1 (j : Nat) : Nat := unpackF 0x1f0f874ba1d0d96874191c8642e570 9 (Nat.sub j 16)
def linkIndex_91_node_0 (j : Nat) : Nat := Bool.rec (linkIndex_91_leaf_1 j) (linkIndex_91_leaf_0 j) (Nat.blt j 16)
def linkIndex_91 (j : Nat) : Nat := forceW j (fun q => linkIndex_91_node_0 q)
def linkData_91_leaf_0 (j : Nat) : Nat := unpackF 0x28682040492652fb257549e691c02f6856c09d4119c1f2036305c2098007 15 (Nat.sub j 0)
def linkData_91_leaf_1 (j : Nat) : Nat := unpackF 0x1b0a34126018b829448291a49288a48f0b1c122c205a6894f109a183c 15 (Nat.sub j 16)
def linkData_91_node_0 (j : Nat) : Nat := Bool.rec (linkData_91_leaf_1 j) (linkData_91_leaf_0 j) (Nat.blt j 16)
def linkData_91 (j : Nat) : Nat := forceW j (fun q => linkData_91_node_0 q)
def l_91 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_91 linkData_91 4 10 5 p t))
set_option maxHeartbeats 0 in
theorem rc_91 : dagCheckRootsF m_91 g_91 bds_91 (dagRefF 28 (dagTraceF m_91 s_91 4 f_91) l_91 0) s_91 4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_91_0 : treeBlockF 0 16 (dagCheckNodeF m_91 g_91 bds_91 28 (dagTraceF m_91 s_91 4 f_91) l_91) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_91_1 : treeBlockF 16 28 (dagCheckNodeF m_91 g_91 bds_91 28 (dagTraceF m_91 s_91 4 f_91) l_91) = true := by decide +kernel
theorem nj_91_1 : ∀ k, 0 ≤ k → k < 28 → (dagCheckNodeF m_91 g_91 bds_91 28 (dagTraceF m_91 s_91 4 f_91) l_91) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_91_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_91_1 h1 h2)
theorem nc_91 : ∀ k, 0 ≤ k → k < 28 → (dagCheckNodeF m_91 g_91 bds_91 28 (dagTraceF m_91 s_91 4 f_91) l_91) k = true := nj_91_1
theorem lb_91 : LowerBin m_91 s_91 g_91 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_91 sub_91 gl_91 rc_91 nc_91

def m_92 : Nat := 0x30303030
def s_92 : List Nat := [0x10101010, 0x300030, 0x3030]
def g_92 : Nat := 0x10302030
def bds_92 : List (Nat × List Nat × Nat × Nat) := [(m_26, s_26, 3, g_26)]
theorem kn_92 : KnownBin bds_92 := by
  intro b hb; simp only [bds_92, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_26

theorem sub_92 : ∀ b ∈ bds_92, m_92 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_92, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_92 : ∀ b ∈ bds_92, canon b.1 g_92 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_92, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_92 (_ : Nat) : Nat := 0
def f_92 (j : Nat) : Nat × Nat := forceW (forestCodes_92 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_92_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_92 (j : Nat) : Nat := forceW j (fun q => linkIndex_92_leaf_0 q)
def linkData_92 (_ : Nat) : Nat := 0
def l_92 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_92 linkData_92 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_92 : dagCheckRootsF m_92 g_92 bds_92 (dagRefF 0 (dagTraceF m_92 s_92 3 f_92) l_92 0) s_92 3 = true := by decide +kernel
theorem nc_92 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_92 g_92 bds_92 0 (dagTraceF m_92 s_92 3 f_92) l_92) k = true := by omega
theorem lb_92 : LowerBin m_92 s_92 g_92 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_92 sub_92 gl_92 rc_92 nc_92

def m_93 : Nat := 0x33003300
def s_93 : List Nat := [0x11001100, 0x3000300, 0x3300]
def g_93 : Nat := 0x13002200
def bds_93 : List (Nat × List Nat × Nat × Nat) := [(m_26, s_26, 3, g_26)]
theorem kn_93 : KnownBin bds_93 := by
  intro b hb; simp only [bds_93, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_26

theorem sub_93 : ∀ b ∈ bds_93, m_93 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_93, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_93 : ∀ b ∈ bds_93, canon b.1 g_93 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_93, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_93 (_ : Nat) : Nat := 0
def f_93 (j : Nat) : Nat × Nat := forceW (forestCodes_93 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_93_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_93 (j : Nat) : Nat := forceW j (fun q => linkIndex_93_leaf_0 q)
def linkData_93 (_ : Nat) : Nat := 0
def l_93 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_93 linkData_93 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_93 : dagCheckRootsF m_93 g_93 bds_93 (dagRefF 0 (dagTraceF m_93 s_93 3 f_93) l_93 0) s_93 3 = true := by decide +kernel
theorem nc_93 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_93 g_93 bds_93 0 (dagTraceF m_93 s_93 3 f_93) l_93) k = true := by omega
theorem lb_93 : LowerBin m_93 s_93 g_93 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_93 sub_93 gl_93 rc_93 nc_93

def m_97 : Nat := 0xa0a0a0a0
def s_97 : List Nat := [0x20202020, 0xa000a0, 0xa0a0]
def g_97 : Nat := 0x20a020
def bds_97 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_97 : KnownBin bds_97 := by intro b hb; simp [bds_97] at hb
theorem sub_97 : ∀ b ∈ bds_97, m_97 &&& b.1 = b.1 := by intro b hb; simp [bds_97] at hb
theorem gl_97 : ∀ b ∈ bds_97, canon b.1 g_97 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_97] at hb
def forestCodes_97_leaf_0 (j : Nat) : Nat := unpackF 0x7 4 (Nat.sub j 0)
def forestCodes_97 (j : Nat) : Nat := forceW j (fun q => forestCodes_97_leaf_0 q)
def f_97 (j : Nat) : Nat × Nat := forceW (forestCodes_97 j) (fun code => (Nat.shiftRight code 3, Nat.land code (Nat.sub (Nat.shiftLeft 1 3) 1)))
def linkIndex_97_leaf_0 (j : Nat) : Nat := unpackF 0x9 2 (Nat.sub j 0)
def linkIndex_97 (j : Nat) : Nat := forceW j (fun q => linkIndex_97_leaf_0 q)
def linkData_97_leaf_0 (j : Nat) : Nat := unpackF 0x7 4 (Nat.sub j 0)
def linkData_97 (j : Nat) : Nat := forceW j (fun q => linkData_97_leaf_0 q)
def l_97 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_97 linkData_97 1 3 2 p t))
set_option maxHeartbeats 0 in
theorem rc_97 : dagCheckRootsF m_97 g_97 bds_97 (dagRefF 1 (dagTraceF m_97 s_97 2 f_97) l_97 0) s_97 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_97_0 : treeBlockF 0 1 (dagCheckNodeF m_97 g_97 bds_97 1 (dagTraceF m_97 s_97 2 f_97) l_97) = true := by decide +kernel
theorem nc_97 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_97 g_97 bds_97 1 (dagTraceF m_97 s_97 2 f_97) l_97) k = true := (fun _ h1 h2 => treeBlockF_at nb_97_0 h1 h2)
theorem lb_97 : LowerBin m_97 s_97 g_97 3 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_97 sub_97 gl_97 rc_97 nc_97

def m_100 : Nat := 0xc0c0c0c0
def s_100 : List Nat := [0x40404040, 0xc000c0, 0xc0c0]
def g_100 : Nat := 0x40408000
def bds_100 : List (Nat × List Nat × Nat × Nat) := [(m_32, s_32, 3, g_32)]
theorem kn_100 : KnownBin bds_100 := by
  intro b hb; simp only [bds_100, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_32

theorem sub_100 : ∀ b ∈ bds_100, m_100 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_100, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_100 : ∀ b ∈ bds_100, canon b.1 g_100 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_100, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_100 (_ : Nat) : Nat := 0
def f_100 (j : Nat) : Nat × Nat := forceW (forestCodes_100 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_100_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_100 (j : Nat) : Nat := forceW j (fun q => linkIndex_100_leaf_0 q)
def linkData_100 (_ : Nat) : Nat := 0
def l_100 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_100 linkData_100 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_100 : dagCheckRootsF m_100 g_100 bds_100 (dagRefF 0 (dagTraceF m_100 s_100 3 f_100) l_100 0) s_100 3 = true := by decide +kernel
theorem nc_100 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_100 g_100 bds_100 0 (dagTraceF m_100 s_100 3 f_100) l_100) k = true := by omega
theorem lb_100 : LowerBin m_100 s_100 g_100 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_100 sub_100 gl_100 rc_100 nc_100

def m_101 : Nat := 0xcc00cc00
def s_101 : List Nat := [0x44004400, 0xc000c00, 0xcc00]
def g_101 : Nat := 0x4c008800
def bds_101 : List (Nat × List Nat × Nat × Nat) := [(m_32, s_32, 3, g_32)]
theorem kn_101 : KnownBin bds_101 := by
  intro b hb; simp only [bds_101, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_32

theorem sub_101 : ∀ b ∈ bds_101, m_101 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_101, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_101 : ∀ b ∈ bds_101, canon b.1 g_101 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_101, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_101 (_ : Nat) : Nat := 0
def f_101 (j : Nat) : Nat × Nat := forceW (forestCodes_101 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_101_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_101 (j : Nat) : Nat := forceW j (fun q => linkIndex_101_leaf_0 q)
def linkData_101 (_ : Nat) : Nat := 0
def l_101 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_101 linkData_101 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_101 : dagCheckRootsF m_101 g_101 bds_101 (dagRefF 0 (dagTraceF m_101 s_101 3 f_101) l_101 0) s_101 3 = true := by decide +kernel
theorem nc_101 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_101 g_101 bds_101 0 (dagTraceF m_101 s_101 3 f_101) l_101) k = true := by omega
theorem lb_101 : LowerBin m_101 s_101 g_101 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_101 sub_101 gl_101 rc_101 nc_101

def m_103 : Nat := 0xf000f000
def s_103 : List Nat := [0x50005000, 0x30003000, 0xf000]
def g_103 : Nat := 0x5000a000
def bds_103 : List (Nat × List Nat × Nat × Nat) := [(m_26, s_26, 3, g_26)]
theorem kn_103 : KnownBin bds_103 := by
  intro b hb; simp only [bds_103, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_26

theorem sub_103 : ∀ b ∈ bds_103, m_103 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_103, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_103 : ∀ b ∈ bds_103, canon b.1 g_103 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_103, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_103 (_ : Nat) : Nat := 0
def f_103 (j : Nat) : Nat × Nat := forceW (forestCodes_103 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_103_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_103 (j : Nat) : Nat := forceW j (fun q => linkIndex_103_leaf_0 q)
def linkData_103 (_ : Nat) : Nat := 0
def l_103 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_103 linkData_103 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_103 : dagCheckRootsF m_103 g_103 bds_103 (dagRefF 0 (dagTraceF m_103 s_103 2 f_103) l_103 0) s_103 2 = true := by decide +kernel
theorem nc_103 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_103 g_103 bds_103 0 (dagTraceF m_103 s_103 2 f_103) l_103) k = true := by omega
theorem lb_103 : LowerBin m_103 s_103 g_103 3 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_103 sub_103 gl_103 rc_103 nc_103

def m_113 : Nat := 0x111100001111
def s_113 : List Nat := [0x10100000101, 0x1100000011, 0x1111]
def g_113 : Nat := 0x100001101
def bds_113 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_113 : KnownBin bds_113 := by intro b hb; simp [bds_113] at hb
theorem sub_113 : ∀ b ∈ bds_113, m_113 &&& b.1 = b.1 := by intro b hb; simp [bds_113] at hb
theorem gl_113 : ∀ b ∈ bds_113, canon b.1 g_113 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_113] at hb
def forestCodes_113_leaf_0 (j : Nat) : Nat := unpackF 0x7 4 (Nat.sub j 0)
def forestCodes_113 (j : Nat) : Nat := forceW j (fun q => forestCodes_113_leaf_0 q)
def f_113 (j : Nat) : Nat × Nat := forceW (forestCodes_113 j) (fun code => (Nat.shiftRight code 3, Nat.land code (Nat.sub (Nat.shiftLeft 1 3) 1)))
def linkIndex_113_leaf_0 (j : Nat) : Nat := unpackF 0x9 2 (Nat.sub j 0)
def linkIndex_113 (j : Nat) : Nat := forceW j (fun q => linkIndex_113_leaf_0 q)
def linkData_113_leaf_0 (j : Nat) : Nat := unpackF 0x7 4 (Nat.sub j 0)
def linkData_113 (j : Nat) : Nat := forceW j (fun q => linkData_113_leaf_0 q)
def l_113 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_113 linkData_113 1 3 2 p t))
set_option maxHeartbeats 0 in
theorem rc_113 : dagCheckRootsF m_113 g_113 bds_113 (dagRefF 1 (dagTraceF m_113 s_113 2 f_113) l_113 0) s_113 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_113_0 : treeBlockF 0 1 (dagCheckNodeF m_113 g_113 bds_113 1 (dagTraceF m_113 s_113 2 f_113) l_113) = true := by decide +kernel
theorem nc_113 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_113 g_113 bds_113 1 (dagTraceF m_113 s_113 2 f_113) l_113) k = true := (fun _ h1 h2 => treeBlockF_at nb_113_0 h1 h2)
theorem lb_113 : LowerBin m_113 s_113 g_113 3 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_113 sub_113 gl_113 rc_113 nc_113

def m_119 : Nat := 0x505000005050
def s_119 : List Nat := [0x101000001010, 0x5000000050, 0x5050]
def g_119 : Nat := 0x4000005040
def bds_119 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_119 : KnownBin bds_119 := by intro b hb; simp [bds_119] at hb
theorem sub_119 : ∀ b ∈ bds_119, m_119 &&& b.1 = b.1 := by intro b hb; simp [bds_119] at hb
theorem gl_119 : ∀ b ∈ bds_119, canon b.1 g_119 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_119] at hb
def forestCodes_119_leaf_0 (j : Nat) : Nat := unpackF 0x7 4 (Nat.sub j 0)
def forestCodes_119 (j : Nat) : Nat := forceW j (fun q => forestCodes_119_leaf_0 q)
def f_119 (j : Nat) : Nat × Nat := forceW (forestCodes_119 j) (fun code => (Nat.shiftRight code 3, Nat.land code (Nat.sub (Nat.shiftLeft 1 3) 1)))
def linkIndex_119_leaf_0 (j : Nat) : Nat := unpackF 0x9 2 (Nat.sub j 0)
def linkIndex_119 (j : Nat) : Nat := forceW j (fun q => linkIndex_119_leaf_0 q)
def linkData_119_leaf_0 (j : Nat) : Nat := unpackF 0x7 4 (Nat.sub j 0)
def linkData_119 (j : Nat) : Nat := forceW j (fun q => linkData_119_leaf_0 q)
def l_119 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_119 linkData_119 1 3 2 p t))
set_option maxHeartbeats 0 in
theorem rc_119 : dagCheckRootsF m_119 g_119 bds_119 (dagRefF 1 (dagTraceF m_119 s_119 2 f_119) l_119 0) s_119 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_119_0 : treeBlockF 0 1 (dagCheckNodeF m_119 g_119 bds_119 1 (dagTraceF m_119 s_119 2 f_119) l_119) = true := by decide +kernel
theorem nc_119 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_119 g_119 bds_119 1 (dagTraceF m_119 s_119 2 f_119) l_119) k = true := (fun _ h1 h2 => treeBlockF_at nb_119_0 h1 h2)
theorem lb_119 : LowerBin m_119 s_119 g_119 3 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_119 sub_119 gl_119 rc_119 nc_119

def m_158 : Nat := 0x3000300030003000
def s_158 : List Nat := [0x1000100010001000, 0x300000003000, 0x30003000]
def g_158 : Nat := 0x20001000
def bds_158 : List (Nat × List Nat × Nat × Nat) := [(m_26, s_26, 3, g_26)]
theorem kn_158 : KnownBin bds_158 := by
  intro b hb; simp only [bds_158, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_26

theorem sub_158 : ∀ b ∈ bds_158, m_158 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_158, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_158 : ∀ b ∈ bds_158, canon b.1 g_158 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_158, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_158 (_ : Nat) : Nat := 0
def f_158 (j : Nat) : Nat × Nat := forceW (forestCodes_158 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_158_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_158 (j : Nat) : Nat := forceW j (fun q => linkIndex_158_leaf_0 q)
def linkData_158 (_ : Nat) : Nat := 0
def l_158 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_158 linkData_158 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_158 : dagCheckRootsF m_158 g_158 bds_158 (dagRefF 0 (dagTraceF m_158 s_158 3 f_158) l_158 0) s_158 3 = true := by decide +kernel
theorem nc_158 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_158 g_158 bds_158 0 (dagTraceF m_158 s_158 3 f_158) l_158) k = true := by omega
theorem lb_158 : LowerBin m_158 s_158 g_158 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_158 sub_158 gl_158 rc_158 nc_158

def m_166 : Nat := 0x8080808080808080
def s_166 : List Nat := [0x80008000800080, 0x808000008080, 0x80808080]
def g_166 : Nat := 0x8080800080
def bds_166 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_166 : KnownBin bds_166 := by intro b hb; simp [bds_166] at hb
theorem sub_166 : ∀ b ∈ bds_166, m_166 &&& b.1 = b.1 := by intro b hb; simp [bds_166] at hb
theorem gl_166 : ∀ b ∈ bds_166, canon b.1 g_166 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_166] at hb
def forestCodes_166_leaf_0 (j : Nat) : Nat := unpackF 0x7 4 (Nat.sub j 0)
def forestCodes_166 (j : Nat) : Nat := forceW j (fun q => forestCodes_166_leaf_0 q)
def f_166 (j : Nat) : Nat × Nat := forceW (forestCodes_166 j) (fun code => (Nat.shiftRight code 3, Nat.land code (Nat.sub (Nat.shiftLeft 1 3) 1)))
def linkIndex_166_leaf_0 (j : Nat) : Nat := unpackF 0x9 2 (Nat.sub j 0)
def linkIndex_166 (j : Nat) : Nat := forceW j (fun q => linkIndex_166_leaf_0 q)
def linkData_166_leaf_0 (j : Nat) : Nat := unpackF 0x7 4 (Nat.sub j 0)
def linkData_166 (j : Nat) : Nat := forceW j (fun q => linkData_166_leaf_0 q)
def l_166 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_166 linkData_166 1 3 2 p t))
set_option maxHeartbeats 0 in
theorem rc_166 : dagCheckRootsF m_166 g_166 bds_166 (dagRefF 1 (dagTraceF m_166 s_166 2 f_166) l_166 0) s_166 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_166_0 : treeBlockF 0 1 (dagCheckNodeF m_166 g_166 bds_166 1 (dagTraceF m_166 s_166 2 f_166) l_166) = true := by decide +kernel
theorem nc_166 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_166 g_166 bds_166 1 (dagTraceF m_166 s_166 2 f_166) l_166) k = true := (fun _ h1 h2 => treeBlockF_at nb_166_0 h1 h2)
theorem lb_166 : LowerBin m_166 s_166 g_166 3 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_166 sub_166 gl_166 rc_166 nc_166

def m_174 : Nat := 0xc000c000c000c000
def s_174 : List Nat := [0x4000400040004000, 0xc0000000c000, 0xc000c000]
def g_174 : Nat := 0x80004000
def bds_174 : List (Nat × List Nat × Nat × Nat) := [(m_32, s_32, 3, g_32)]
theorem kn_174 : KnownBin bds_174 := by
  intro b hb; simp only [bds_174, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_32

theorem sub_174 : ∀ b ∈ bds_174, m_174 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_174, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_174 : ∀ b ∈ bds_174, canon b.1 g_174 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_174, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_174 (_ : Nat) : Nat := 0
def f_174 (j : Nat) : Nat × Nat := forceW (forestCodes_174 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_174_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_174 (j : Nat) : Nat := forceW j (fun q => linkIndex_174_leaf_0 q)
def linkData_174 (_ : Nat) : Nat := 0
def l_174 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_174 linkData_174 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_174 : dagCheckRootsF m_174 g_174 bds_174 (dagRefF 0 (dagTraceF m_174 s_174 3 f_174) l_174 0) s_174 3 = true := by decide +kernel
theorem nc_174 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_174 g_174 bds_174 0 (dagTraceF m_174 s_174 3 f_174) l_174) k = true := by omega
theorem lb_174 : LowerBin m_174 s_174 g_174 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_174 sub_174 gl_174 rc_174 nc_174

def m_179 : Nat := 0xffff
def s_179 : List Nat := [0x5555, 0x3333, 0xf0f, 0xff]
def g_179 : Nat := 0x55cf
def bds_179 : List (Nat × List Nat × Nat × Nat) := [(m_75, s_75, 3, g_75)]
theorem kn_179 : KnownBin bds_179 := by
  intro b hb; simp only [bds_179, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_75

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

def m_180 : Nat := 0xff00ff
def s_180 : List Nat := [0x550055, 0x330033, 0xf000f, 0xff]
def g_180 : Nat := 0x7f0030
def bds_180 : List (Nat × List Nat × Nat × Nat) := [(m_82, s_82, 3, g_82)]
theorem kn_180 : KnownBin bds_180 := by
  intro b hb; simp only [bds_180, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_82

theorem sub_180 : ∀ b ∈ bds_180, m_180 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_180, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_180 : ∀ b ∈ bds_180, canon b.1 g_180 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_180, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_180 (_ : Nat) : Nat := 0
def f_180 (j : Nat) : Nat × Nat := forceW (forestCodes_180 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_180_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_180 (j : Nat) : Nat := forceW j (fun q => linkIndex_180_leaf_0 q)
def linkData_180 (_ : Nat) : Nat := 0
def l_180 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_180 linkData_180 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_180 : dagCheckRootsF m_180 g_180 bds_180 (dagRefF 0 (dagTraceF m_180 s_180 3 f_180) l_180 0) s_180 3 = true := by decide +kernel
theorem nc_180 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_180 g_180 bds_180 0 (dagTraceF m_180 s_180 3 f_180) l_180) k = true := by omega
theorem lb_180 : LowerBin m_180 s_180 g_180 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_180 sub_180 gl_180 rc_180 nc_180

def m_182 : Nat := 0x33333333
def s_182 : List Nat := [0x11111111, 0x3030303, 0x330033, 0x3333]
def g_182 : Nat := 0x13332230
def bds_182 : List (Nat × List Nat × Nat × Nat) := [(m_91, s_91, 5, g_91), (m_92, s_92, 4, g_92), (m_93, s_93, 4, g_93), (m_75, s_75, 3, g_75), (m_26, s_26, 3, g_26)]
theorem kn_182 : KnownBin bds_182 := by
  intro b hb; simp only [bds_182, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl
  · exact lb_91
  · exact lb_92
  · exact lb_93
  · exact lb_75
  · exact lb_26

theorem sub_182 : ∀ b ∈ bds_182, m_182 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_182, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_182 : ∀ b ∈ bds_182, canon b.1 g_182 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_182, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def forestCodes_182_leaf_0 (j : Nat) : Nat := unpackF 0x786614d42158427527ca4c87222244186a50b8a1111341868106c20b800f 15 (Nat.sub j 0)
def forestCodes_182_leaf_1 (j : Nat) : Nat := unpackF 0x6234787f50d2a123c3b9a492531e1bc144 15 (Nat.sub j 16)
def forestCodes_182_node_0 (j : Nat) : Nat := Bool.rec (forestCodes_182_leaf_1 j) (forestCodes_182_leaf_0 j) (Nat.blt j 16)
def forestCodes_182 (j : Nat) : Nat := forceW j (fun q => forestCodes_182_node_0 q)
def f_182 (j : Nat) : Nat × Nat := forceW (forestCodes_182 j) (fun code => (Nat.shiftRight code 10, Nat.land code (Nat.sub (Nat.shiftLeft 1 10) 1)))
def linkIndex_182_leaf_0 (j : Nat) : Nat := unpackF 0x4ea613091449b0d06130180a449198c01a01 9 (Nat.sub j 0)
def linkIndex_182_leaf_1 (j : Nat) : Nat := unpackF 0x210fa7c3e1d4e870b49a0c2 9 (Nat.sub j 16)
def linkIndex_182_node_0 (j : Nat) : Nat := Bool.rec (linkIndex_182_leaf_1 j) (linkIndex_182_leaf_0 j) (Nat.blt j 16)
def linkIndex_182 (j : Nat) : Nat := forceW j (fun q => linkIndex_182_node_0 q)
def linkData_182_leaf_0 (j : Nat) : Nat := unpackF 0x526480948122244305c508889a2644386a30d1c9ab42b604e206c20b800f 15 (Nat.sub j 0)
def linkData_182_leaf_1 (j : Nat) : Nat := unpackF 0x583160d2a124d24929900c20a22928b87f40ee21bbc3348326050a922d3e 15 (Nat.sub j 16)
def linkData_182_leaf_2 (j : Nat) : Nat := unpackF 0x6234 15 (Nat.sub j 32)
def linkData_182_node_0 (j : Nat) : Nat := Bool.rec (linkData_182_leaf_2 j) (linkData_182_leaf_1 j) (Nat.blt j 32)
def linkData_182_node_1 (j : Nat) : Nat := Bool.rec (linkData_182_node_0 j) (linkData_182_leaf_0 j) (Nat.blt j 16)
def linkData_182 (j : Nat) : Nat := forceW j (fun q => linkData_182_node_1 q)
def l_182 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_182 linkData_182 3 10 4 p t))
set_option maxHeartbeats 0 in
theorem rc_182 : dagCheckRootsF m_182 g_182 bds_182 (dagRefF 25 (dagTraceF m_182 s_182 6 f_182) l_182 0) s_182 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_182_0 : treeBlockF 0 16 (dagCheckNodeF m_182 g_182 bds_182 25 (dagTraceF m_182 s_182 6 f_182) l_182) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_182_1 : treeBlockF 16 25 (dagCheckNodeF m_182 g_182 bds_182 25 (dagTraceF m_182 s_182 6 f_182) l_182) = true := by decide +kernel
theorem nj_182_1 : ∀ k, 0 ≤ k → k < 25 → (dagCheckNodeF m_182 g_182 bds_182 25 (dagTraceF m_182 s_182 6 f_182) l_182) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_182_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_182_1 h1 h2)
theorem nc_182 : ∀ k, 0 ≤ k → k < 25 → (dagCheckNodeF m_182 g_182 bds_182 25 (dagTraceF m_182 s_182 6 f_182) l_182) k = true := nj_182_1
theorem lb_182 : LowerBin m_182 s_182 g_182 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_182 sub_182 gl_182 rc_182 nc_182

def m_184 : Nat := 0xaaaaaaaa
def s_184 : List Nat := [0x22222222, 0xa0a0a0a, 0xaa00aa, 0xaaaa]
def g_184 : Nat := 0xa2aaa20
def bds_184 : List (Nat × List Nat × Nat × Nat) := [(m_91, s_91, 5, g_91)]
theorem kn_184 : KnownBin bds_184 := by
  intro b hb; simp only [bds_184, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_91

theorem sub_184 : ∀ b ∈ bds_184, m_184 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_184, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_184 : ∀ b ∈ bds_184, canon b.1 g_184 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_184, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_184 (_ : Nat) : Nat := 0
def f_184 (j : Nat) : Nat × Nat := forceW (forestCodes_184 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_184_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_184 (j : Nat) : Nat := forceW j (fun q => linkIndex_184_leaf_0 q)
def linkData_184 (_ : Nat) : Nat := 0
def l_184 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_184 linkData_184 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_184 : dagCheckRootsF m_184 g_184 bds_184 (dagRefF 0 (dagTraceF m_184 s_184 5 f_184) l_184 0) s_184 5 = true := by decide +kernel
theorem nc_184 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_184 g_184 bds_184 0 (dagTraceF m_184 s_184 5 f_184) l_184) k = true := by omega
theorem lb_184 : LowerBin m_184 s_184 g_184 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_184 sub_184 gl_184 rc_184 nc_184

def m_186 : Nat := 0xf0f0f0f0
def s_186 : List Nat := [0x50505050, 0x30303030, 0xf000f0, 0xf0f0]
def g_186 : Nat := 0x5070a030
def bds_186 : List (Nat × List Nat × Nat × Nat) := [(m_92, s_92, 4, g_92), (m_100, s_100, 4, g_100), (m_79, s_79, 3, g_79), (m_97, s_97, 3, g_97), (m_103, s_103, 3, g_103), (m_26, s_26, 3, g_26)]
theorem kn_186 : KnownBin bds_186 := by
  intro b hb; simp only [bds_186, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_92
  · exact lb_100
  · exact lb_79
  · exact lb_97
  · exact lb_103
  · exact lb_26

theorem sub_186 : ∀ b ∈ bds_186, m_186 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_186, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_186 : ∀ b ∈ bds_186, canon b.1 g_186 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_186, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def forestCodes_186_leaf_0 (j : Nat) : Nat := unpackF 0x3d8f 7 (Nat.sub j 0)
def forestCodes_186 (j : Nat) : Nat := forceW j (fun q => forestCodes_186_leaf_0 q)
def f_186 (j : Nat) : Nat × Nat := forceW (forestCodes_186 j) (fun code => (Nat.shiftRight code 6, Nat.land code (Nat.sub (Nat.shiftLeft 1 6) 1)))
def linkIndex_186_leaf_0 (j : Nat) : Nat := unpackF 0x119 3 (Nat.sub j 0)
def linkIndex_186 (j : Nat) : Nat := forceW j (fun q => linkIndex_186_leaf_0 q)
def linkData_186_leaf_0 (j : Nat) : Nat := unpackF 0x3d8f 7 (Nat.sub j 0)
def linkData_186 (j : Nat) : Nat := forceW j (fun q => linkData_186_leaf_0 q)
def l_186 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_186 linkData_186 1 6 2 p t))
set_option maxHeartbeats 0 in
theorem rc_186 : dagCheckRootsF m_186 g_186 bds_186 (dagRefF 2 (dagTraceF m_186 s_186 5 f_186) l_186 0) s_186 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_186_0 : treeBlockF 0 2 (dagCheckNodeF m_186 g_186 bds_186 2 (dagTraceF m_186 s_186 5 f_186) l_186) = true := by decide +kernel
theorem nc_186 : ∀ k, 0 ≤ k → k < 2 → (dagCheckNodeF m_186 g_186 bds_186 2 (dagTraceF m_186 s_186 5 f_186) l_186) k = true := (fun _ h1 h2 => treeBlockF_at nb_186_0 h1 h2)
theorem lb_186 : LowerBin m_186 s_186 g_186 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_186 sub_186 gl_186 rc_186 nc_186

def m_187 : Nat := 0xff00ff00
def s_187 : List Nat := [0x55005500, 0x33003300, 0xf000f00, 0xff00]
def g_187 : Nat := 0x5f00aa00
def bds_187 : List (Nat × List Nat × Nat × Nat) := [(m_93, s_93, 4, g_93)]
theorem kn_187 : KnownBin bds_187 := by
  intro b hb; simp only [bds_187, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_93

theorem sub_187 : ∀ b ∈ bds_187, m_187 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_187, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_187 : ∀ b ∈ bds_187, canon b.1 g_187 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_187, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_187 (_ : Nat) : Nat := 0
def f_187 (j : Nat) : Nat × Nat := forceW (forestCodes_187 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_187_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_187 (j : Nat) : Nat := forceW j (fun q => linkIndex_187_leaf_0 q)
def linkData_187 (_ : Nat) : Nat := 0
def l_187 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_187 linkData_187 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_187 : dagCheckRootsF m_187 g_187 bds_187 (dagRefF 0 (dagTraceF m_187 s_187 3 f_187) l_187 0) s_187 3 = true := by decide +kernel
theorem nc_187 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_187 g_187 bds_187 0 (dagTraceF m_187 s_187 3 f_187) l_187) k = true := by omega
theorem lb_187 : LowerBin m_187 s_187 g_187 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_187 sub_187 gl_187 rc_187 nc_187

def m_192 : Nat := 0x555500005555
def s_192 : List Nat := [0x111100001111, 0x50500000505, 0x5500000055, 0x5555]
def g_192 : Nat := 0x4500005545
def bds_192 : List (Nat × List Nat × Nat × Nat) := [(m_113, s_113, 3, g_113)]
theorem kn_192 : KnownBin bds_192 := by
  intro b hb; simp only [bds_192, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_113

theorem sub_192 : ∀ b ∈ bds_192, m_192 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_192, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_192 : ∀ b ∈ bds_192, canon b.1 g_192 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_192, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_192 (_ : Nat) : Nat := 0
def f_192 (j : Nat) : Nat × Nat := forceW (forestCodes_192 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_192_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_192 (j : Nat) : Nat := forceW j (fun q => linkIndex_192_leaf_0 q)
def linkData_192 (_ : Nat) : Nat := 0
def l_192 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_192 linkData_192 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_192 : dagCheckRootsF m_192 g_192 bds_192 (dagRefF 0 (dagTraceF m_192 s_192 3 f_192) l_192 0) s_192 3 = true := by decide +kernel
theorem nc_192 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_192 g_192 bds_192 0 (dagTraceF m_192 s_192 3 f_192) l_192) k = true := by omega
theorem lb_192 : LowerBin m_192 s_192 g_192 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_192 sub_192 gl_192 rc_192 nc_192

def m_195 : Nat := 0xf0f00000f0f0
def s_195 : List Nat := [0x505000005050, 0x303000003030, 0xf0000000f0, 0xf0f0]
def g_195 : Nat := 0xc0000050c0
def bds_195 : List (Nat × List Nat × Nat × Nat) := [(m_79, s_79, 3, g_79)]
theorem kn_195 : KnownBin bds_195 := by
  intro b hb; simp only [bds_195, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_79

theorem sub_195 : ∀ b ∈ bds_195, m_195 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_195, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_195 : ∀ b ∈ bds_195, canon b.1 g_195 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_195, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_195 (_ : Nat) : Nat := 0
def f_195 (j : Nat) : Nat × Nat := forceW (forestCodes_195 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_195_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_195 (j : Nat) : Nat := forceW j (fun q => linkIndex_195_leaf_0 q)
def linkData_195 (_ : Nat) : Nat := 0
def l_195 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_195 linkData_195 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_195 : dagCheckRootsF m_195 g_195 bds_195 (dagRefF 0 (dagTraceF m_195 s_195 3 f_195) l_195 0) s_195 3 = true := by decide +kernel
theorem nc_195 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_195 g_195 bds_195 0 (dagTraceF m_195 s_195 3 f_195) l_195) k = true := by omega
theorem lb_195 : LowerBin m_195 s_195 g_195 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_195 sub_195 gl_195 rc_195 nc_195

def m_200 : Nat := 0xaa00aa00aa00aa
def s_200 : List Nat := [0x22002200220022, 0xa000a000a000a, 0xaa000000aa, 0xaa00aa]
def g_200 : Nat := 0x8a0080008a
def bds_200 : List (Nat × List Nat × Nat × Nat) := [(m_82, s_82, 3, g_82)]
theorem kn_200 : KnownBin bds_200 := by
  intro b hb; simp only [bds_200, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_82

theorem sub_200 : ∀ b ∈ bds_200, m_200 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_200, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_200 : ∀ b ∈ bds_200, canon b.1 g_200 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_200, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_200 (_ : Nat) : Nat := 0
def f_200 (j : Nat) : Nat × Nat := forceW (forestCodes_200 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_200_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_200 (j : Nat) : Nat := forceW j (fun q => linkIndex_200_leaf_0 q)
def linkData_200 (_ : Nat) : Nat := 0
def l_200 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_200 linkData_200 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_200 : dagCheckRootsF m_200 g_200 bds_200 (dagRefF 0 (dagTraceF m_200 s_200 3 f_200) l_200 0) s_200 3 = true := by decide +kernel
theorem nc_200 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_200 g_200 bds_200 0 (dagTraceF m_200 s_200 3 f_200) l_200) k = true := by omega
theorem lb_200 : LowerBin m_200 s_200 g_200 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_200 sub_200 gl_200 rc_200 nc_200

def m_212 : Nat := 0x2222222222222222
def s_212 : List Nat := [0x202020202020202, 0x22002200220022, 0x222200002222, 0x22222222]
def g_212 : Nat := 0x220000002
def bds_212 : List (Nat × List Nat × Nat × Nat) := [(m_91, s_91, 5, g_91)]
theorem kn_212 : KnownBin bds_212 := by
  intro b hb; simp only [bds_212, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_91

theorem sub_212 : ∀ b ∈ bds_212, m_212 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_212, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_212 : ∀ b ∈ bds_212, canon b.1 g_212 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_212, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_212 (_ : Nat) : Nat := 0
def f_212 (j : Nat) : Nat × Nat := forceW (forestCodes_212 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_212_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_212 (j : Nat) : Nat := forceW j (fun q => linkIndex_212_leaf_0 q)
def linkData_212 (_ : Nat) : Nat := 0
def l_212 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_212 linkData_212 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_212 : dagCheckRootsF m_212 g_212 bds_212 (dagRefF 0 (dagTraceF m_212 s_212 5 f_212) l_212 0) s_212 5 = true := by decide +kernel
theorem nc_212 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_212 g_212 bds_212 0 (dagTraceF m_212 s_212 5 f_212) l_212) k = true := by omega
theorem lb_212 : LowerBin m_212 s_212 g_212 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_212 sub_212 gl_212 rc_212 nc_212

def m_213 : Nat := 0x3030303030303030
def s_213 : List Nat := [0x1010101010101010, 0x30003000300030, 0x303000003030, 0x30303030]
def g_213 : Nat := 0x20001000
def bds_213 : List (Nat × List Nat × Nat × Nat) := [(m_92, s_92, 4, g_92)]
theorem kn_213 : KnownBin bds_213 := by
  intro b hb; simp only [bds_213, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_92

theorem sub_213 : ∀ b ∈ bds_213, m_213 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_213, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_213 : ∀ b ∈ bds_213, canon b.1 g_213 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_213, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_213 (_ : Nat) : Nat := 0
def f_213 (j : Nat) : Nat × Nat := forceW (forestCodes_213 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_213_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_213 (j : Nat) : Nat := forceW j (fun q => linkIndex_213_leaf_0 q)
def linkData_213 (_ : Nat) : Nat := 0
def l_213 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_213 linkData_213 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_213 : dagCheckRootsF m_213 g_213 bds_213 (dagRefF 0 (dagTraceF m_213 s_213 4 f_213) l_213 0) s_213 4 = true := by decide +kernel
theorem nc_213 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_213 g_213 bds_213 0 (dagTraceF m_213 s_213 4 f_213) l_213) k = true := by omega
theorem lb_213 : LowerBin m_213 s_213 g_213 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_213 sub_213 gl_213 rc_213 nc_213

def m_214 : Nat := 0x3300330033003300
def s_214 : List Nat := [0x1100110011001100, 0x300030003000300, 0x330000003300, 0x33003300]
def g_214 : Nat := 0x20001100
def bds_214 : List (Nat × List Nat × Nat × Nat) := [(m_93, s_93, 4, g_93)]
theorem kn_214 : KnownBin bds_214 := by
  intro b hb; simp only [bds_214, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_93

theorem sub_214 : ∀ b ∈ bds_214, m_214 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_214, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_214 : ∀ b ∈ bds_214, canon b.1 g_214 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_214, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_214 (_ : Nat) : Nat := 0
def f_214 (j : Nat) : Nat × Nat := forceW (forestCodes_214 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_214_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_214 (j : Nat) : Nat := forceW j (fun q => linkIndex_214_leaf_0 q)
def linkData_214 (_ : Nat) : Nat := 0
def l_214 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_214 linkData_214 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_214 : dagCheckRootsF m_214 g_214 bds_214 (dagRefF 0 (dagTraceF m_214 s_214 4 f_214) l_214 0) s_214 4 = true := by decide +kernel
theorem nc_214 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_214 g_214 bds_214 0 (dagTraceF m_214 s_214 4 f_214) l_214) k = true := by omega
theorem lb_214 : LowerBin m_214 s_214 g_214 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_214 sub_214 gl_214 rc_214 nc_214

def m_218 : Nat := 0x5050505050505050
def s_218 : List Nat := [0x1010101010101010, 0x50005000500050, 0x505000005050, 0x50505050]
def g_218 : Nat := 0x4000005040
def bds_218 : List (Nat × List Nat × Nat × Nat) := [(m_119, s_119, 3, g_119)]
theorem kn_218 : KnownBin bds_218 := by
  intro b hb; simp only [bds_218, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_119

theorem sub_218 : ∀ b ∈ bds_218, m_218 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_218, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_218 : ∀ b ∈ bds_218, canon b.1 g_218 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_218, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_218 (_ : Nat) : Nat := 0
def f_218 (j : Nat) : Nat × Nat := forceW (forestCodes_218 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_218_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_218 (j : Nat) : Nat := forceW j (fun q => linkIndex_218_leaf_0 q)
def linkData_218 (_ : Nat) : Nat := 0
def l_218 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_218 linkData_218 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_218 : dagCheckRootsF m_218 g_218 bds_218 (dagRefF 0 (dagTraceF m_218 s_218 3 f_218) l_218 0) s_218 3 = true := by decide +kernel
theorem nc_218 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_218 g_218 bds_218 0 (dagTraceF m_218 s_218 3 f_218) l_218) k = true := by omega
theorem lb_218 : LowerBin m_218 s_218 g_218 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_218 sub_218 gl_218 rc_218 nc_218

def m_222 : Nat := 0xa0a0a0a0a0a0a0a0
def s_222 : List Nat := [0x2020202020202020, 0xa000a000a000a0, 0xa0a00000a0a0, 0xa0a0a0a0]
def g_222 : Nat := 0x80a0800080
def bds_222 : List (Nat × List Nat × Nat × Nat) := [(m_97, s_97, 3, g_97), (m_166, s_166, 3, g_166)]
theorem kn_222 : KnownBin bds_222 := by
  intro b hb; simp only [bds_222, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_97
  · exact lb_166

theorem sub_222 : ∀ b ∈ bds_222, m_222 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_222, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_222 : ∀ b ∈ bds_222, canon b.1 g_222 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_222, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def forestCodes_222_leaf_0 (j : Nat) : Nat := unpackF 0x18e60d00f 11 (Nat.sub j 0)
def forestCodes_222 (j : Nat) : Nat := forceW j (fun q => forestCodes_222_leaf_0 q)
def f_222 (j : Nat) : Nat × Nat := forceW (forestCodes_222 j) (fun code => (Nat.shiftRight code 10, Nat.land code (Nat.sub (Nat.shiftLeft 1 10) 1)))
def linkIndex_222_leaf_0 (j : Nat) : Nat := unpackF 0xcc61 4 (Nat.sub j 0)
def linkIndex_222 (j : Nat) : Nat := forceW j (fun q => linkIndex_222_leaf_0 q)
def linkData_222_leaf_0 (j : Nat) : Nat := unpackF 0xa3941a00f 12 (Nat.sub j 0)
def linkData_222 (j : Nat) : Nat := forceW j (fun q => linkData_222_leaf_0 q)
def l_222 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_222 linkData_222 2 10 3 p t))
set_option maxHeartbeats 0 in
theorem rc_222 : dagCheckRootsF m_222 g_222 bds_222 (dagRefF 3 (dagTraceF m_222 s_222 4 f_222) l_222 0) s_222 4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_222_0 : treeBlockF 0 3 (dagCheckNodeF m_222 g_222 bds_222 3 (dagTraceF m_222 s_222 4 f_222) l_222) = true := by decide +kernel
theorem nc_222 : ∀ k, 0 ≤ k → k < 3 → (dagCheckNodeF m_222 g_222 bds_222 3 (dagTraceF m_222 s_222 4 f_222) l_222) k = true := (fun _ h1 h2 => treeBlockF_at nb_222_0 h1 h2)
theorem lb_222 : LowerBin m_222 s_222 g_222 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_222 sub_222 gl_222 rc_222 nc_222

def m_226 : Nat := 0xc0c0c0c0c0c0c0c0
def s_226 : List Nat := [0x4040404040404040, 0xc000c000c000c0, 0xc0c00000c0c0, 0xc0c0c0c0]
def g_226 : Nat := 0xc0808040c0
def bds_226 : List (Nat × List Nat × Nat × Nat) := [(m_100, s_100, 4, g_100), (m_174, s_174, 4, g_174), (m_166, s_166, 3, g_166)]
theorem kn_226 : KnownBin bds_226 := by
  intro b hb; simp only [bds_226, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_100
  · exact lb_174
  · exact lb_166

theorem sub_226 : ∀ b ∈ bds_226, m_226 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_226, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_226 : ∀ b ∈ bds_226, canon b.1 g_226 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_226, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def forestCodes_226_leaf_0 (j : Nat) : Nat := unpackF 0x283053b72614dca5200f 13 (Nat.sub j 0)
def forestCodes_226 (j : Nat) : Nat := forceW j (fun q => forestCodes_226_leaf_0 q)
def f_226 (j : Nat) : Nat × Nat := forceW (forestCodes_226 j) (fun code => (Nat.shiftRight code 10, Nat.land code (Nat.sub (Nat.shiftLeft 1 10) 1)))
def linkIndex_226_leaf_0 (j : Nat) : Nat := unpackF 0x62b48c0e1 5 (Nat.sub j 0)
def linkIndex_226 (j : Nat) : Nat := forceW j (fun q => linkIndex_226_leaf_0 q)
def linkData_226_leaf_0 (j : Nat) : Nat := unpackF 0x2830e4c89da4dca5200f 13 (Nat.sub j 0)
def linkData_226 (j : Nat) : Nat := forceW j (fun q => linkData_226_leaf_0 q)
def l_226 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_226 linkData_226 2 10 3 p t))
set_option maxHeartbeats 0 in
theorem rc_226 : dagCheckRootsF m_226 g_226 bds_226 (dagRefF 6 (dagTraceF m_226 s_226 5 f_226) l_226 0) s_226 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_226_0 : treeBlockF 0 6 (dagCheckNodeF m_226 g_226 bds_226 6 (dagTraceF m_226 s_226 5 f_226) l_226) = true := by decide +kernel
theorem nc_226 : ∀ k, 0 ≤ k → k < 6 → (dagCheckNodeF m_226 g_226 bds_226 6 (dagTraceF m_226 s_226 5 f_226) l_226) k = true := (fun _ h1 h2 => treeBlockF_at nb_226_0 h1 h2)
theorem lb_226 : LowerBin m_226 s_226 g_226 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_226 sub_226 gl_226 rc_226 nc_226

def m_227 : Nat := 0xcc00cc00cc00cc00
def s_227 : List Nat := [0x4400440044004400, 0xc000c000c000c00, 0xcc000000cc00, 0xcc00cc00]
def g_227 : Nat := 0x80004400
def bds_227 : List (Nat × List Nat × Nat × Nat) := [(m_101, s_101, 4, g_101)]
theorem kn_227 : KnownBin bds_227 := by
  intro b hb; simp only [bds_227, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_101

theorem sub_227 : ∀ b ∈ bds_227, m_227 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_227, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_227 : ∀ b ∈ bds_227, canon b.1 g_227 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_227, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_227 (_ : Nat) : Nat := 0
def f_227 (j : Nat) : Nat × Nat := forceW (forestCodes_227 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_227_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_227 (j : Nat) : Nat := forceW j (fun q => linkIndex_227_leaf_0 q)
def linkData_227 (_ : Nat) : Nat := 0
def l_227 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_227 linkData_227 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_227 : dagCheckRootsF m_227 g_227 bds_227 (dagRefF 0 (dagTraceF m_227 s_227 4 f_227) l_227 0) s_227 4 = true := by decide +kernel
theorem nc_227 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_227 g_227 bds_227 0 (dagTraceF m_227 s_227 4 f_227) l_227) k = true := by omega
theorem lb_227 : LowerBin m_227 s_227 g_227 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_227 sub_227 gl_227 rc_227 nc_227

def m_230 : Nat := 0xf000f000f000f000
def s_230 : List Nat := [0x5000500050005000, 0x3000300030003000, 0xf0000000f000, 0xf000f000]
def g_230 : Nat := 0xa0005000
def bds_230 : List (Nat × List Nat × Nat × Nat) := [(m_158, s_158, 4, g_158)]
theorem kn_230 : KnownBin bds_230 := by
  intro b hb; simp only [bds_230, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_158

theorem sub_230 : ∀ b ∈ bds_230, m_230 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_230, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_230 : ∀ b ∈ bds_230, canon b.1 g_230 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_230, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_230 (_ : Nat) : Nat := 0
def f_230 (j : Nat) : Nat × Nat := forceW (forestCodes_230 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_230_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_230 (j : Nat) : Nat := forceW j (fun q => linkIndex_230_leaf_0 q)
def linkData_230 (_ : Nat) : Nat := 0
def l_230 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_230 linkData_230 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_230 : dagCheckRootsF m_230 g_230 bds_230 (dagRefF 0 (dagTraceF m_230 s_230 3 f_230) l_230 0) s_230 3 = true := by decide +kernel
theorem nc_230 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_230 g_230 bds_230 0 (dagTraceF m_230 s_230 3 f_230) l_230) k = true := by omega
theorem lb_230 : LowerBin m_230 s_230 g_230 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_230 sub_230 gl_230 rc_230 nc_230

def m_234 : Nat := 0xffffffff
def s_234 : List Nat := [0x55555555, 0x33333333, 0xf0f0f0f, 0xff00ff, 0xffff]
def g_234 : Nat := 0x5f7faa30
def bds_234 : List (Nat × List Nat × Nat × Nat) := [(m_182, s_182, 7, g_182)]
theorem kn_234 : KnownBin bds_234 := by
  intro b hb; simp only [bds_234, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_182

theorem sub_234 : ∀ b ∈ bds_234, m_234 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_234, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_234 : ∀ b ∈ bds_234, canon b.1 g_234 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_234, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_234 (_ : Nat) : Nat := 0
def f_234 (j : Nat) : Nat × Nat := forceW (forestCodes_234 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_234_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_234 (j : Nat) : Nat := forceW j (fun q => linkIndex_234_leaf_0 q)
def linkData_234 (_ : Nat) : Nat := 0
def l_234 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_234 linkData_234 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_234 : dagCheckRootsF m_234 g_234 bds_234 (dagRefF 0 (dagTraceF m_234 s_234 7 f_234) l_234 0) s_234 7 = true := by decide +kernel
theorem nc_234 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_234 g_234 bds_234 0 (dagTraceF m_234 s_234 7 f_234) l_234) k = true := by omega
theorem lb_234 : LowerBin m_234 s_234 g_234 8 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_234 sub_234 gl_234 rc_234 nc_234

def m_235 : Nat := 0xffff0000ffff
def s_235 : List Nat := [0x555500005555, 0x333300003333, 0xf0f00000f0f, 0xff000000ff, 0xffff]
def g_235 : Nat := 0xcf000055cf
def bds_235 : List (Nat × List Nat × Nat × Nat) := [(m_179, s_179, 4, g_179)]
theorem kn_235 : KnownBin bds_235 := by
  intro b hb; simp only [bds_235, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_179

theorem sub_235 : ∀ b ∈ bds_235, m_235 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_235, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_235 : ∀ b ∈ bds_235, canon b.1 g_235 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_235, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_235 (_ : Nat) : Nat := 0
def f_235 (j : Nat) : Nat × Nat := forceW (forestCodes_235 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_235_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_235 (j : Nat) : Nat := forceW j (fun q => linkIndex_235_leaf_0 q)
def linkData_235 (_ : Nat) : Nat := 0
def l_235 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_235 linkData_235 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_235 : dagCheckRootsF m_235 g_235 bds_235 (dagRefF 0 (dagTraceF m_235 s_235 4 f_235) l_235 0) s_235 4 = true := by decide +kernel
theorem nc_235 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_235 g_235 bds_235 0 (dagTraceF m_235 s_235 4 f_235) l_235) k = true := by omega
theorem lb_235 : LowerBin m_235 s_235 g_235 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_235 sub_235 gl_235 rc_235 nc_235

def m_236 : Nat := 0xff00ff00ff00ff
def s_236 : List Nat := [0x55005500550055, 0x33003300330033, 0xf000f000f000f, 0xff000000ff, 0xff00ff]
def g_236 : Nat := 0xcf008000cf
def bds_236 : List (Nat × List Nat × Nat × Nat) := [(m_180, s_180, 4, g_180)]
theorem kn_236 : KnownBin bds_236 := by
  intro b hb; simp only [bds_236, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_180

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
theorem rc_236 : dagCheckRootsF m_236 g_236 bds_236 (dagRefF 0 (dagTraceF m_236 s_236 4 f_236) l_236 0) s_236 4 = true := by decide +kernel
theorem nc_236 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_236 g_236 bds_236 0 (dagTraceF m_236 s_236 4 f_236) l_236) k = true := by omega
theorem lb_236 : LowerBin m_236 s_236 g_236 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_236 sub_236 gl_236 rc_236 nc_236

def m_238 : Nat := 0x3333333333333333
def s_238 : List Nat := [0x1111111111111111, 0x303030303030303, 0x33003300330033, 0x333300003333, 0x33333333]
def g_238 : Nat := 0x320001103
def bds_238 : List (Nat × List Nat × Nat × Nat) := [(m_182, s_182, 7, g_182)]
theorem kn_238 : KnownBin bds_238 := by
  intro b hb; simp only [bds_238, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_182

theorem sub_238 : ∀ b ∈ bds_238, m_238 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_238, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_238 : ∀ b ∈ bds_238, canon b.1 g_238 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_238, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_238 (_ : Nat) : Nat := 0
def f_238 (j : Nat) : Nat × Nat := forceW (forestCodes_238 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_238_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_238 (j : Nat) : Nat := forceW j (fun q => linkIndex_238_leaf_0 q)
def linkData_238 (_ : Nat) : Nat := 0
def l_238 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_238 linkData_238 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_238 : dagCheckRootsF m_238 g_238 bds_238 (dagRefF 0 (dagTraceF m_238 s_238 7 f_238) l_238 0) s_238 7 = true := by decide +kernel
theorem nc_238 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_238 g_238 bds_238 0 (dagTraceF m_238 s_238 7 f_238) l_238) k = true := by omega
theorem lb_238 : LowerBin m_238 s_238 g_238 8 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_238 sub_238 gl_238 rc_238 nc_238

def m_239 : Nat := 0x5555555555555555
def s_239 : List Nat := [0x1111111111111111, 0x505050505050505, 0x55005500550055, 0x555500005555, 0x55555555]
def g_239 : Nat := 0x4500005545
def bds_239 : List (Nat × List Nat × Nat × Nat) := [(m_192, s_192, 4, g_192)]
theorem kn_239 : KnownBin bds_239 := by
  intro b hb; simp only [bds_239, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_192

theorem sub_239 : ∀ b ∈ bds_239, m_239 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_239, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_239 : ∀ b ∈ bds_239, canon b.1 g_239 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_239, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_239 (_ : Nat) : Nat := 0
def f_239 (j : Nat) : Nat × Nat := forceW (forestCodes_239 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_239_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_239 (j : Nat) : Nat := forceW j (fun q => linkIndex_239_leaf_0 q)
def linkData_239 (_ : Nat) : Nat := 0
def l_239 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_239 linkData_239 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_239 : dagCheckRootsF m_239 g_239 bds_239 (dagRefF 0 (dagTraceF m_239 s_239 4 f_239) l_239 0) s_239 4 = true := by decide +kernel
theorem nc_239 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_239 g_239 bds_239 0 (dagTraceF m_239 s_239 4 f_239) l_239) k = true := by omega
theorem lb_239 : LowerBin m_239 s_239 g_239 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_239 sub_239 gl_239 rc_239 nc_239

def m_240 : Nat := 0xaaaaaaaaaaaaaaaa
def s_240 : List Nat := [0x2222222222222222, 0xa0a0a0a0a0a0a0a, 0xaa00aa00aa00aa, 0xaaaa0000aaaa, 0xaaaaaaaa]
def g_240 : Nat := 0x8aa080008a
def bds_240 : List (Nat × List Nat × Nat × Nat) := [(m_184, s_184, 6, g_184)]
theorem kn_240 : KnownBin bds_240 := by
  intro b hb; simp only [bds_240, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_184

theorem sub_240 : ∀ b ∈ bds_240, m_240 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_240, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_240 : ∀ b ∈ bds_240, canon b.1 g_240 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_240, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_240 (_ : Nat) : Nat := 0
def f_240 (j : Nat) : Nat × Nat := forceW (forestCodes_240 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_240_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_240 (j : Nat) : Nat := forceW j (fun q => linkIndex_240_leaf_0 q)
def linkData_240 (_ : Nat) : Nat := 0
def l_240 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_240 linkData_240 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_240 : dagCheckRootsF m_240 g_240 bds_240 (dagRefF 0 (dagTraceF m_240 s_240 6 f_240) l_240 0) s_240 6 = true := by decide +kernel
theorem nc_240 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_240 g_240 bds_240 0 (dagTraceF m_240 s_240 6 f_240) l_240) k = true := by omega
theorem lb_240 : LowerBin m_240 s_240 g_240 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_240 sub_240 gl_240 rc_240 nc_240

def m_241 : Nat := 0xcccccccccccccccc
def s_241 : List Nat := [0x4444444444444444, 0xc0c0c0c0c0c0c0c, 0xcc00cc00cc00cc, 0xcccc0000cccc, 0xcccccccc]
def g_241 : Nat := 0xcc808044cc
def bds_241 : List (Nat × List Nat × Nat × Nat) := [(m_226, s_226, 6, g_226)]
theorem kn_241 : KnownBin bds_241 := by
  intro b hb; simp only [bds_241, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_226

theorem sub_241 : ∀ b ∈ bds_241, m_241 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_241, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_241 : ∀ b ∈ bds_241, canon b.1 g_241 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_241, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_241 (_ : Nat) : Nat := 0
def f_241 (j : Nat) : Nat × Nat := forceW (forestCodes_241 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_241_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_241 (j : Nat) : Nat := forceW j (fun q => linkIndex_241_leaf_0 q)
def linkData_241 (_ : Nat) : Nat := 0
def l_241 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_241 linkData_241 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_241 : dagCheckRootsF m_241 g_241 bds_241 (dagRefF 0 (dagTraceF m_241 s_241 6 f_241) l_241 0) s_241 6 = true := by decide +kernel
theorem nc_241 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_241 g_241 bds_241 0 (dagTraceF m_241 s_241 6 f_241) l_241) k = true := by omega
theorem lb_241 : LowerBin m_241 s_241 g_241 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_241 sub_241 gl_241 rc_241 nc_241

def m_242 : Nat := 0xf0f0f0f0f0f0f0f0
def s_242 : List Nat := [0x5050505050505050, 0x3030303030303030, 0xf000f000f000f0, 0xf0f00000f0f0, 0xf0f0f0f0]
def g_242 : Nat := 0xc0a08050c0
def bds_242 : List (Nat × List Nat × Nat × Nat) := [(m_186, s_186, 6, g_186), (m_226, s_226, 6, g_226), (m_213, s_213, 5, g_213), (m_222, s_222, 5, g_222), (m_195, s_195, 4, g_195), (m_218, s_218, 4, g_218), (m_230, s_230, 4, g_230), (m_158, s_158, 4, g_158), (m_119, s_119, 3, g_119)]
theorem kn_242 : KnownBin bds_242 := by
  intro b hb; simp only [bds_242, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_186
  · exact lb_226
  · exact lb_213
  · exact lb_222
  · exact lb_195
  · exact lb_218
  · exact lb_230
  · exact lb_158
  · exact lb_119

theorem sub_242 : ∀ b ∈ bds_242, m_242 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_242, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_242 : ∀ b ∈ bds_242, canon b.1 g_242 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_242, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def forestCodes_242_leaf_0 (j : Nat) : Nat := unpackF 0x191c6397d26a4874da239706054b4975239151c52b149c01f 14 (Nat.sub j 0)
def forestCodes_242 (j : Nat) : Nat := forceW j (fun q => forestCodes_242_leaf_0 q)
def f_242 (j : Nat) : Nat × Nat := forceW (forestCodes_242 j) (fun code => (Nat.shiftRight code 10, Nat.land code (Nat.sub (Nat.shiftLeft 1 10) 1)))
def linkIndex_242_leaf_0 (j : Nat) : Nat := unpackF 0x908272706968614b48483a38380e01 8 (Nat.sub j 0)
def linkIndex_242 (j : Nat) : Nat := forceW j (fun q => linkIndex_242_leaf_0 q)
def linkData_242_leaf_0 (j : Nat) : Nat := unpackF 0xa512018a922239bd26536706165d48e7647c8e594b351c92b149c01f 14 (Nat.sub j 0)
def linkData_242_leaf_1 (j : Nat) : Nat := unpackF 0xb52d147 14 (Nat.sub j 16)
def linkData_242_node_0 (j : Nat) : Nat := Bool.rec (linkData_242_leaf_1 j) (linkData_242_leaf_0 j) (Nat.blt j 16)
def linkData_242 (j : Nat) : Nat := forceW j (fun q => linkData_242_node_0 q)
def l_242 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_242 linkData_242 3 10 4 p t))
set_option maxHeartbeats 0 in
theorem rc_242 : dagCheckRootsF m_242 g_242 bds_242 (dagRefF 14 (dagTraceF m_242 s_242 7 f_242) l_242 0) s_242 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_242_0 : treeBlockF 0 14 (dagCheckNodeF m_242 g_242 bds_242 14 (dagTraceF m_242 s_242 7 f_242) l_242) = true := by decide +kernel
theorem nc_242 : ∀ k, 0 ≤ k → k < 14 → (dagCheckNodeF m_242 g_242 bds_242 14 (dagTraceF m_242 s_242 7 f_242) l_242) k = true := (fun _ h1 h2 => treeBlockF_at nb_242_0 h1 h2)
theorem lb_242 : LowerBin m_242 s_242 g_242 8 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_242 sub_242 gl_242 rc_242 nc_242

def m_243 : Nat := 0xff00ff00ff00ff00
def s_243 : List Nat := [0x5500550055005500, 0x3300330033003300, 0xf000f000f000f00, 0xff000000ff00, 0xff00ff00]
def g_243 : Nat := 0xa0005500
def bds_243 : List (Nat × List Nat × Nat × Nat) := [(m_214, s_214, 5, g_214)]
theorem kn_243 : KnownBin bds_243 := by
  intro b hb; simp only [bds_243, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_214

theorem sub_243 : ∀ b ∈ bds_243, m_243 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_243, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_243 : ∀ b ∈ bds_243, canon b.1 g_243 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_243, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_243 (_ : Nat) : Nat := 0
def f_243 (j : Nat) : Nat × Nat := forceW (forestCodes_243 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_243_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_243 (j : Nat) : Nat := forceW j (fun q => linkIndex_243_leaf_0 q)
def linkData_243 (_ : Nat) : Nat := 0
def l_243 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_243 linkData_243 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_243 : dagCheckRootsF m_243 g_243 bds_243 (dagRefF 0 (dagTraceF m_243 s_243 4 f_243) l_243 0) s_243 4 = true := by decide +kernel
theorem nc_243 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_243 g_243 bds_243 0 (dagTraceF m_243 s_243 4 f_243) l_243) k = true := by omega
theorem lb_243 : LowerBin m_243 s_243 g_243 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_243 sub_243 gl_243 rc_243 nc_243

def m_246 : Nat := 0xffffffffffffffff
def s_246 : List Nat := [0x5555555555555555, 0x3333333333333333, 0xf0f0f0f0f0f0f0f, 0xff00ff00ff00ff, 0xffff0000ffff, 0xffffffff]
def g_246 : Nat := 0xcfa08055cf
def bds_246 : List (Nat × List Nat × Nat × Nat) := [(m_234, s_234, 8, g_234), (m_238, s_238, 8, g_238), (m_242, s_242, 8, g_242), (m_240, s_240, 7, g_240), (m_241, s_241, 7, g_241), (m_184, s_184, 6, g_184), (m_212, s_212, 6, g_212), (m_235, s_235, 5, g_235), (m_236, s_236, 5, g_236), (m_239, s_239, 5, g_239), (m_243, s_243, 5, g_243), (m_214, s_214, 5, g_214), (m_227, s_227, 5, g_227), (m_180, s_180, 4, g_180), (m_187, s_187, 4, g_187), (m_192, s_192, 4, g_192), (m_200, s_200, 4, g_200), (m_218, s_218, 4, g_218), (m_93, s_93, 4, g_93), (m_158, s_158, 4, g_158)]
theorem kn_246 : KnownBin bds_246 := by
  intro b hb; simp only [bds_246, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_234
  · exact lb_238
  · exact lb_242
  · exact lb_240
  · exact lb_241
  · exact lb_184
  · exact lb_212
  · exact lb_235
  · exact lb_236
  · exact lb_239
  · exact lb_243
  · exact lb_214
  · exact lb_227
  · exact lb_180
  · exact lb_187
  · exact lb_192
  · exact lb_200
  · exact lb_218
  · exact lb_93
  · exact lb_158

theorem sub_246 : ∀ b ∈ bds_246, m_246 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_246, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_246 : ∀ b ∈ bds_246, canon b.1 g_246 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_246, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def packedNum_0 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4918003f, 0xae040600, 0x195b032, 0xc5100897, 0x64066a00, 0x408b3011, 0xb278048d, 0xa8012670, 0x49ac35, 0xf05])
def forestCodes_246_leaf_0 (j : Nat) : Nat := unpackF packedNum_0 19 (Nat.sub j 0)
set_option maxRecDepth 10000 in
def packedNum_1 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xd2208350, 0xa01f1803, 0x81366026, 0xc4a40493, 0x4c164a22, 0x59a88c2, 0x66cc34d3, 0x958b36a1, 0x83c4d804, 0x1e28])
def forestCodes_246_leaf_1 (j : Nat) : Nat := unpackF packedNum_1 19 (Nat.sub j 16)
set_option maxRecDepth 10000 in
def packedNum_2 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xad90157, 0x82440608, 0x92246204, 0xcd5881a6, 0x38266b44, 0xc81ab940, 0xb07040d6, 0xae0f1452, 0x85a8f4b4, 0x2f26])
def forestCodes_246_leaf_2 (j : Nat) : Nat := unpackF packedNum_2 19 (Nat.sub j 32)
set_option maxRecDepth 10000 in
def packedNum_3 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5a316b50, 0xba5b174c, 0xf1661e2, 0xc06078b5, 0x3d362886, 0xce49a8f2, 0xb2f83c99, 0x201e0583, 0x676d40f1, 0x1e4d])
def forestCodes_246_leaf_3 (j : Nat) : Nat := unpackF packedNum_3 19 (Nat.sub j 48)
set_option maxRecDepth 10000 in
def packedNum_4 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5a820018, 0xa0811810, 0xa21351e6, 0xc4d079a8, 0x6a1e6cc8, 0x804978f3, 0x12ae9499, 0xc261590, 0xc9c90534, 0x4d26])
def forestCodes_246_leaf_4 (j : Nat) : Nat := unpackF packedNum_4 19 (Nat.sub j 64)
set_option maxRecDepth 10000 in
def packedNum_5 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x120a6b51, 0xc0a4d553, 0x29362532, 0x4db949b6, 0x604c4aaa, 0x13131ac1, 0xc4dab40a, 0xad2e3544, 0x8989bd75, 0x5f6a])
def forestCodes_246_leaf_5 (j : Nat) : Nat := unpackF packedNum_5 19 (Nat.sub j 80)
set_option maxRecDepth 10000 in
def packedNum_6 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x40c0095b, 0x4ec408d8, 0x32068620, 0xc9019498, 0x30654a0c, 0x1a520321, 0x4690c894, 0xb43102b6, 0xc40bdb4, 0x6f6a])
def forestCodes_246_leaf_6 (j : Nat) : Nat := unpackF packedNum_6 19 (Nat.sub j 96)
set_option maxRecDepth 10000 in
def packedNum_7 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5a8b1059, 0x34c4905c, 0x3a136610, 0x8d45d09f, 0x376126ce, 0x5849fb09, 0x1482c2d4, 0xb0be3570, 0xefa5b5f4, 0x14a])
def forestCodes_246_leaf_7 (j : Nat) : Nat := unpackF packedNum_7 19 (Nat.sub j 112)
def forestCodes_246_leaf_8 (j : Nat) : Nat := unpackF 0x21094c2125014b70118a00b6c0161 19 (Nat.sub j 128)
def forestCodes_246_node_0 (j : Nat) : Nat := Bool.rec (forestCodes_246_leaf_1 j) (forestCodes_246_leaf_0 j) (Nat.blt j 16)
def forestCodes_246_node_1 (j : Nat) : Nat := Bool.rec (forestCodes_246_leaf_3 j) (forestCodes_246_leaf_2 j) (Nat.blt j 48)
def forestCodes_246_node_2 (j : Nat) : Nat := Bool.rec (forestCodes_246_node_1 j) (forestCodes_246_node_0 j) (Nat.blt j 32)
def forestCodes_246_node_3 (j : Nat) : Nat := Bool.rec (forestCodes_246_leaf_5 j) (forestCodes_246_leaf_4 j) (Nat.blt j 80)
def forestCodes_246_node_4 (j : Nat) : Nat := Bool.rec (forestCodes_246_leaf_8 j) (forestCodes_246_leaf_7 j) (Nat.blt j 128)
def forestCodes_246_node_5 (j : Nat) : Nat := Bool.rec (forestCodes_246_node_4 j) (forestCodes_246_leaf_6 j) (Nat.blt j 112)
def forestCodes_246_node_6 (j : Nat) : Nat := Bool.rec (forestCodes_246_node_5 j) (forestCodes_246_node_3 j) (Nat.blt j 96)
def forestCodes_246_node_7 (j : Nat) : Nat := Bool.rec (forestCodes_246_node_6 j) (forestCodes_246_node_2 j) (Nat.blt j 64)
def forestCodes_246 (j : Nat) : Nat := forceW j (fun q => forestCodes_246_node_7 q)
def f_246 (j : Nat) : Nat × Nat := forceW (forestCodes_246 j) (fun code => (Nat.shiftRight code 11, Nat.land code (Nat.sub (Nat.shiftLeft 1 11) 1)))
def linkIndex_246_leaf_0 (j : Nat) : Nat := unpackF 0x1a41a01821801711701701701701521501501320a9019001 12 (Nat.sub j 0)
def linkIndex_246_leaf_1 (j : Nat) : Nat := unpackF 0x3d02ef2e02e02e02d12d02b22b02382302031f11f01f01e1 12 (Nat.sub j 16)
def linkIndex_246_leaf_2 (j : Nat) : Nat := unpackF 0x5015004c44b14924814804714704524504414404314303d6 12 (Nat.sub j 32)
def linkIndex_246_leaf_3 (j : Nat) : Nat := unpackF 0x5e15e05e05c2593581553550550532530521520520511510 12 (Nat.sub j 48)
def linkIndex_246_leaf_4 (j : Nat) : Nat := unpackF 0x7c07b17836ea6e06b36b06b06b06926906546416406225f3 12 (Nat.sub j 64)
def linkIndex_246_leaf_5 (j : Nat) : Nat := unpackF 0x8e28e08d18b28b08928818628608608608608517d87c17c0 12 (Nat.sub j 80)
def linkIndex_246_leaf_6 (j : Nat) : Nat := unpackF 0xb21b20b11b10af2ae1ac2ab1ab0aa1a82a44a409b990b900 12 (Nat.sub j 96)
def linkIndex_246_leaf_7 (j : Nat) : Nat := unpackF 0xd80d71d43cd7c76c61c42c22c11c10c10bd4b76b61b33b30 12 (Nat.sub j 112)
def linkIndex_246_leaf_8 (j : Nat) : Nat := unpackF 0xe70e70e43e40e31e12d89 12 (Nat.sub j 128)
def linkIndex_246_node_0 (j : Nat) : Nat := Bool.rec (linkIndex_246_leaf_1 j) (linkIndex_246_leaf_0 j) (Nat.blt j 16)
def linkIndex_246_node_1 (j : Nat) : Nat := Bool.rec (linkIndex_246_leaf_3 j) (linkIndex_246_leaf_2 j) (Nat.blt j 48)
def linkIndex_246_node_2 (j : Nat) : Nat := Bool.rec (linkIndex_246_node_1 j) (linkIndex_246_node_0 j) (Nat.blt j 32)
def linkIndex_246_node_3 (j : Nat) : Nat := Bool.rec (linkIndex_246_leaf_5 j) (linkIndex_246_leaf_4 j) (Nat.blt j 80)
def linkIndex_246_node_4 (j : Nat) : Nat := Bool.rec (linkIndex_246_leaf_8 j) (linkIndex_246_leaf_7 j) (Nat.blt j 128)
def linkIndex_246_node_5 (j : Nat) : Nat := Bool.rec (linkIndex_246_node_4 j) (linkIndex_246_leaf_6 j) (Nat.blt j 112)
def linkIndex_246_node_6 (j : Nat) : Nat := Bool.rec (linkIndex_246_node_5 j) (linkIndex_246_node_3 j) (Nat.blt j 96)
def linkIndex_246_node_7 (j : Nat) : Nat := Bool.rec (linkIndex_246_node_6 j) (linkIndex_246_node_2 j) (Nat.blt j 64)
def linkIndex_246 (j : Nat) : Nat := forceW j (fun q => linkIndex_246_node_7 q)
set_option maxRecDepth 10000 in
def packedNum_8 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4918003f, 0x562a49c0, 0xa492f1d2, 0x56d2cab, 0x577b482c, 0x20d2dbfa, 0x525c0406, 0xb3041640, 0xe148d424, 0xc4c])
def linkData_246_leaf_0 (j : Nat) : Nat := unpackF packedNum_8 19 (Nat.sub j 0)
set_option maxRecDepth 10000 in
def packedNum_9 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xda80726b, 0xae28d984, 0x215b032, 0xed4018a2, 0x180b2780, 0x35a8018, 0xf0500806, 0x3008a440, 0x20d404a, 0x1005])
def linkData_246_leaf_1 (j : Nat) : Nat := unpackF packedNum_9 19 (Nat.sub j 16)
set_option maxRecDepth 10000 in
def packedNum_10 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x52b8392e, 0x422496c3, 0x8b1290a2, 0xc8f8151e, 0x51174a22, 0x86db30cb, 0x849838da, 0xa603b4c1, 0xc2c4d469, 0x1e26])
def linkData_246_leaf_2 (j : Nat) : Nat := unpackF packedNum_10 19 (Nat.sub j 32)
set_option maxRecDepth 10000 in
def packedNum_11 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa28f944, 0xcc66574b, 0x9a96a342, 0x8f4591a, 0x6b3a4ce7, 0x50da81fa, 0x76cc8ad4, 0xaba436a4, 0x24256c80, 0x2348])
def linkData_246_leaf_3 (j : Nat) : Nat := unpackF packedNum_11 19 (Nat.sub j 48)
set_option maxRecDepth 10000 in
def packedNum_12 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5ab92b4d, 0x3054d6ca, 0x12246220, 0xed6899ab, 0x4c280704, 0xac1c133, 0x86984f17, 0x1e9695c2, 0xa60d40b9, 0x328b])
def linkData_246_leaf_4 (j : Nat) : Nat := unpackF packedNum_12 19 (Nat.sub j 64)
set_option maxRecDepth 10000 in
def packedNum_13 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5a317934, 0x305a510c, 0x1b944360, 0x24d42c9a, 0x442e28a7, 0x80a2179, 0xe6a0765f, 0x201e0583, 0x7a5b0f5, 0x4003])
def linkData_246_leaf_5 (j : Nat) : Nat := unpackF packedNum_13 19 (Nat.sub j 80)
set_option maxRecDepth 10000 in
def packedNum_14 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa3010a54, 0xa0445110, 0xa0818416, 0x515109a, 0x5b3e4ae6, 0x1189a212, 0xe24a4655, 0x331c1391, 0x61848d29, 0x3a25])
def linkData_246_leaf_6 (j : Nat) : Nat := unpackF packedNum_14 19 (Nat.sub j 96)
set_option maxRecDepth 10000 in
def packedNum_15 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x520a6159, 0xc6ae9554, 0x8da65594, 0xc9bd6d36, 0x184cadcb, 0x53c9b268, 0xe482a0d4, 0x98a70184, 0x27c4e434, 0x502b])
def linkData_246_leaf_7 (j : Nat) : Nat := unpackF packedNum_15 19 (Nat.sub j 112)
set_option maxRecDepth 10000 in
def packedNum_16 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1b129355, 0xdcaadb15, 0x2856e566, 0x5814cb0, 0x4152482b, 0x1681429a, 0x5480a8d4, 0xad2e3545, 0x8ac90175, 0x5f6a])
def linkData_246_leaf_8 (j : Nat) : Nat := unpackF packedNum_16 19 (Nat.sub j 128)
set_option maxRecDepth 10000 in
def packedNum_17 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc0d30818, 0x6eee4d9c, 0x9a93a782, 0x8595e49f, 0x3b0e4669, 0x531329fa, 0x2046f4d4, 0x15b18276, 0x2dc0bdb0, 0x700b])
def linkData_246_leaf_9 (j : Nat) : Nat := unpackF packedNum_17 19 (Nat.sub j 144)
set_option maxRecDepth 10000 in
def packedNum_18 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x9587923, 0x829a5550, 0x32068724, 0x4941a098, 0x306b690d, 0x19d28329, 0x6260cc90, 0x20328586, 0xcc121a5, 0x670b])
def linkData_246_leaf_10 (j : Nat) : Nat := unpackF packedNum_18 19 (Nat.sub j 160)
set_option maxRecDepth 10000 in
def packedNum_19 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4b434930, 0x6cded41b, 0xb693a642, 0xe511c5a8, 0x3d6a06ac, 0x5c42cb78, 0x1272204c, 0x9b271554, 0x8ea4f9d0, 0x4d2c])
def linkData_246_leaf_11 (j : Nat) : Nat := unpackF packedNum_19 19 (Nat.sub j 176)
set_option maxRecDepth 10000 in
def packedNum_20 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8b23b351, 0xca224853, 0x3a0184f2, 0xa0613cba, 0x1a72030e, 0x540b2bb0, 0x24922490, 0x98a82654, 0x22e4dc4c, 0x4327])
def linkData_246_leaf_12 (j : Nat) : Nat := unpackF packedNum_20 19 (Nat.sub j 192)
set_option maxRecDepth 10000 in
def packedNum_21 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4aba293b, 0xaef456d4, 0xa91557c6, 0xc5b5f4b0, 0x21534c8f, 0x51c948a1, 0x2c2ae55, 0xb48d9658, 0x3025b4d4, 0x7c48])
def linkData_246_leaf_13 (j : Nat) : Nat := unpackF packedNum_21 19 (Nat.sub j 208)
def linkData_246_leaf_14 (j : Nat) : Nat := unpackF 0x904e61494c21257e482fad45613241462 19 (Nat.sub j 224)
def linkData_246_node_0 (j : Nat) : Nat := Bool.rec (linkData_246_leaf_2 j) (linkData_246_leaf_1 j) (Nat.blt j 32)
def linkData_246_node_1 (j : Nat) : Nat := Bool.rec (linkData_246_node_0 j) (linkData_246_leaf_0 j) (Nat.blt j 16)
def linkData_246_node_2 (j : Nat) : Nat := Bool.rec (linkData_246_leaf_4 j) (linkData_246_leaf_3 j) (Nat.blt j 64)
def linkData_246_node_3 (j : Nat) : Nat := Bool.rec (linkData_246_leaf_6 j) (linkData_246_leaf_5 j) (Nat.blt j 96)
def linkData_246_node_4 (j : Nat) : Nat := Bool.rec (linkData_246_node_3 j) (linkData_246_node_2 j) (Nat.blt j 80)
def linkData_246_node_5 (j : Nat) : Nat := Bool.rec (linkData_246_node_4 j) (linkData_246_node_1 j) (Nat.blt j 48)
def linkData_246_node_6 (j : Nat) : Nat := Bool.rec (linkData_246_leaf_8 j) (linkData_246_leaf_7 j) (Nat.blt j 128)
def linkData_246_node_7 (j : Nat) : Nat := Bool.rec (linkData_246_leaf_10 j) (linkData_246_leaf_9 j) (Nat.blt j 160)
def linkData_246_node_8 (j : Nat) : Nat := Bool.rec (linkData_246_node_7 j) (linkData_246_node_6 j) (Nat.blt j 144)
def linkData_246_node_9 (j : Nat) : Nat := Bool.rec (linkData_246_leaf_12 j) (linkData_246_leaf_11 j) (Nat.blt j 192)
def linkData_246_node_10 (j : Nat) : Nat := Bool.rec (linkData_246_leaf_14 j) (linkData_246_leaf_13 j) (Nat.blt j 224)
def linkData_246_node_11 (j : Nat) : Nat := Bool.rec (linkData_246_node_10 j) (linkData_246_node_9 j) (Nat.blt j 208)
def linkData_246_node_12 (j : Nat) : Nat := Bool.rec (linkData_246_node_11 j) (linkData_246_node_8 j) (Nat.blt j 176)
def linkData_246_node_13 (j : Nat) : Nat := Bool.rec (linkData_246_node_12 j) (linkData_246_node_5 j) (Nat.blt j 112)
def linkData_246 (j : Nat) : Nat := forceW j (fun q => linkData_246_node_13 q)
def l_246 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_246 linkData_246 4 11 5 p t))
set_option maxRecDepth 10000 in
def packedNum_22 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff0055, 0x0, 0x55550000, 0x0, 0x2aaabfc0, 0xa0000000, 0x1ebeaabe, 0x0, 0xff00550, 0x0, 0x7fd57f8, 0x54000000, 0x3fffd55, 0xfe000000, 0x1fffeab, 0x0, 0xffffff, 0xff800000, 0x7fffff, 0x3fc00000, 0x3fc00000, 0xbfe00000, 0x1fe0000a, 0x5ff00000, 0x5ff00005, 0x50000005, 0x50000005, 0xaaa80005, 0xaaa80002, 0xfe000002, 0xfe000001, 0x1])
def cacheDict_246_leaf_0 (j : Nat) : Nat := unpackF packedNum_22 63 (Nat.sub j 0)
set_option maxRecDepth 10000 in
def packedNum_23 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff55, 0x8000ff55, 0x80007fff, 0xc0007fff, 0xc00cc00c, 0x600cc00c, 0x60066666, 0x30066666, 0x30033ff3, 0xf8033ff3, 0xf802a807, 0xa802a807, 0xa802a802, 0x5402a802, 0x54015555, 0xff015555, 0xff00aaff, 0xe600aaff, 0xe600667f, 0x3c00667f, 0x3c3c3c14, 0x3c00, 0x1fe0, 0x5501fe0, 0x5500ff0, 0x5500ff0, 0x7f80000, 0x3fc07f8, 0x3fc03fc, 0xabfe03fc, 0x1fffffe, 0x1fe])
def cacheDict_246_leaf_1 (j : Nat) : Nat := unpackF packedNum_23 63 (Nat.sub j 16)
set_option maxRecDepth 10000 in
def packedNum_24 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xffaaff, 0xffaaff, 0x7fff80, 0xc07fff80, 0xc03fffff, 0x403fffff, 0x41415541, 0xf1415541, 0xf0f0f0f0, 0x78f0f0f0, 0x78787d78, 0x3c787d78, 0x3c3c3ffc, 0x7e3c3ffc, 0x7e1e7ffe, 0x331e7ffe, 0x33113311, 0x18113311, 0x18101800, 0xc101800, 0xc0c0c00, 0x66c0c00, 0x6666660, 0x33366660, 0x33333333, 0xf8033333, 0xf802a807, 0x3fea807, 0x3fd5554, 0xaaab5554, 0xaaaaaaaa, 0xaaaa])
def cacheDict_246_leaf_2 (j : Nat) : Nat := unpackF packedNum_24 63 (Nat.sub j 32)
set_option maxRecDepth 10000 in
def packedNum_25 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x555555ff, 0xd55555ff, 0xaaaaffaa, 0xeaaaffaa, 0xd5557fff, 0x15557fff, 0xabfe000, 0x5abfe000, 0x555ff555, 0xfd5ff555, 0xfaaffaaf, 0xfeaffaaf, 0xfd57ffff, 0x1f57ffff, 0x1ebe1ffe, 0x5fbe1ffe, 0x5f5f5fff, 0x5f5fff])
def cacheDict_246_leaf_3 (j : Nat) : Nat := unpackF packedNum_25 63 (Nat.sub j 48)
def cacheDict_246_node_0 (j : Nat) : Nat := Bool.rec (cacheDict_246_leaf_1 j) (cacheDict_246_leaf_0 j) (Nat.blt j 16)
def cacheDict_246_node_1 (j : Nat) : Nat := Bool.rec (cacheDict_246_leaf_3 j) (cacheDict_246_leaf_2 j) (Nat.blt j 48)
def cacheDict_246_node_2 (j : Nat) : Nat := Bool.rec (cacheDict_246_node_1 j) (cacheDict_246_node_0 j) (Nat.blt j 32)
def cacheDict_246 (j : Nat) : Nat := forceW j (fun q => cacheDict_246_node_2 q)
set_option maxRecDepth 10000 in
def packedNum_26 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1e449069, 0xbec9, 0x0, 0x0, 0x91780000, 0xb2479128, 0x7912af, 0x0, 0x0, 0x1e448267, 0xa248bec9, 0x79128, 0x0, 0x83760000, 0xbec91e44, 0x48bd1cb2, 0x79128a2, 0x0, 0x91388376, 0x13afb247, 0x28a248bd, 0x791, 0x92770000, 0xb247913c, 0x4a44a3ef, 0x1e4, 0x0, 0x9e449366, 0x43e6bec9, 0x44a44a3e, 0x1e, 0x93660000, 0xbe44913c, 0x4a3ec792, 0x1e44a4, 0x0, 0x1e449267, 0xf2b0c2c9, 0x7912a, 0x0, 0x92770000, 0xbec91e44, 0x4abcac30, 0x1e4, 0x0, 0x91289277, 0x18afb248, 0x1e44a79, 0x0, 0x93660000, 0xbec92144, 0x918a22a1, 0x1e44a7, 0x0, 0x91289287, 0x2cafb247, 0x7912af47, 0x0, 0x93760000, 0xbe449128, 0x72b1e4b2, 0x7912af4, 0x0, 0x4e289287, 0xebec91e4, 0x7912af44, 0x0, 0x63760000, 0xb2479128, 0x4e3891af, 0x7912af4])
def cacheRows_246_leaf_0 (j : Nat) : Nat := unpackF packedNum_26 144 (Nat.sub j 0)
set_option maxRecDepth 10000 in
def packedNum_27 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x91286465, 0xc792be44, 0x44e3891a, 0x7912af, 0x93760000, 0xb2481128, 0x4e78e82f, 0x7912af4, 0x0, 0x4e289376, 0xe4af9124, 0x2af44eb1, 0x791, 0x92670000, 0xbe449128, 0x912ac792, 0x7, 0x0, 0x11289277, 0xed75bec9, 0x1e44abd, 0x0, 0x91780000, 0xb2489e44, 0x7918af, 0x0, 0x0, 0x913c9277, 0x13efb248, 0x1e46279, 0x0, 0x92770000, 0x92279244, 0x62b1e4af, 0x1e4, 0x0, 0x99449366, 0x2499be47, 0x462b1e4a, 0x1e, 0x92770000, 0x92279344, 0x62b224ef, 0x1e4, 0x0, 0xd13c9366, 0x278fbe44, 0x462b224e, 0x1e, 0x92770000, 0xbec91e44, 0x62be2db6, 0x1e4, 0x0, 0x97449277, 0x25efb247, 0x1e462be, 0x0, 0x91780000, 0xb247913c, 0x7913ef, 0x0, 0x0, 0x9e449277, 0xf8afb248, 0x1e44f78, 0x0, 0x92670000, 0xbec99e44, 0x913e43e6, 0x7])
def cacheRows_246_leaf_1 (j : Nat) : Nat := unpackF packedNum_27 144 (Nat.sub j 16)
set_option maxRecDepth 10000 in
def packedNum_28 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x9e449376, 0x1cb2bec9, 0x3e43e6bd, 0x791, 0x93760000, 0xb2679138, 0xe6bd13af, 0x7913e43, 0x0, 0x9e446465, 0xe246bec9, 0x3e6bd138, 0x7913e4, 0x93660000, 0xbe679244, 0xf9ac792, 0x1e44f9, 0x0, 0x9e449465, 0x64a7be79, 0x3e6b1e4a, 0x7913e4, 0x93660000, 0xbea99e44, 0xf9ac9aa, 0x1e44f9, 0x0, 0x9e449465, 0xf9b8e2fa, 0x3e6b26aa, 0x7913e4, 0x94650000, 0xbea8de44, 0x26aaf9a3, 0x13e43e6b, 0x79, 0x9e443554, 0x38c90efa, 0xb26aaf9a, 0x913e43e6, 0x93760007, 0xbec99e44, 0xe6be6e38, 0x7913e43, 0x0, 0xde449376, 0x68efb268, 0x3e43e6be, 0x791, 0x34650000, 0xbec99e44, 0xe68e3243, 0x13e43e6b, 0x79, 0x913c9277, 0xf9afb267, 0x1e44f90, 0x0, 0x93660000, 0xbeb99e44, 0xf9ac3eb, 0x1e44f9, 0x0, 0xd13c9376, 0x16efb266, 0x3e43e679, 0x791, 0x94650000, 0xbec9a144, 0x916db3e1, 0x13e43e67, 0x79])
def cacheRows_246_leaf_2 (j : Nat) : Nat := unpackF packedNum_28 144 (Nat.sub j 32)
set_option maxRecDepth 10000 in
def packedNum_29 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x913c9366, 0xc792be64, 0x44f90f9a, 0x1e, 0x94650000, 0xbe79913c, 0x1e4a64a7, 0x13e43e6b, 0x79, 0x913c9376, 0x6aafaa67, 0x3e43e6b2, 0x791, 0x92770000, 0xae47913c, 0x4fb0faef, 0x1e4, 0x0, 0x1e449277, 0xfc71bec9, 0x1e44fbc, 0x0, 0x92770000, 0xb2479134, 0x4fbcf36f, 0x1e4, 0x0, 0x1e447366, 0xd247bec9, 0x44fbcf34, 0x1e, 0x93660000, 0xbec95e44, 0xcf364365, 0x1e44fb, 0x0, 0xd13c9277, 0x16efb246, 0x1e44f79, 0x0, 0x93760000, 0xb248513c, 0x5b6cf86f, 0x7913de4, 0x0, 0x913c9287, 0x2cafb247, 0x7913ef47, 0x0, 0x93760000, 0xbac91e44, 0x72c8fbaf, 0x7913ef4, 0x0, 0x1e442465, 0xe242bec9, 0x472c8fba, 0x7913ef, 0x94650000, 0xbee91244, 0x8fbac792, 0x13ef472c, 0x79, 0x913c9376, 0xe4b2be44, 0x3ef472b1, 0x791, 0x92870000, 0x91e44f38, 0xef44ebec, 0x7913])
def cacheRows_246_leaf_3 (j : Nat) : Nat := unpackF packedNum_29 144 (Nat.sub j 48)
set_option maxRecDepth 10000 in
def packedNum_30 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x913c6376, 0x91afb247, 0x3ef44e38, 0x791, 0x64650000, 0xbe44913c, 0x891ac792, 0x13ef44e3, 0x79, 0x4f389376, 0xe4af9124, 0x3ef44eb1, 0x791, 0x92670000, 0xbe44913c, 0x913ec792, 0x7, 0x0, 0x113c9366, 0x23d4be45, 0x44fb1e49, 0x1e, 0x92770000, 0x91e4913c, 0x4fb1e4af, 0x1e4, 0x0, 0x94449366, 0x23d4be47, 0x44fb1e49, 0x1e, 0x92770000, 0xbec9113c, 0x4fbded75, 0x1e4, 0x0, 0x913c9277, 0xe5afb245, 0x1e44fbd, 0x0, 0x91780000, 0xb2479b44, 0x7916ef, 0x0, 0x0, 0x1e449277, 0xbd34bec9, 0x1e45bbd, 0x0, 0x91780000, 0xbec91e44, 0xbd1cb2, 0x0, 0x0, 0x91389277, 0x13b2b247, 0x2f472bd, 0x0, 0x63660000, 0xcac91e44, 0xd138e246, 0x2f472b, 0x0, 0x92446465, 0xc792ca47, 0x44e3891a, 0xbd1caf, 0x93760000, 0xb2481e44, 0x4e78e832, 0xbd1caf4])
def cacheRows_246_leaf_4 (j : Nat) : Nat := unpackF packedNum_30 144 (Nat.sub j 64)
set_option maxRecDepth 10000 in
def packedNum_31 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x91389376, 0xe4b291e4, 0xcaf44eb1, 0xbd1, 0x92770000, 0xbe479244, 0x72b1e4b2, 0x2f4, 0x0, 0x92449376, 0xed75ca47, 0xcac792bd, 0xbd1, 0x94650000, 0xca479230, 0xded7544c, 0x1cac792b, 0xbd, 0x52449376, 0xe572be45, 0xcac792c9, 0xbd1, 0x93660000, 0xbed91244, 0x1e4b27ad, 0x2f472b, 0x0, 0x12449376, 0xeb72bed9, 0xcac792c9, 0xbd1, 0x92770000, 0xcac91e44, 0x72bded75, 0x2f4, 0x0, 0x1e309366, 0x544ccac9, 0x472bded7, 0x2f, 0x92870000, 0xb2479544, 0xb2795caf, 0xbd1c, 0x0, 0x1e445376, 0x9172bec9, 0xcb279554, 0xbd1, 0x92770000, 0xb6c91e44, 0x72c9eb6f, 0x2f4, 0x0, 0x1e449366, 0xd937defb, 0x472c9eb6, 0x2f, 0x94650000, 0xdefa5e44, 0x64df7b29, 0x1cb27adb, 0xbd, 0x1e449287, 0xdcafb6c9, 0xbd1cb27a, 0x0, 0x93760000, 0xcafb1e44, 0xadb64df7, 0xbd1cb27])
def cacheRows_246_leaf_5 (j : Nat) : Nat := unpackF packedNum_31 144 (Nat.sub j 80)
set_option maxRecDepth 10000 in
def packedNum_32 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x91389178, 0x13afb247, 0xbd, 0x0, 0x62670000, 0xbec91e44, 0xd138e246, 0xb, 0x0, 0x91180376, 0x602fb247, 0x38e24678, 0xbd1, 0x63760000, 0xb247de44, 0x467867ef, 0xbd138e2, 0x0, 0xde441465, 0xf181b247, 0x2467867e, 0xbd138e, 0x15540000, 0x2ec91e2c, 0xef1817d1, 0xe2467867, 0xbd138, 0x122c1643, 0x12ec7929, 0x7ef1817d, 0x8e246786, 0x1554bd13, 0x4a47d244, 0xef181b1e, 0xe2467867, 0xbd138, 0x1e2c6465, 0xf44bbec9, 0x2467867d, 0xbd138e, 0x65540000, 0x4af9122c, 0xdf44bb1e, 0xe2467867, 0xbd138, 0xd2446465, 0xc792be47, 0x2467867e, 0xbd138e, 0x64650000, 0xbec79a44, 0x867e47da, 0x138e2467, 0xbd, 0x91184376, 0x612fb247, 0x38e24678, 0xbd1, 0x14650000, 0xb2479110, 0x8612f181, 0x138e2467, 0xbd, 0x9d446376, 0x676fb247, 0x38e24678, 0xbd1, 0x64650000, 0xbe475244, 0x8676c792, 0x138e2467, 0xbd])
def cacheRows_246_leaf_6 (j : Nat) : Nat := unpackF packedNum_32 144 (Nat.sub j 96)
set_option maxRecDepth 10000 in
def packedNum_33 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x91181366, 0xf181b247, 0x44e3891a, 0x2f, 0x14650000, 0x91e49118, 0xc606c792, 0x138e246b, 0xbd, 0x92446366, 0xc792be47, 0x44e3891a, 0x2f, 0x62770000, 0xb2479138, 0x4e3891af, 0x2f4, 0x0, 0x1e446376, 0xe82fb248, 0x38e24678, 0xbd1, 0x63760000, 0xb2479c44, 0x4678e72f, 0xbd138e2, 0x0, 0x91386376, 0xe4af91e4, 0x38e246b1, 0xbd1, 0x92770000, 0xb2481e44, 0x4e78e82f, 0x2f4, 0x0, 0x91389287, 0xbec9207, 0xbd139e3a, 0x0, 0x92870000, 0x91e71138, 0x9e39cbec, 0xbd13, 0x0, 0x91389277, 0xe4af91e4, 0x2f44eb1, 0x0, 0x91680000, 0xbe479244, 0x2c792, 0x0, 0x0, 0x92449277, 0xed75be47, 0x2c792bd, 0x0, 0x93760000, 0x91e49130, 0xb5d5132f, 0xb1e4af7, 0x0, 0x92449376, 0x1cf3be47, 0x4af7b5d5, 0xb1e, 0x91780000, 0xbec91e44, 0xbded75])
def cacheRows_246_leaf_7 (j : Nat) : Nat := unpackF packedNum_33 144 (Nat.sub j 112)
set_option maxRecDepth 10000 in
def packedNum_34 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x91309277, 0x132fb247, 0x2f7b5d5, 0x0, 0x92770000, 0xbec91e44, 0xb5d51cf3, 0x2f7, 0x0, 0x1e449277, 0xca35be89, 0x2f7b5d6, 0x0, 0x91780000, 0xb2479644, 0xbde5af, 0x0, 0x0, 0x98449277, 0x162fb247, 0x2f79659, 0x0, 0x92770000, 0xb2479140, 0x9659142f, 0x2f7])
def cacheRows_246_leaf_8 (j : Nat) : Nat := unpackF packedNum_34 144 (Nat.sub j 128)
def cacheRows_246_node_0 (j : Nat) : Nat := Bool.rec (cacheRows_246_leaf_1 j) (cacheRows_246_leaf_0 j) (Nat.blt j 16)
def cacheRows_246_node_1 (j : Nat) : Nat := Bool.rec (cacheRows_246_leaf_3 j) (cacheRows_246_leaf_2 j) (Nat.blt j 48)
def cacheRows_246_node_2 (j : Nat) : Nat := Bool.rec (cacheRows_246_node_1 j) (cacheRows_246_node_0 j) (Nat.blt j 32)
def cacheRows_246_node_3 (j : Nat) : Nat := Bool.rec (cacheRows_246_leaf_5 j) (cacheRows_246_leaf_4 j) (Nat.blt j 80)
def cacheRows_246_node_4 (j : Nat) : Nat := Bool.rec (cacheRows_246_leaf_8 j) (cacheRows_246_leaf_7 j) (Nat.blt j 128)
def cacheRows_246_node_5 (j : Nat) : Nat := Bool.rec (cacheRows_246_node_4 j) (cacheRows_246_leaf_6 j) (Nat.blt j 112)
def cacheRows_246_node_6 (j : Nat) : Nat := Bool.rec (cacheRows_246_node_5 j) (cacheRows_246_node_3 j) (Nat.blt j 96)
def cacheRows_246_node_7 (j : Nat) : Nat := Bool.rec (cacheRows_246_node_6 j) (cacheRows_246_node_2 j) (Nat.blt j 64)
def cacheRows_246 (j : Nat) : Nat := forceW j (fun q => cacheRows_246_node_7 q)
def cacheWord_246 (code j : Nat) : Nat := cacheDict_246 (unpackF code 6 j)
def cacheState_246 (j : Nat) : Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  forceW (cacheRows_246 j) (fun row =>
    forceW (Nat.land row 15) (fun fuel =>
      forceW (Nat.land (Nat.shiftRight row 4) 15) (fun nw =>
        forceW (Nat.land (Nat.shiftRight row 8) 15) (fun nh =>
          forceW (Nat.shiftRight row 12) (fun code =>
            forceCacheWords ((List.range nw).map (cacheWord_246 code)) (fun ws =>
              forceCacheHistory ((List.range nh).map (fun h =>
                (cacheWord_246 code (nw + 3*h), cacheWord_246 code (nw + 3*h+1), cacheWord_246 code (nw + 3*h+2))))
                (fun hist => some (fuel, ws, hist))))))))
set_option maxHeartbeats 0 in
theorem cacheEqBlock_246_0 : treeBlockF 0 16 (fun j => decide (cacheState_246 j = (dagTraceF m_246 s_246 9 f_246) j)) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cacheEqBlock_246_1 : treeBlockF 16 32 (fun j => decide (cacheState_246 j = (dagTraceF m_246 s_246 9 f_246) j)) = true := by decide +kernel
theorem cacheEqJoin_246_1 : ∀ k, 0 ≤ k → k < 32 → (fun j => decide (cacheState_246 j = (dagTraceF m_246 s_246 9 f_246) j)) k = true := block_join (fun _ h1 h2 => treeBlockF_at cacheEqBlock_246_0 h1 h2) (fun _ h1 h2 => treeBlockF_at cacheEqBlock_246_1 h1 h2)
set_option maxHeartbeats 0 in
theorem cacheEqBlock_246_2 : treeBlockF 32 48 (fun j => decide (cacheState_246 j = (dagTraceF m_246 s_246 9 f_246) j)) = true := by decide +kernel
theorem cacheEqJoin_246_2 : ∀ k, 0 ≤ k → k < 48 → (fun j => decide (cacheState_246 j = (dagTraceF m_246 s_246 9 f_246) j)) k = true := block_join cacheEqJoin_246_1 (fun _ h1 h2 => treeBlockF_at cacheEqBlock_246_2 h1 h2)
set_option maxHeartbeats 0 in
theorem cacheEqBlock_246_3 : treeBlockF 48 64 (fun j => decide (cacheState_246 j = (dagTraceF m_246 s_246 9 f_246) j)) = true := by decide +kernel
theorem cacheEqJoin_246_3 : ∀ k, 0 ≤ k → k < 64 → (fun j => decide (cacheState_246 j = (dagTraceF m_246 s_246 9 f_246) j)) k = true := block_join cacheEqJoin_246_2 (fun _ h1 h2 => treeBlockF_at cacheEqBlock_246_3 h1 h2)
set_option maxHeartbeats 0 in
theorem cacheEqBlock_246_4 : treeBlockF 64 80 (fun j => decide (cacheState_246 j = (dagTraceF m_246 s_246 9 f_246) j)) = true := by decide +kernel
theorem cacheEqJoin_246_4 : ∀ k, 0 ≤ k → k < 80 → (fun j => decide (cacheState_246 j = (dagTraceF m_246 s_246 9 f_246) j)) k = true := block_join cacheEqJoin_246_3 (fun _ h1 h2 => treeBlockF_at cacheEqBlock_246_4 h1 h2)
set_option maxHeartbeats 0 in
theorem cacheEqBlock_246_5 : treeBlockF 80 96 (fun j => decide (cacheState_246 j = (dagTraceF m_246 s_246 9 f_246) j)) = true := by decide +kernel
theorem cacheEqJoin_246_5 : ∀ k, 0 ≤ k → k < 96 → (fun j => decide (cacheState_246 j = (dagTraceF m_246 s_246 9 f_246) j)) k = true := block_join cacheEqJoin_246_4 (fun _ h1 h2 => treeBlockF_at cacheEqBlock_246_5 h1 h2)
set_option maxHeartbeats 0 in
theorem cacheEqBlock_246_6 : treeBlockF 96 112 (fun j => decide (cacheState_246 j = (dagTraceF m_246 s_246 9 f_246) j)) = true := by decide +kernel
theorem cacheEqJoin_246_6 : ∀ k, 0 ≤ k → k < 112 → (fun j => decide (cacheState_246 j = (dagTraceF m_246 s_246 9 f_246) j)) k = true := block_join cacheEqJoin_246_5 (fun _ h1 h2 => treeBlockF_at cacheEqBlock_246_6 h1 h2)
set_option maxHeartbeats 0 in
theorem cacheEqBlock_246_7 : treeBlockF 112 128 (fun j => decide (cacheState_246 j = (dagTraceF m_246 s_246 9 f_246) j)) = true := by decide +kernel
theorem cacheEqJoin_246_7 : ∀ k, 0 ≤ k → k < 128 → (fun j => decide (cacheState_246 j = (dagTraceF m_246 s_246 9 f_246) j)) k = true := block_join cacheEqJoin_246_6 (fun _ h1 h2 => treeBlockF_at cacheEqBlock_246_7 h1 h2)
set_option maxHeartbeats 0 in
theorem cacheEqBlock_246_8 : treeBlockF 128 134 (fun j => decide (cacheState_246 j = (dagTraceF m_246 s_246 9 f_246) j)) = true := by decide +kernel
theorem cacheEqJoin_246_8 : ∀ k, 0 ≤ k → k < 134 → (fun j => decide (cacheState_246 j = (dagTraceF m_246 s_246 9 f_246) j)) k = true := block_join cacheEqJoin_246_7 (fun _ h1 h2 => treeBlockF_at cacheEqBlock_246_8 h1 h2)
theorem cacheState_eq_246 (j : Nat) (hj : j < 134) : cacheState_246 j = (dagTraceF m_246 s_246 9 f_246) j := by
  exact of_decide_eq_true (cacheEqJoin_246_8 j (Nat.zero_le j) hj)
def cachedTrace_246 (j : Nat) : Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  forceW j (fun q => if q < 134 then cacheState_246 q else (dagTraceF m_246 s_246 9 f_246) q)
theorem cachedTrace_eq_246 : cachedTrace_246 = (dagTraceF m_246 s_246 9 f_246) := by
  funext j
  unfold cachedTrace_246
  rw [forceW_eq]
  split
  · exact cacheState_eq_246 j (by assumption)
  · rfl
set_option maxHeartbeats 0 in
theorem rc_246 : dagCheckRootsF m_246 g_246 bds_246 (dagRefF 134 cachedTrace_246 l_246 0) s_246 9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_0 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_1 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_2 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_3 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_4 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_5 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_6 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_7 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_8 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_9 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_10 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_11 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_12 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 12 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_13 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 13 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_14 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 14 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_15 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 15 = true := by decide +kernel
theorem nb_246_0 : ∀ k, 0 ≤ k → k < 16 → (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_246_0
  · exact nd_246_1
  · exact nd_246_2
  · exact nd_246_3
  · exact nd_246_4
  · exact nd_246_5
  · exact nd_246_6
  · exact nd_246_7
  · exact nd_246_8
  · exact nd_246_9
  · exact nd_246_10
  · exact nd_246_11
  · exact nd_246_12
  · exact nd_246_13
  · exact nd_246_14
  · exact nd_246_15

set_option maxHeartbeats 0 in
theorem nd_246_16 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 16 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_17 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 17 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_18 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 18 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_19 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 19 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_20 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 20 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_21 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 21 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_22 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_23 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 23 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_24 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 24 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_25 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 25 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_26 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 26 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_27 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 27 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_28 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 28 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_29 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 29 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_30 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 30 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_31 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 31 = true := by decide +kernel
theorem nb_246_1 : ∀ k, 16 ≤ k → k < 32 → (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_246_16
  · exact nd_246_17
  · exact nd_246_18
  · exact nd_246_19
  · exact nd_246_20
  · exact nd_246_21
  · exact nd_246_22
  · exact nd_246_23
  · exact nd_246_24
  · exact nd_246_25
  · exact nd_246_26
  · exact nd_246_27
  · exact nd_246_28
  · exact nd_246_29
  · exact nd_246_30
  · exact nd_246_31

theorem nj_246_1 : ∀ k, 0 ≤ k → k < 32 → (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) k = true := block_join nb_246_0 nb_246_1
set_option maxHeartbeats 0 in
theorem nd_246_32 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_33 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 33 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_34 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 34 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_35 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 35 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_36 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 36 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_37 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 37 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_38 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 38 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_39 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 39 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_40 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 40 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_41 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 41 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_42 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 42 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_43 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 43 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_44 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 44 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_45 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 45 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_46 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 46 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_47 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 47 = true := by decide +kernel
theorem nb_246_2 : ∀ k, 32 ≤ k → k < 48 → (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_246_32
  · exact nd_246_33
  · exact nd_246_34
  · exact nd_246_35
  · exact nd_246_36
  · exact nd_246_37
  · exact nd_246_38
  · exact nd_246_39
  · exact nd_246_40
  · exact nd_246_41
  · exact nd_246_42
  · exact nd_246_43
  · exact nd_246_44
  · exact nd_246_45
  · exact nd_246_46
  · exact nd_246_47

theorem nj_246_2 : ∀ k, 0 ≤ k → k < 48 → (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) k = true := block_join nj_246_1 nb_246_2
set_option maxHeartbeats 0 in
theorem nd_246_48 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 48 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_49 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 49 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_50 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 50 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_51 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 51 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_52 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 52 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_53 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 53 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_54 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 54 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_55 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 55 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_56 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 56 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_57 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 57 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_58 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 58 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_59 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 59 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_60 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 60 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_61 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 61 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_62 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 62 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_63 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 63 = true := by decide +kernel
theorem nb_246_3 : ∀ k, 48 ≤ k → k < 64 → (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_246_48
  · exact nd_246_49
  · exact nd_246_50
  · exact nd_246_51
  · exact nd_246_52
  · exact nd_246_53
  · exact nd_246_54
  · exact nd_246_55
  · exact nd_246_56
  · exact nd_246_57
  · exact nd_246_58
  · exact nd_246_59
  · exact nd_246_60
  · exact nd_246_61
  · exact nd_246_62
  · exact nd_246_63

theorem nj_246_3 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) k = true := block_join nj_246_2 nb_246_3
set_option maxHeartbeats 0 in
theorem nd_246_64 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_65 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 65 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_66 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 66 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_67 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 67 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_68 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 68 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_69 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 69 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_70 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 70 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_71 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 71 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_72 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 72 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_73 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 73 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_74 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 74 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_75 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 75 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_76 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 76 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_77 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 77 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_78 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 78 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_79 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 79 = true := by decide +kernel
theorem nb_246_4 : ∀ k, 64 ≤ k → k < 80 → (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_246_64
  · exact nd_246_65
  · exact nd_246_66
  · exact nd_246_67
  · exact nd_246_68
  · exact nd_246_69
  · exact nd_246_70
  · exact nd_246_71
  · exact nd_246_72
  · exact nd_246_73
  · exact nd_246_74
  · exact nd_246_75
  · exact nd_246_76
  · exact nd_246_77
  · exact nd_246_78
  · exact nd_246_79

theorem nj_246_4 : ∀ k, 0 ≤ k → k < 80 → (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) k = true := block_join nj_246_3 nb_246_4
set_option maxHeartbeats 0 in
theorem nd_246_80 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 80 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_81 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 81 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_82 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 82 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_83 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 83 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_84 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 84 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_85 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 85 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_86 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 86 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_87 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 87 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_88 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 88 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_89 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 89 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_90 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 90 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_91 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 91 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_92 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 92 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_93 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 93 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_94 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 94 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_95 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 95 = true := by decide +kernel
theorem nb_246_5 : ∀ k, 80 ≤ k → k < 96 → (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_246_80
  · exact nd_246_81
  · exact nd_246_82
  · exact nd_246_83
  · exact nd_246_84
  · exact nd_246_85
  · exact nd_246_86
  · exact nd_246_87
  · exact nd_246_88
  · exact nd_246_89
  · exact nd_246_90
  · exact nd_246_91
  · exact nd_246_92
  · exact nd_246_93
  · exact nd_246_94
  · exact nd_246_95

theorem nj_246_5 : ∀ k, 0 ≤ k → k < 96 → (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) k = true := block_join nj_246_4 nb_246_5
set_option maxHeartbeats 0 in
theorem nd_246_96 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 96 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_97 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 97 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_98 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 98 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_99 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 99 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_100 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 100 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_101 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 101 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_102 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 102 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_103 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 103 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_104 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 104 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_105 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 105 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_106 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 106 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_107 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 107 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_108 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 108 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_109 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 109 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_110 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 110 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_111 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 111 = true := by decide +kernel
theorem nb_246_6 : ∀ k, 96 ≤ k → k < 112 → (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_246_96
  · exact nd_246_97
  · exact nd_246_98
  · exact nd_246_99
  · exact nd_246_100
  · exact nd_246_101
  · exact nd_246_102
  · exact nd_246_103
  · exact nd_246_104
  · exact nd_246_105
  · exact nd_246_106
  · exact nd_246_107
  · exact nd_246_108
  · exact nd_246_109
  · exact nd_246_110
  · exact nd_246_111

theorem nj_246_6 : ∀ k, 0 ≤ k → k < 112 → (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) k = true := block_join nj_246_5 nb_246_6
set_option maxHeartbeats 0 in
theorem nd_246_112 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 112 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_113 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 113 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_114 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 114 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_115 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 115 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_116 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 116 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_117 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 117 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_118 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 118 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_119 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 119 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_120 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 120 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_121 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 121 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_122 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 122 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_123 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 123 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_124 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 124 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_125 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 125 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_126 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 126 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_127 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 127 = true := by decide +kernel
theorem nb_246_7 : ∀ k, 112 ≤ k → k < 128 → (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_246_112
  · exact nd_246_113
  · exact nd_246_114
  · exact nd_246_115
  · exact nd_246_116
  · exact nd_246_117
  · exact nd_246_118
  · exact nd_246_119
  · exact nd_246_120
  · exact nd_246_121
  · exact nd_246_122
  · exact nd_246_123
  · exact nd_246_124
  · exact nd_246_125
  · exact nd_246_126
  · exact nd_246_127

theorem nj_246_7 : ∀ k, 0 ≤ k → k < 128 → (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) k = true := block_join nj_246_6 nb_246_7
set_option maxHeartbeats 0 in
theorem nd_246_128 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 128 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_129 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 129 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_130 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 130 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_131 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 131 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_132 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 132 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_246_133 : (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) 133 = true := by decide +kernel
theorem nb_246_8 : ∀ k, 128 ≤ k → k < 134 → (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_246_128
  · exact nd_246_129
  · exact nd_246_130
  · exact nd_246_131
  · exact nd_246_132
  · exact nd_246_133

theorem nj_246_8 : ∀ k, 0 ≤ k → k < 134 → (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) k = true := block_join nj_246_7 nb_246_8
theorem nc_246 : ∀ k, 0 ≤ k → k < 134 → (dagCheckNodeF m_246 g_246 bds_246 134 cachedTrace_246 l_246) k = true := nj_246_8
theorem lb_246 : LowerBin m_246 s_246 g_246 10 :=
  lowerDagF (forest := f_246) (links := l_246) (count := 134) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_246 sub_246 gl_246
    (by simpa only [cachedTrace_eq_246] using rc_246)
    (by simpa only [cachedTrace_eq_246] using nc_246)

theorem root_lb : LowerBin fullMask rootStock (canon fullMask 18446743181958556208) 10 := by
  exact lb_246

end PEqualNP.Outside.L_lib_23144_aux

namespace PEqualNP.Outside.L_lib_23144_aux.Rank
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

end PEqualNP.Outside.L_lib_23144_aux.Rank

namespace PEqualNP.Outside.L_lib_23144_aux.Rank
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def inp (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem not_two (C : Circuit) (fan : FanInTwo C)
    (hc : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
      (18446743181958556208 : Nat).testBit (tableIndex x)) :
    2 ≤ PEqualNP.NotBracket.notCount C := by
  obtain ⟨h,hm,hcap,ho⟩ := circuit_rank (n:=6) C fan
  have fall (x y : Fin 6 → Bool) (xy : x≤y)
      (hx : C.eval (List.ofFn x)=true) (hy : C.eval (List.ofFn y)=false) : h x<h y := by
    apply lt_of_le_of_ne (hm xy)
    intro same
    have bad := ho x y xy same C.output hx
    exact Bool.noConfusion (bad.symm.trans hy)
  have v37 : C.eval (List.ofFn (inp 4))=true := (hc _).trans (by decide +kernel)
  have v39 : C.eval (List.ofFn (inp 6))=false := (hc _).trans (by decide +kernel)
  have v55 : C.eval (List.ofFn (inp 22))=true := (hc _).trans (by decide +kernel)
  have v63 : C.eval (List.ofFn (inp 23))=false := (hc _).trans (by decide +kernel)
  have d1 := fall (inp 4) (inp 6) (by decide +kernel) v37 v39
  have middle := hm (show inp 6 ≤ inp 22 by decide +kernel)
  have d2 := fall (inp 22) (inp 23) (by decide +kernel) v55 v63
  have cap := hcap (inp 23)
  by_contra small
  have cases : PEqualNP.NotBracket.notCount C = 0 ∨ PEqualNP.NotBracket.notCount C = 1 := by omega
  rcases cases with z|z <;> simp [z] at cap <;> omega

end PEqualNP.Outside.L_lib_23144_aux.Rank

namespace PEqualNP.Outside.L_lib_23144_aux
open PEqualNP.CircuitLowerBounds

theorem cost_split_without_attribute (gs : List Gate) :
    binaryCost gs + PEqualNP.NotBracket.notCount ⟨gs, 0⟩ = gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    cases g with
    | mk op ins =>
      cases op <;> simp_all [binaryCost, isBinary, PEqualNP.NotBracket.notCount, List.filter_cons] <;> omega

open PEqualNP.MetaComplexity

theorem floor12 (C : Circuit) (fan : FanInTwo C)
    (hc : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
      (18446743181958556208 : Nat).testBit (tableIndex x)) : 12 ≤ C.size := by
  have binary := binaryCost_from_lowerBin 18446743181958556208 10 root_lb C fan hc
  have neg := PEqualNP.Outside.L_lib_23144_aux.Rank.not_two C fan hc
  have sum := cost_split_without_attribute C.gates
  change binaryCost C.gates + PEqualNP.NotBracket.notCount C = C.size at sum
  omega

end PEqualNP.Outside.L_lib_23144_aux

theorem PEqualNP.Outside.L_lib_23144 : ¬ (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743181958556208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  intro h
  obtain ⟨C, fan, size, hc⟩ := h
  have low := PEqualNP.Outside.L_lib_23144_aux.floor12 C fan hc
  omega
