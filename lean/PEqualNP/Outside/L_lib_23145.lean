import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_23145_aux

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

def m_31 : Nat := 0xa0000000a00
def s_31 : List Nat := [0x20000000200, 0xa00]
def g_31 : Nat := 0x20000000800
def bds_31 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_31 : KnownBin bds_31 := by intro b hb; simp [bds_31] at hb
theorem sub_31 : ∀ b ∈ bds_31, m_31 &&& b.1 = b.1 := by intro b hb; simp [bds_31] at hb
theorem gl_31 : ∀ b ∈ bds_31, canon b.1 g_31 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_31] at hb
def forestCodes_31_leaf_0 (j : Nat) : Nat := unpackF 0x3 3 (Nat.sub j 0)
def forestCodes_31 (j : Nat) : Nat := forceW j (fun q => forestCodes_31_leaf_0 q)
def f_31 (j : Nat) : Nat × Nat := forceW (forestCodes_31 j) (fun code => (Nat.shiftRight code 2, Nat.land code (Nat.sub (Nat.shiftLeft 1 2) 1)))
def linkIndex_31_leaf_0 (j : Nat) : Nat := unpackF 0x9 2 (Nat.sub j 0)
def linkIndex_31 (j : Nat) : Nat := forceW j (fun q => linkIndex_31_leaf_0 q)
def linkData_31_leaf_0 (j : Nat) : Nat := unpackF 0x3 3 (Nat.sub j 0)
def linkData_31 (j : Nat) : Nat := forceW j (fun q => linkData_31_leaf_0 q)
def l_31 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_31 linkData_31 1 2 2 p t))
set_option maxHeartbeats 0 in
theorem rc_31 : dagCheckRootsF m_31 g_31 bds_31 (dagRefF 1 (dagTraceF m_31 s_31 2 f_31) l_31 0) s_31 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_0 : treeBlockF 0 1 (dagCheckNodeF m_31 g_31 bds_31 1 (dagTraceF m_31 s_31 2 f_31) l_31) = true := by decide +kernel
theorem nc_31 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_31 g_31 bds_31 1 (dagTraceF m_31 s_31 2 f_31) l_31) k = true := (fun _ h1 h2 => treeBlockF_at nb_31_0 h1 h2)
theorem lb_31 : LowerBin m_31 s_31 g_31 3 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_31 sub_31 gl_31 rc_31 nc_31

def m_32 : Nat := 0xa0a00000000
def s_32 : List Nat := [0x20200000000, 0xa00000000]
def g_32 : Nat := 0x20800000000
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

def m_39 : Nat := 0x500000005000
def s_39 : List Nat := [0x100000001000, 0x5000]
def g_39 : Nat := 0x100000004000
def bds_39 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_39 : KnownBin bds_39 := by intro b hb; simp [bds_39] at hb
theorem sub_39 : ∀ b ∈ bds_39, m_39 &&& b.1 = b.1 := by intro b hb; simp [bds_39] at hb
theorem gl_39 : ∀ b ∈ bds_39, canon b.1 g_39 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_39] at hb
def forestCodes_39_leaf_0 (j : Nat) : Nat := unpackF 0x3 3 (Nat.sub j 0)
def forestCodes_39 (j : Nat) : Nat := forceW j (fun q => forestCodes_39_leaf_0 q)
def f_39 (j : Nat) : Nat × Nat := forceW (forestCodes_39 j) (fun code => (Nat.shiftRight code 2, Nat.land code (Nat.sub (Nat.shiftLeft 1 2) 1)))
def linkIndex_39_leaf_0 (j : Nat) : Nat := unpackF 0x9 2 (Nat.sub j 0)
def linkIndex_39 (j : Nat) : Nat := forceW j (fun q => linkIndex_39_leaf_0 q)
def linkData_39_leaf_0 (j : Nat) : Nat := unpackF 0x3 3 (Nat.sub j 0)
def linkData_39 (j : Nat) : Nat := forceW j (fun q => linkData_39_leaf_0 q)
def l_39 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_39 linkData_39 1 2 2 p t))
set_option maxHeartbeats 0 in
theorem rc_39 : dagCheckRootsF m_39 g_39 bds_39 (dagRefF 1 (dagTraceF m_39 s_39 2 f_39) l_39 0) s_39 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_0 : treeBlockF 0 1 (dagCheckNodeF m_39 g_39 bds_39 1 (dagTraceF m_39 s_39 2 f_39) l_39) = true := by decide +kernel
theorem nc_39 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_39 g_39 bds_39 1 (dagTraceF m_39 s_39 2 f_39) l_39) k = true := (fun _ h1 h2 => treeBlockF_at nb_39_0 h1 h2)
theorem lb_39 : LowerBin m_39 s_39 g_39 3 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_39 sub_39 gl_39 rc_39 nc_39

def m_43 : Nat := 0xa0000000a000
def s_43 : List Nat := [0x200000002000, 0xa000]
def g_43 : Nat := 0x200000008000
def bds_43 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_43 : KnownBin bds_43 := by intro b hb; simp [bds_43] at hb
theorem sub_43 : ∀ b ∈ bds_43, m_43 &&& b.1 = b.1 := by intro b hb; simp [bds_43] at hb
theorem gl_43 : ∀ b ∈ bds_43, canon b.1 g_43 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_43] at hb
def forestCodes_43_leaf_0 (j : Nat) : Nat := unpackF 0x3 3 (Nat.sub j 0)
def forestCodes_43 (j : Nat) : Nat := forceW j (fun q => forestCodes_43_leaf_0 q)
def f_43 (j : Nat) : Nat × Nat := forceW (forestCodes_43 j) (fun code => (Nat.shiftRight code 2, Nat.land code (Nat.sub (Nat.shiftLeft 1 2) 1)))
def linkIndex_43_leaf_0 (j : Nat) : Nat := unpackF 0x9 2 (Nat.sub j 0)
def linkIndex_43 (j : Nat) : Nat := forceW j (fun q => linkIndex_43_leaf_0 q)
def linkData_43_leaf_0 (j : Nat) : Nat := unpackF 0x3 3 (Nat.sub j 0)
def linkData_43 (j : Nat) : Nat := forceW j (fun q => linkData_43_leaf_0 q)
def l_43 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_43 linkData_43 1 2 2 p t))
set_option maxHeartbeats 0 in
theorem rc_43 : dagCheckRootsF m_43 g_43 bds_43 (dagRefF 1 (dagTraceF m_43 s_43 2 f_43) l_43 0) s_43 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_0 : treeBlockF 0 1 (dagCheckNodeF m_43 g_43 bds_43 1 (dagTraceF m_43 s_43 2 f_43) l_43) = true := by decide +kernel
theorem nc_43 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_43 g_43 bds_43 1 (dagTraceF m_43 s_43 2 f_43) l_43) k = true := (fun _ h1 h2 => treeBlockF_at nb_43_0 h1 h2)
theorem lb_43 : LowerBin m_43 s_43 g_43 3 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_43 sub_43 gl_43 rc_43 nc_43

def m_86 : Nat := 0xf000f
def s_86 : List Nat := [0x50005, 0x30003, 0xf]
def g_86 : Nat := 0x50003
def bds_86 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_86 : KnownBin bds_86 := by intro b hb; simp [bds_86] at hb
theorem sub_86 : ∀ b ∈ bds_86, m_86 &&& b.1 = b.1 := by intro b hb; simp [bds_86] at hb
theorem gl_86 : ∀ b ∈ bds_86, canon b.1 g_86 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_86] at hb
def forestCodes_86_leaf_0 (j : Nat) : Nat := unpackF 0x7 4 (Nat.sub j 0)
def forestCodes_86 (j : Nat) : Nat := forceW j (fun q => forestCodes_86_leaf_0 q)
def f_86 (j : Nat) : Nat × Nat := forceW (forestCodes_86 j) (fun code => (Nat.shiftRight code 3, Nat.land code (Nat.sub (Nat.shiftLeft 1 3) 1)))
def linkIndex_86_leaf_0 (j : Nat) : Nat := unpackF 0x9 2 (Nat.sub j 0)
def linkIndex_86 (j : Nat) : Nat := forceW j (fun q => linkIndex_86_leaf_0 q)
def linkData_86_leaf_0 (j : Nat) : Nat := unpackF 0x7 4 (Nat.sub j 0)
def linkData_86 (j : Nat) : Nat := forceW j (fun q => linkData_86_leaf_0 q)
def l_86 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_86 linkData_86 1 3 2 p t))
set_option maxHeartbeats 0 in
theorem rc_86 : dagCheckRootsF m_86 g_86 bds_86 (dagRefF 1 (dagTraceF m_86 s_86 2 f_86) l_86 0) s_86 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_86_0 : treeBlockF 0 1 (dagCheckNodeF m_86 g_86 bds_86 1 (dagTraceF m_86 s_86 2 f_86) l_86) = true := by decide +kernel
theorem nc_86 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_86 g_86 bds_86 1 (dagTraceF m_86 s_86 2 f_86) l_86) k = true := (fun _ h1 h2 => treeBlockF_at nb_86_0 h1 h2)
theorem lb_86 : LowerBin m_86 s_86 g_86 3 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_86 sub_86 gl_86 rc_86 nc_86

def m_97 : Nat := 0xf000f00
def s_97 : List Nat := [0x5000500, 0x3000300, 0xf00]
def g_97 : Nat := 0x5000300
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

def m_103 : Nat := 0x55005500
def s_103 : List Nat := [0x11001100, 0x5000500, 0x5500]
def g_103 : Nat := 0x5001100
def bds_103 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_103 : KnownBin bds_103 := by intro b hb; simp [bds_103] at hb
theorem sub_103 : ∀ b ∈ bds_103, m_103 &&& b.1 = b.1 := by intro b hb; simp [bds_103] at hb
theorem gl_103 : ∀ b ∈ bds_103, canon b.1 g_103 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_103] at hb
def forestCodes_103_leaf_0 (j : Nat) : Nat := unpackF 0x7 4 (Nat.sub j 0)
def forestCodes_103 (j : Nat) : Nat := forceW j (fun q => forestCodes_103_leaf_0 q)
def f_103 (j : Nat) : Nat × Nat := forceW (forestCodes_103 j) (fun code => (Nat.shiftRight code 3, Nat.land code (Nat.sub (Nat.shiftLeft 1 3) 1)))
def linkIndex_103_leaf_0 (j : Nat) : Nat := unpackF 0x9 2 (Nat.sub j 0)
def linkIndex_103 (j : Nat) : Nat := forceW j (fun q => linkIndex_103_leaf_0 q)
def linkData_103_leaf_0 (j : Nat) : Nat := unpackF 0x7 4 (Nat.sub j 0)
def linkData_103 (j : Nat) : Nat := forceW j (fun q => linkData_103_leaf_0 q)
def l_103 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_103 linkData_103 1 3 2 p t))
set_option maxHeartbeats 0 in
theorem rc_103 : dagCheckRootsF m_103 g_103 bds_103 (dagRefF 1 (dagTraceF m_103 s_103 2 f_103) l_103 0) s_103 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_103_0 : treeBlockF 0 1 (dagCheckNodeF m_103 g_103 bds_103 1 (dagTraceF m_103 s_103 2 f_103) l_103) = true := by decide +kernel
theorem nc_103 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_103 g_103 bds_103 1 (dagTraceF m_103 s_103 2 f_103) l_103) k = true := (fun _ h1 h2 => treeBlockF_at nb_103_0 h1 h2)
theorem lb_103 : LowerBin m_103 s_103 g_103 3 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_103 sub_103 gl_103 rc_103 nc_103

def m_117 : Nat := 0xa0a00000a0a
def s_117 : List Nat := [0x20200000202, 0xa0000000a, 0xa0a]
def g_117 : Nat := 0x20800000808
def bds_117 : List (Nat × List Nat × Nat × Nat) := [(m_31, s_31, 3, g_31)]
theorem kn_117 : KnownBin bds_117 := by
  intro b hb; simp only [bds_117, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_31

theorem sub_117 : ∀ b ∈ bds_117, m_117 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_117, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_117 : ∀ b ∈ bds_117, canon b.1 g_117 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_117, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_117 (_ : Nat) : Nat := 0
def f_117 (j : Nat) : Nat × Nat := forceW (forestCodes_117 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_117_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_117 (j : Nat) : Nat := forceW j (fun q => linkIndex_117_leaf_0 q)
def linkData_117 (_ : Nat) : Nat := 0
def l_117 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_117 linkData_117 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_117 : dagCheckRootsF m_117 g_117 bds_117 (dagRefF 0 (dagTraceF m_117 s_117 3 f_117) l_117 0) s_117 3 = true := by decide +kernel
theorem nc_117 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_117 g_117 bds_117 0 (dagTraceF m_117 s_117 3 f_117) l_117) k = true := by omega
theorem lb_117 : LowerBin m_117 s_117 g_117 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_117 sub_117 gl_117 rc_117 nc_117

def m_119 : Nat := 0xf0000000f00
def s_119 : List Nat := [0x50000000500, 0x30000000300, 0xf00]
def g_119 : Nat := 0x70000000c00
def bds_119 : List (Nat × List Nat × Nat × Nat) := [(m_31, s_31, 3, g_31)]
theorem kn_119 : KnownBin bds_119 := by
  intro b hb; simp only [bds_119, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_31

theorem sub_119 : ∀ b ∈ bds_119, m_119 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_119, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_119 : ∀ b ∈ bds_119, canon b.1 g_119 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_119, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_119 (_ : Nat) : Nat := 0
def f_119 (j : Nat) : Nat × Nat := forceW (forestCodes_119 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_119_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_119 (j : Nat) : Nat := forceW j (fun q => linkIndex_119_leaf_0 q)
def linkData_119 (_ : Nat) : Nat := 0
def l_119 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_119 linkData_119 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_119 : dagCheckRootsF m_119 g_119 bds_119 (dagRefF 0 (dagTraceF m_119 s_119 3 f_119) l_119 0) s_119 3 = true := by decide +kernel
theorem nc_119 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_119 g_119 bds_119 0 (dagTraceF m_119 s_119 3 f_119) l_119) k = true := by omega
theorem lb_119 : LowerBin m_119 s_119 g_119 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_119 sub_119 gl_119 rc_119 nc_119

def m_120 : Nat := 0xf0f00000000
def s_120 : List Nat := [0x50500000000, 0x30300000000, 0xf00000000]
def g_120 : Nat := 0x70c00000000
def bds_120 : List (Nat × List Nat × Nat × Nat) := [(m_32, s_32, 3, g_32)]
theorem kn_120 : KnownBin bds_120 := by
  intro b hb; simp only [bds_120, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_32

theorem sub_120 : ∀ b ∈ bds_120, m_120 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_120, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_120 : ∀ b ∈ bds_120, canon b.1 g_120 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_120, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_120 (_ : Nat) : Nat := 0
def f_120 (j : Nat) : Nat × Nat := forceW (forestCodes_120 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_120_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_120 (j : Nat) : Nat := forceW j (fun q => linkIndex_120_leaf_0 q)
def linkData_120 (_ : Nat) : Nat := 0
def l_120 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_120 linkData_120 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_120 : dagCheckRootsF m_120 g_120 bds_120 (dagRefF 0 (dagTraceF m_120 s_120 3 f_120) l_120 0) s_120 3 = true := by decide +kernel
theorem nc_120 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_120 g_120 bds_120 0 (dagTraceF m_120 s_120 3 f_120) l_120) k = true := by omega
theorem lb_120 : LowerBin m_120 s_120 g_120 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_120 sub_120 gl_120 rc_120 nc_120

def m_125 : Nat := 0x505000005050
def s_125 : List Nat := [0x101000001010, 0x5000000050, 0x5050]
def g_125 : Nat := 0x100000004040
def bds_125 : List (Nat × List Nat × Nat × Nat) := [(m_39, s_39, 3, g_39)]
theorem kn_125 : KnownBin bds_125 := by
  intro b hb; simp only [bds_125, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_39

theorem sub_125 : ∀ b ∈ bds_125, m_125 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_125, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_125 : ∀ b ∈ bds_125, canon b.1 g_125 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_125, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_125 (_ : Nat) : Nat := 0
def f_125 (j : Nat) : Nat × Nat := forceW (forestCodes_125 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_125_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_125 (j : Nat) : Nat := forceW j (fun q => linkIndex_125_leaf_0 q)
def linkData_125 (_ : Nat) : Nat := 0
def l_125 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_125 linkData_125 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_125 : dagCheckRootsF m_125 g_125 bds_125 (dagRefF 0 (dagTraceF m_125 s_125 3 f_125) l_125 0) s_125 3 = true := by decide +kernel
theorem nc_125 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_125 g_125 bds_125 0 (dagTraceF m_125 s_125 3 f_125) l_125) k = true := by omega
theorem lb_125 : LowerBin m_125 s_125 g_125 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_125 sub_125 gl_125 rc_125 nc_125

def m_126 : Nat := 0x550000005500
def s_126 : List Nat := [0x110000001100, 0x50000000500, 0x5500]
def g_126 : Nat := 0x150000004400
def bds_126 : List (Nat × List Nat × Nat × Nat) := [(m_39, s_39, 3, g_39)]
theorem kn_126 : KnownBin bds_126 := by
  intro b hb; simp only [bds_126, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_39

theorem sub_126 : ∀ b ∈ bds_126, m_126 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_126, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_126 : ∀ b ∈ bds_126, canon b.1 g_126 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_126, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_126 (_ : Nat) : Nat := 0
def f_126 (j : Nat) : Nat × Nat := forceW (forestCodes_126 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_126_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_126 (j : Nat) : Nat := forceW j (fun q => linkIndex_126_leaf_0 q)
def linkData_126 (_ : Nat) : Nat := 0
def l_126 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_126 linkData_126 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_126 : dagCheckRootsF m_126 g_126 bds_126 (dagRefF 0 (dagTraceF m_126 s_126 3 f_126) l_126 0) s_126 3 = true := by decide +kernel
theorem nc_126 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_126 g_126 bds_126 0 (dagTraceF m_126 s_126 3 f_126) l_126) k = true := by omega
theorem lb_126 : LowerBin m_126 s_126 g_126 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_126 sub_126 gl_126 rc_126 nc_126

def m_129 : Nat := 0xa0a00000a0a0
def s_129 : List Nat := [0x202000002020, 0xa0000000a0, 0xa0a0]
def g_129 : Nat := 0x200000008080
def bds_129 : List (Nat × List Nat × Nat × Nat) := [(m_43, s_43, 3, g_43)]
theorem kn_129 : KnownBin bds_129 := by
  intro b hb; simp only [bds_129, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_43

theorem sub_129 : ∀ b ∈ bds_129, m_129 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_129, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_129 : ∀ b ∈ bds_129, canon b.1 g_129 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_129, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_129 (_ : Nat) : Nat := 0
def f_129 (j : Nat) : Nat × Nat := forceW (forestCodes_129 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_129_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_129 (j : Nat) : Nat := forceW j (fun q => linkIndex_129_leaf_0 q)
def linkData_129 (_ : Nat) : Nat := 0
def l_129 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_129 linkData_129 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_129 : dagCheckRootsF m_129 g_129 bds_129 (dagRefF 0 (dagTraceF m_129 s_129 3 f_129) l_129 0) s_129 3 = true := by decide +kernel
theorem nc_129 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_129 g_129 bds_129 0 (dagTraceF m_129 s_129 3 f_129) l_129) k = true := by omega
theorem lb_129 : LowerBin m_129 s_129 g_129 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_129 sub_129 gl_129 rc_129 nc_129

def m_130 : Nat := 0xaa000000aa00
def s_130 : List Nat := [0x220000002200, 0xa0000000a00, 0xaa00]
def g_130 : Nat := 0x220000008800
def bds_130 : List (Nat × List Nat × Nat × Nat) := [(m_31, s_31, 3, g_31)]
theorem kn_130 : KnownBin bds_130 := by
  intro b hb; simp only [bds_130, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_31

theorem sub_130 : ∀ b ∈ bds_130, m_130 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_130, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_130 : ∀ b ∈ bds_130, canon b.1 g_130 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_130, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_130 (_ : Nat) : Nat := 0
def f_130 (j : Nat) : Nat × Nat := forceW (forestCodes_130 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_130_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_130 (j : Nat) : Nat := forceW j (fun q => linkIndex_130_leaf_0 q)
def linkData_130 (_ : Nat) : Nat := 0
def l_130 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_130 linkData_130 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_130 : dagCheckRootsF m_130 g_130 bds_130 (dagRefF 0 (dagTraceF m_130 s_130 2 f_130) l_130 0) s_130 2 = true := by decide +kernel
theorem nc_130 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_130 g_130 bds_130 0 (dagTraceF m_130 s_130 2 f_130) l_130) k = true := by omega
theorem lb_130 : LowerBin m_130 s_130 g_130 3 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_130 sub_130 gl_130 rc_130 nc_130

def m_131 : Nat := 0xaaaa00000000
def s_131 : List Nat := [0x222200000000, 0xa0a00000000, 0xaa00000000]
def g_131 : Nat := 0x220800000000
def bds_131 : List (Nat × List Nat × Nat × Nat) := [(m_32, s_32, 3, g_32)]
theorem kn_131 : KnownBin bds_131 := by
  intro b hb; simp only [bds_131, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_32

theorem sub_131 : ∀ b ∈ bds_131, m_131 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_131, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_131 : ∀ b ∈ bds_131, canon b.1 g_131 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_131, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_131 (_ : Nat) : Nat := 0
def f_131 (j : Nat) : Nat × Nat := forceW (forestCodes_131 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_131_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_131 (j : Nat) : Nat := forceW j (fun q => linkIndex_131_leaf_0 q)
def linkData_131 (_ : Nat) : Nat := 0
def l_131 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_131 linkData_131 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_131 : dagCheckRootsF m_131 g_131 bds_131 (dagRefF 0 (dagTraceF m_131 s_131 3 f_131) l_131 0) s_131 3 = true := by decide +kernel
theorem nc_131 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_131 g_131 bds_131 0 (dagTraceF m_131 s_131 3 f_131) l_131) k = true := by omega
theorem lb_131 : LowerBin m_131 s_131 g_131 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_131 sub_131 gl_131 rc_131 nc_131

def m_141 : Nat := 0xf000f00000000
def s_141 : List Nat := [0x5000500000000, 0x3000300000000, 0xf00000000]
def g_141 : Nat := 0x5000300000000
def bds_141 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_141 : KnownBin bds_141 := by intro b hb; simp [bds_141] at hb
theorem sub_141 : ∀ b ∈ bds_141, m_141 &&& b.1 = b.1 := by intro b hb; simp [bds_141] at hb
theorem gl_141 : ∀ b ∈ bds_141, canon b.1 g_141 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_141] at hb
def forestCodes_141_leaf_0 (j : Nat) : Nat := unpackF 0x7 4 (Nat.sub j 0)
def forestCodes_141 (j : Nat) : Nat := forceW j (fun q => forestCodes_141_leaf_0 q)
def f_141 (j : Nat) : Nat × Nat := forceW (forestCodes_141 j) (fun code => (Nat.shiftRight code 3, Nat.land code (Nat.sub (Nat.shiftLeft 1 3) 1)))
def linkIndex_141_leaf_0 (j : Nat) : Nat := unpackF 0x9 2 (Nat.sub j 0)
def linkIndex_141 (j : Nat) : Nat := forceW j (fun q => linkIndex_141_leaf_0 q)
def linkData_141_leaf_0 (j : Nat) : Nat := unpackF 0x7 4 (Nat.sub j 0)
def linkData_141 (j : Nat) : Nat := forceW j (fun q => linkData_141_leaf_0 q)
def l_141 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_141 linkData_141 1 3 2 p t))
set_option maxHeartbeats 0 in
theorem rc_141 : dagCheckRootsF m_141 g_141 bds_141 (dagRefF 1 (dagTraceF m_141 s_141 2 f_141) l_141 0) s_141 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_141_0 : treeBlockF 0 1 (dagCheckNodeF m_141 g_141 bds_141 1 (dagTraceF m_141 s_141 2 f_141) l_141) = true := by decide +kernel
theorem nc_141 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_141 g_141 bds_141 1 (dagTraceF m_141 s_141 2 f_141) l_141) k = true := (fun _ h1 h2 => treeBlockF_at nb_141_0 h1 h2)
theorem lb_141 : LowerBin m_141 s_141 g_141 3 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_141 sub_141 gl_141 rc_141 nc_141

def m_145 : Nat := 0x44004400440044
def s_145 : List Nat := [0x4000400040004, 0x4400000044, 0x440044]
def g_145 : Nat := 0x400400044
def bds_145 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_145 : KnownBin bds_145 := by intro b hb; simp [bds_145] at hb
theorem sub_145 : ∀ b ∈ bds_145, m_145 &&& b.1 = b.1 := by intro b hb; simp [bds_145] at hb
theorem gl_145 : ∀ b ∈ bds_145, canon b.1 g_145 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_145] at hb
def forestCodes_145_leaf_0 (j : Nat) : Nat := unpackF 0x7 4 (Nat.sub j 0)
def forestCodes_145 (j : Nat) : Nat := forceW j (fun q => forestCodes_145_leaf_0 q)
def f_145 (j : Nat) : Nat × Nat := forceW (forestCodes_145 j) (fun code => (Nat.shiftRight code 3, Nat.land code (Nat.sub (Nat.shiftLeft 1 3) 1)))
def linkIndex_145_leaf_0 (j : Nat) : Nat := unpackF 0x9 2 (Nat.sub j 0)
def linkIndex_145 (j : Nat) : Nat := forceW j (fun q => linkIndex_145_leaf_0 q)
def linkData_145_leaf_0 (j : Nat) : Nat := unpackF 0x7 4 (Nat.sub j 0)
def linkData_145 (j : Nat) : Nat := forceW j (fun q => linkData_145_leaf_0 q)
def l_145 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_145 linkData_145 1 3 2 p t))
set_option maxHeartbeats 0 in
theorem rc_145 : dagCheckRootsF m_145 g_145 bds_145 (dagRefF 1 (dagTraceF m_145 s_145 2 f_145) l_145 0) s_145 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_145_0 : treeBlockF 0 1 (dagCheckNodeF m_145 g_145 bds_145 1 (dagTraceF m_145 s_145 2 f_145) l_145) = true := by decide +kernel
theorem nc_145 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_145 g_145 bds_145 1 (dagTraceF m_145 s_145 2 f_145) l_145) k = true := (fun _ h1 h2 => treeBlockF_at nb_145_0 h1 h2)
theorem lb_145 : LowerBin m_145 s_145 g_145 3 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_145 sub_145 gl_145 rc_145 nc_145

def m_146 : Nat := 0x50005000500050
def s_146 : List Nat := [0x10001000100010, 0x5000000050, 0x500050]
def g_146 : Nat := 0x10000000500040
def bds_146 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_146 : KnownBin bds_146 := by intro b hb; simp [bds_146] at hb
theorem sub_146 : ∀ b ∈ bds_146, m_146 &&& b.1 = b.1 := by intro b hb; simp [bds_146] at hb
theorem gl_146 : ∀ b ∈ bds_146, canon b.1 g_146 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_146] at hb
def forestCodes_146_leaf_0 (j : Nat) : Nat := unpackF 0x7 4 (Nat.sub j 0)
def forestCodes_146 (j : Nat) : Nat := forceW j (fun q => forestCodes_146_leaf_0 q)
def f_146 (j : Nat) : Nat × Nat := forceW (forestCodes_146 j) (fun code => (Nat.shiftRight code 3, Nat.land code (Nat.sub (Nat.shiftLeft 1 3) 1)))
def linkIndex_146_leaf_0 (j : Nat) : Nat := unpackF 0x9 2 (Nat.sub j 0)
def linkIndex_146 (j : Nat) : Nat := forceW j (fun q => linkIndex_146_leaf_0 q)
def linkData_146_leaf_0 (j : Nat) : Nat := unpackF 0x7 4 (Nat.sub j 0)
def linkData_146 (j : Nat) : Nat := forceW j (fun q => linkData_146_leaf_0 q)
def l_146 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_146 linkData_146 1 3 2 p t))
set_option maxHeartbeats 0 in
theorem rc_146 : dagCheckRootsF m_146 g_146 bds_146 (dagRefF 1 (dagTraceF m_146 s_146 2 f_146) l_146 0) s_146 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_146_0 : treeBlockF 0 1 (dagCheckNodeF m_146 g_146 bds_146 1 (dagTraceF m_146 s_146 2 f_146) l_146) = true := by decide +kernel
theorem nc_146 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_146 g_146 bds_146 1 (dagTraceF m_146 s_146 2 f_146) l_146) k = true := (fun _ h1 h2 => treeBlockF_at nb_146_0 h1 h2)
theorem lb_146 : LowerBin m_146 s_146 g_146 3 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_146 sub_146 gl_146 rc_146 nc_146

def m_148 : Nat := 0x55005500000000
def s_148 : List Nat := [0x11001100000000, 0x5000500000000, 0x5500000000]
def g_148 : Nat := 0x10000400000000
def bds_148 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_148 : KnownBin bds_148 := by intro b hb; simp [bds_148] at hb
theorem sub_148 : ∀ b ∈ bds_148, m_148 &&& b.1 = b.1 := by intro b hb; simp [bds_148] at hb
theorem gl_148 : ∀ b ∈ bds_148, canon b.1 g_148 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_148] at hb
def forestCodes_148_leaf_0 (j : Nat) : Nat := unpackF 0x7278e4c0213ac2c5848108d09e2134083e50f0a1a041b082e24902098007 15 (Nat.sub j 0)
def forestCodes_148_leaf_1 (j : Nat) : Nat := unpackF 0xa5fa8f0295dc3cb860149e80c50140a4610be29e042b 15 (Nat.sub j 16)
def forestCodes_148_node_0 (j : Nat) : Nat := Bool.rec (forestCodes_148_leaf_1 j) (forestCodes_148_leaf_0 j) (Nat.blt j 16)
def forestCodes_148 (j : Nat) : Nat := forceW j (fun q => forestCodes_148_node_0 q)
def f_148 (j : Nat) : Nat × Nat := forceW (forestCodes_148 j) (fun code => (Nat.shiftRight code 10, Nat.land code (Nat.sub (Nat.shiftLeft 1 10) 1)))
def linkIndex_148_leaf_0 (j : Nat) : Nat := unpackF 0xb854aa150994c2611288441e4e1703443801 9 (Nat.sub j 0)
def linkIndex_148_leaf_1 (j : Nat) : Nat := unpackF 0x1e1f0747a1d0d96c36192c0e02e370 9 (Nat.sub j 16)
def linkIndex_148_node_0 (j : Nat) : Nat := Bool.rec (linkIndex_148_leaf_1 j) (linkIndex_148_leaf_0 j) (Nat.blt j 16)
def linkIndex_148 (j : Nat) : Nat := forceW j (fun q => linkIndex_148_node_0 q)
def linkData_148_leaf_0 (j : Nat) : Nat := unpackF 0x286820404926d2fca57649e691c82f8056d09d4119c1f2036305c2098007 15 (Nat.sub j 0)
def linkData_148_leaf_1 (j : Nat) : Nat := unpackF 0x1a4e351e603cb861506280a44388a78f4f1c98302c584894f109a183c 15 (Nat.sub j 16)
def linkData_148_node_0 (j : Nat) : Nat := Bool.rec (linkData_148_leaf_1 j) (linkData_148_leaf_0 j) (Nat.blt j 16)
def linkData_148 (j : Nat) : Nat := forceW j (fun q => linkData_148_node_0 q)
def l_148 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_148 linkData_148 4 10 5 p t))
set_option maxHeartbeats 0 in
theorem rc_148 : dagCheckRootsF m_148 g_148 bds_148 (dagRefF 28 (dagTraceF m_148 s_148 4 f_148) l_148 0) s_148 4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_148_0 : treeBlockF 0 16 (dagCheckNodeF m_148 g_148 bds_148 28 (dagTraceF m_148 s_148 4 f_148) l_148) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_148_1 : treeBlockF 16 28 (dagCheckNodeF m_148 g_148 bds_148 28 (dagTraceF m_148 s_148 4 f_148) l_148) = true := by decide +kernel
theorem nj_148_1 : ∀ k, 0 ≤ k → k < 28 → (dagCheckNodeF m_148 g_148 bds_148 28 (dagTraceF m_148 s_148 4 f_148) l_148) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_148_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_148_1 h1 h2)
theorem nc_148 : ∀ k, 0 ≤ k → k < 28 → (dagCheckNodeF m_148 g_148 bds_148 28 (dagTraceF m_148 s_148 4 f_148) l_148) k = true := nj_148_1
theorem lb_148 : LowerBin m_148 s_148 g_148 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_148 sub_148 gl_148 rc_148 nc_148

def m_152 : Nat := 0xaa00aa00000000
def s_152 : List Nat := [0x22002200000000, 0xa000a00000000, 0xaa00000000]
def g_152 : Nat := 0x2a000800000000
def bds_152 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_152 : KnownBin bds_152 := by intro b hb; simp [bds_152] at hb
theorem sub_152 : ∀ b ∈ bds_152, m_152 &&& b.1 = b.1 := by intro b hb; simp [bds_152] at hb
theorem gl_152 : ∀ b ∈ bds_152, canon b.1 g_152 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_152] at hb
def forestCodes_152_leaf_0 (j : Nat) : Nat := unpackF 0x7 4 (Nat.sub j 0)
def forestCodes_152 (j : Nat) : Nat := forceW j (fun q => forestCodes_152_leaf_0 q)
def f_152 (j : Nat) : Nat × Nat := forceW (forestCodes_152 j) (fun code => (Nat.shiftRight code 3, Nat.land code (Nat.sub (Nat.shiftLeft 1 3) 1)))
def linkIndex_152_leaf_0 (j : Nat) : Nat := unpackF 0x9 2 (Nat.sub j 0)
def linkIndex_152 (j : Nat) : Nat := forceW j (fun q => linkIndex_152_leaf_0 q)
def linkData_152_leaf_0 (j : Nat) : Nat := unpackF 0x7 4 (Nat.sub j 0)
def linkData_152 (j : Nat) : Nat := forceW j (fun q => linkData_152_leaf_0 q)
def l_152 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_152 linkData_152 1 3 2 p t))
set_option maxHeartbeats 0 in
theorem rc_152 : dagCheckRootsF m_152 g_152 bds_152 (dagRefF 1 (dagTraceF m_152 s_152 2 f_152) l_152 0) s_152 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_152_0 : treeBlockF 0 1 (dagCheckNodeF m_152 g_152 bds_152 1 (dagTraceF m_152 s_152 2 f_152) l_152) = true := by decide +kernel
theorem nc_152 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_152 g_152 bds_152 1 (dagTraceF m_152 s_152 2 f_152) l_152) k = true := (fun _ h1 h2 => treeBlockF_at nb_152_0 h1 h2)
theorem lb_152 : LowerBin m_152 s_152 g_152 3 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_152 sub_152 gl_152 rc_152 nc_152

def m_153 : Nat := 0xcc000000cc0000
def s_153 : List Nat := [0x44000000440000, 0xc0000000c0000, 0xcc0000]
def g_153 : Nat := 0x8000000c80000
def bds_153 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_153 : KnownBin bds_153 := by intro b hb; simp [bds_153] at hb
theorem sub_153 : ∀ b ∈ bds_153, m_153 &&& b.1 = b.1 := by intro b hb; simp [bds_153] at hb
theorem gl_153 : ∀ b ∈ bds_153, canon b.1 g_153 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_153] at hb
def forestCodes_153_leaf_0 (j : Nat) : Nat := unpackF 0x7 4 (Nat.sub j 0)
def forestCodes_153 (j : Nat) : Nat := forceW j (fun q => forestCodes_153_leaf_0 q)
def f_153 (j : Nat) : Nat × Nat := forceW (forestCodes_153 j) (fun code => (Nat.shiftRight code 3, Nat.land code (Nat.sub (Nat.shiftLeft 1 3) 1)))
def linkIndex_153_leaf_0 (j : Nat) : Nat := unpackF 0x9 2 (Nat.sub j 0)
def linkIndex_153 (j : Nat) : Nat := forceW j (fun q => linkIndex_153_leaf_0 q)
def linkData_153_leaf_0 (j : Nat) : Nat := unpackF 0x7 4 (Nat.sub j 0)
def linkData_153 (j : Nat) : Nat := forceW j (fun q => linkData_153_leaf_0 q)
def l_153 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_153 linkData_153 1 3 2 p t))
set_option maxHeartbeats 0 in
theorem rc_153 : dagCheckRootsF m_153 g_153 bds_153 (dagRefF 1 (dagTraceF m_153 s_153 2 f_153) l_153 0) s_153 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_153_0 : treeBlockF 0 1 (dagCheckNodeF m_153 g_153 bds_153 1 (dagTraceF m_153 s_153 2 f_153) l_153) = true := by decide +kernel
theorem nc_153 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_153 g_153 bds_153 1 (dagTraceF m_153 s_153 2 f_153) l_153) k = true := (fun _ h1 h2 => treeBlockF_at nb_153_0 h1 h2)
theorem lb_153 : LowerBin m_153 s_153 g_153 3 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_153 sub_153 gl_153 rc_153 nc_153

def m_157 : Nat := 0xff000000000000
def s_157 : List Nat := [0x55000000000000, 0x33000000000000, 0xf000000000000]
def g_157 : Nat := 0x3a000000000000
def bds_157 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_157 : KnownBin bds_157 := by intro b hb; simp [bds_157] at hb
theorem sub_157 : ∀ b ∈ bds_157, m_157 &&& b.1 = b.1 := by intro b hb; simp [bds_157] at hb
theorem gl_157 : ∀ b ∈ bds_157, canon b.1 g_157 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_157] at hb
def forestCodes_157_leaf_0 (j : Nat) : Nat := unpackF 0x7 4 (Nat.sub j 0)
def forestCodes_157 (j : Nat) : Nat := forceW j (fun q => forestCodes_157_leaf_0 q)
def f_157 (j : Nat) : Nat × Nat := forceW (forestCodes_157 j) (fun code => (Nat.shiftRight code 3, Nat.land code (Nat.sub (Nat.shiftLeft 1 3) 1)))
def linkIndex_157_leaf_0 (j : Nat) : Nat := unpackF 0x9 2 (Nat.sub j 0)
def linkIndex_157 (j : Nat) : Nat := forceW j (fun q => linkIndex_157_leaf_0 q)
def linkData_157_leaf_0 (j : Nat) : Nat := unpackF 0x7 4 (Nat.sub j 0)
def linkData_157 (j : Nat) : Nat := forceW j (fun q => linkData_157_leaf_0 q)
def l_157 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_157 linkData_157 1 3 2 p t))
set_option maxHeartbeats 0 in
theorem rc_157 : dagCheckRootsF m_157 g_157 bds_157 (dagRefF 1 (dagTraceF m_157 s_157 2 f_157) l_157 0) s_157 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_157_0 : treeBlockF 0 1 (dagCheckNodeF m_157 g_157 bds_157 1 (dagTraceF m_157 s_157 2 f_157) l_157) = true := by decide +kernel
theorem nc_157 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_157 g_157 bds_157 1 (dagTraceF m_157 s_157 2 f_157) l_157) k = true := (fun _ h1 h2 => treeBlockF_at nb_157_0 h1 h2)
theorem lb_157 : LowerBin m_157 s_157 g_157 3 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_157 sub_157 gl_157 rc_157 nc_157

def m_160 : Nat := 0x300030003000300
def s_160 : List Nat := [0x100010001000100, 0x30000000300, 0x3000300]
def g_160 : Nat := 0x100000001000300
def bds_160 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_160 : KnownBin bds_160 := by intro b hb; simp [bds_160] at hb
theorem sub_160 : ∀ b ∈ bds_160, m_160 &&& b.1 = b.1 := by intro b hb; simp [bds_160] at hb
theorem gl_160 : ∀ b ∈ bds_160, canon b.1 g_160 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_160] at hb
def forestCodes_160_leaf_0 (j : Nat) : Nat := unpackF 0x7 4 (Nat.sub j 0)
def forestCodes_160 (j : Nat) : Nat := forceW j (fun q => forestCodes_160_leaf_0 q)
def f_160 (j : Nat) : Nat × Nat := forceW (forestCodes_160 j) (fun code => (Nat.shiftRight code 3, Nat.land code (Nat.sub (Nat.shiftLeft 1 3) 1)))
def linkIndex_160_leaf_0 (j : Nat) : Nat := unpackF 0x9 2 (Nat.sub j 0)
def linkIndex_160 (j : Nat) : Nat := forceW j (fun q => linkIndex_160_leaf_0 q)
def linkData_160_leaf_0 (j : Nat) : Nat := unpackF 0x7 4 (Nat.sub j 0)
def linkData_160 (j : Nat) : Nat := forceW j (fun q => linkData_160_leaf_0 q)
def l_160 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_160 linkData_160 1 3 2 p t))
set_option maxHeartbeats 0 in
theorem rc_160 : dagCheckRootsF m_160 g_160 bds_160 (dagRefF 1 (dagTraceF m_160 s_160 2 f_160) l_160 0) s_160 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_160_0 : treeBlockF 0 1 (dagCheckNodeF m_160 g_160 bds_160 1 (dagTraceF m_160 s_160 2 f_160) l_160) = true := by decide +kernel
theorem nc_160 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_160 g_160 bds_160 1 (dagTraceF m_160 s_160 2 f_160) l_160) k = true := (fun _ h1 h2 => treeBlockF_at nb_160_0 h1 h2)
theorem lb_160 : LowerBin m_160 s_160 g_160 3 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_160 sub_160 gl_160 rc_160 nc_160

def m_161 : Nat := 0x303030300000000
def s_161 : List Nat := [0x101010100000000, 0x3000300000000, 0x30300000000]
def g_161 : Nat := 0x101000300000000
def bds_161 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_161 : KnownBin bds_161 := by intro b hb; simp [bds_161] at hb
theorem sub_161 : ∀ b ∈ bds_161, m_161 &&& b.1 = b.1 := by intro b hb; simp [bds_161] at hb
theorem gl_161 : ∀ b ∈ bds_161, canon b.1 g_161 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_161] at hb
def forestCodes_161_leaf_0 (j : Nat) : Nat := unpackF 0x7 4 (Nat.sub j 0)
def forestCodes_161 (j : Nat) : Nat := forceW j (fun q => forestCodes_161_leaf_0 q)
def f_161 (j : Nat) : Nat × Nat := forceW (forestCodes_161 j) (fun code => (Nat.shiftRight code 3, Nat.land code (Nat.sub (Nat.shiftLeft 1 3) 1)))
def linkIndex_161_leaf_0 (j : Nat) : Nat := unpackF 0x9 2 (Nat.sub j 0)
def linkIndex_161 (j : Nat) : Nat := forceW j (fun q => linkIndex_161_leaf_0 q)
def linkData_161_leaf_0 (j : Nat) : Nat := unpackF 0x7 4 (Nat.sub j 0)
def linkData_161 (j : Nat) : Nat := forceW j (fun q => linkData_161_leaf_0 q)
def l_161 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_161 linkData_161 1 3 2 p t))
set_option maxHeartbeats 0 in
theorem rc_161 : dagCheckRootsF m_161 g_161 bds_161 (dagRefF 1 (dagTraceF m_161 s_161 2 f_161) l_161 0) s_161 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_161_0 : treeBlockF 0 1 (dagCheckNodeF m_161 g_161 bds_161 1 (dagTraceF m_161 s_161 2 f_161) l_161) = true := by decide +kernel
theorem nc_161 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_161 g_161 bds_161 1 (dagTraceF m_161 s_161 2 f_161) l_161) k = true := (fun _ h1 h2 => treeBlockF_at nb_161_0 h1 h2)
theorem lb_161 : LowerBin m_161 s_161 g_161 3 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_161 sub_161 gl_161 rc_161 nc_161

def m_165 : Nat := 0xa000a000a000a00
def s_165 : List Nat := [0x200020002000200, 0xa0000000a00, 0xa000a00]
def g_165 : Nat := 0x20002000a000800
def bds_165 : List (Nat × List Nat × Nat × Nat) := [(m_31, s_31, 3, g_31)]
theorem kn_165 : KnownBin bds_165 := by
  intro b hb; simp only [bds_165, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_31

theorem sub_165 : ∀ b ∈ bds_165, m_165 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_165, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_165 : ∀ b ∈ bds_165, canon b.1 g_165 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_165, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_165 (_ : Nat) : Nat := 0
def f_165 (j : Nat) : Nat × Nat := forceW (forestCodes_165 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_165_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_165 (j : Nat) : Nat := forceW j (fun q => linkIndex_165_leaf_0 q)
def linkData_165 (_ : Nat) : Nat := 0
def l_165 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_165 linkData_165 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_165 : dagCheckRootsF m_165 g_165 bds_165 (dagRefF 0 (dagTraceF m_165 s_165 3 f_165) l_165 0) s_165 3 = true := by decide +kernel
theorem nc_165 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_165 g_165 bds_165 0 (dagTraceF m_165 s_165 3 f_165) l_165) k = true := by omega
theorem lb_165 : LowerBin m_165 s_165 g_165 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_165 sub_165 gl_165 rc_165 nc_165

def m_167 : Nat := 0xa0a0a0a00000000
def s_167 : List Nat := [0x202020200000000, 0xa000a00000000, 0xa0a00000000]
def g_167 : Nat := 0x20a020800000000
def bds_167 : List (Nat × List Nat × Nat × Nat) := [(m_32, s_32, 3, g_32)]
theorem kn_167 : KnownBin bds_167 := by
  intro b hb; simp only [bds_167, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_32

theorem sub_167 : ∀ b ∈ bds_167, m_167 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_167, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_167 : ∀ b ∈ bds_167, canon b.1 g_167 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_167, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_167 (_ : Nat) : Nat := 0
def f_167 (j : Nat) : Nat × Nat := forceW (forestCodes_167 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_167_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_167 (j : Nat) : Nat := forceW j (fun q => linkIndex_167_leaf_0 q)
def linkData_167 (_ : Nat) : Nat := 0
def l_167 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_167 linkData_167 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_167 : dagCheckRootsF m_167 g_167 bds_167 (dagRefF 0 (dagTraceF m_167 s_167 3 f_167) l_167 0) s_167 3 = true := by decide +kernel
theorem nc_167 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_167 g_167 bds_167 0 (dagTraceF m_167 s_167 3 f_167) l_167) k = true := by omega
theorem lb_167 : LowerBin m_167 s_167 g_167 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_167 sub_167 gl_167 rc_167 nc_167

def m_168 : Nat := 0xc000c000c000c00
def s_168 : List Nat := [0x400040004000400, 0xc0000000c00, 0xc000c00]
def g_168 : Nat := 0x40008000c00
def bds_168 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_168 : KnownBin bds_168 := by intro b hb; simp [bds_168] at hb
theorem sub_168 : ∀ b ∈ bds_168, m_168 &&& b.1 = b.1 := by intro b hb; simp [bds_168] at hb
theorem gl_168 : ∀ b ∈ bds_168, canon b.1 g_168 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_168] at hb
def forestCodes_168_leaf_0 (j : Nat) : Nat := unpackF 0x7 4 (Nat.sub j 0)
def forestCodes_168 (j : Nat) : Nat := forceW j (fun q => forestCodes_168_leaf_0 q)
def f_168 (j : Nat) : Nat × Nat := forceW (forestCodes_168 j) (fun code => (Nat.shiftRight code 3, Nat.land code (Nat.sub (Nat.shiftLeft 1 3) 1)))
def linkIndex_168_leaf_0 (j : Nat) : Nat := unpackF 0x9 2 (Nat.sub j 0)
def linkIndex_168 (j : Nat) : Nat := forceW j (fun q => linkIndex_168_leaf_0 q)
def linkData_168_leaf_0 (j : Nat) : Nat := unpackF 0x7 4 (Nat.sub j 0)
def linkData_168 (j : Nat) : Nat := forceW j (fun q => linkData_168_leaf_0 q)
def l_168 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_168 linkData_168 1 3 2 p t))
set_option maxHeartbeats 0 in
theorem rc_168 : dagCheckRootsF m_168 g_168 bds_168 (dagRefF 1 (dagTraceF m_168 s_168 2 f_168) l_168 0) s_168 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_168_0 : treeBlockF 0 1 (dagCheckNodeF m_168 g_168 bds_168 1 (dagTraceF m_168 s_168 2 f_168) l_168) = true := by decide +kernel
theorem nc_168 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_168 g_168 bds_168 1 (dagTraceF m_168 s_168 2 f_168) l_168) k = true := (fun _ h1 h2 => treeBlockF_at nb_168_0 h1 h2)
theorem lb_168 : LowerBin m_168 s_168 g_168 3 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_168 sub_168 gl_168 rc_168 nc_168

def m_170 : Nat := 0xc0c0c0c00000000
def s_170 : List Nat := [0x404040400000000, 0xc000c00000000, 0xc0c00000000]
def g_170 : Nat := 0x8040c00000000
def bds_170 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_170 : KnownBin bds_170 := by intro b hb; simp [bds_170] at hb
theorem sub_170 : ∀ b ∈ bds_170, m_170 &&& b.1 = b.1 := by intro b hb; simp [bds_170] at hb
theorem gl_170 : ∀ b ∈ bds_170, canon b.1 g_170 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_170] at hb
def forestCodes_170_leaf_0 (j : Nat) : Nat := unpackF 0x7 4 (Nat.sub j 0)
def forestCodes_170 (j : Nat) : Nat := forceW j (fun q => forestCodes_170_leaf_0 q)
def f_170 (j : Nat) : Nat × Nat := forceW (forestCodes_170 j) (fun code => (Nat.shiftRight code 3, Nat.land code (Nat.sub (Nat.shiftLeft 1 3) 1)))
def linkIndex_170_leaf_0 (j : Nat) : Nat := unpackF 0x9 2 (Nat.sub j 0)
def linkIndex_170 (j : Nat) : Nat := forceW j (fun q => linkIndex_170_leaf_0 q)
def linkData_170_leaf_0 (j : Nat) : Nat := unpackF 0x7 4 (Nat.sub j 0)
def linkData_170 (j : Nat) : Nat := forceW j (fun q => linkData_170_leaf_0 q)
def l_170 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_170 linkData_170 1 3 2 p t))
set_option maxHeartbeats 0 in
theorem rc_170 : dagCheckRootsF m_170 g_170 bds_170 (dagRefF 1 (dagTraceF m_170 s_170 2 f_170) l_170 0) s_170 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_170_0 : treeBlockF 0 1 (dagCheckNodeF m_170 g_170 bds_170 1 (dagTraceF m_170 s_170 2 f_170) l_170) = true := by decide +kernel
theorem nc_170 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_170 g_170 bds_170 1 (dagTraceF m_170 s_170 2 f_170) l_170) k = true := (fun _ h1 h2 => treeBlockF_at nb_170_0 h1 h2)
theorem lb_170 : LowerBin m_170 s_170 g_170 3 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_170 sub_170 gl_170 rc_170 nc_170

def m_172 : Nat := 0xf000f0000000000
def s_172 : List Nat := [0x500050000000000, 0x300030000000000, 0xf0000000000]
def g_172 : Nat := 0x200070000000000
def bds_172 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_172 : KnownBin bds_172 := by intro b hb; simp [bds_172] at hb
theorem sub_172 : ∀ b ∈ bds_172, m_172 &&& b.1 = b.1 := by intro b hb; simp [bds_172] at hb
theorem gl_172 : ∀ b ∈ bds_172, canon b.1 g_172 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_172] at hb
def forestCodes_172_leaf_0 (j : Nat) : Nat := unpackF 0x7 4 (Nat.sub j 0)
def forestCodes_172 (j : Nat) : Nat := forceW j (fun q => forestCodes_172_leaf_0 q)
def f_172 (j : Nat) : Nat × Nat := forceW (forestCodes_172 j) (fun code => (Nat.shiftRight code 3, Nat.land code (Nat.sub (Nat.shiftLeft 1 3) 1)))
def linkIndex_172_leaf_0 (j : Nat) : Nat := unpackF 0x9 2 (Nat.sub j 0)
def linkIndex_172 (j : Nat) : Nat := forceW j (fun q => linkIndex_172_leaf_0 q)
def linkData_172_leaf_0 (j : Nat) : Nat := unpackF 0x7 4 (Nat.sub j 0)
def linkData_172 (j : Nat) : Nat := forceW j (fun q => linkData_172_leaf_0 q)
def l_172 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_172 linkData_172 1 3 2 p t))
set_option maxHeartbeats 0 in
theorem rc_172 : dagCheckRootsF m_172 g_172 bds_172 (dagRefF 1 (dagTraceF m_172 s_172 2 f_172) l_172 0) s_172 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_172_0 : treeBlockF 0 1 (dagCheckNodeF m_172 g_172 bds_172 1 (dagTraceF m_172 s_172 2 f_172) l_172) = true := by decide +kernel
theorem nc_172 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_172 g_172 bds_172 1 (dagTraceF m_172 s_172 2 f_172) l_172) k = true := (fun _ h1 h2 => treeBlockF_at nb_172_0 h1 h2)
theorem lb_172 : LowerBin m_172 s_172 g_172 3 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_172 sub_172 gl_172 rc_172 nc_172

def m_175 : Nat := 0x1100110011001100
def s_175 : List Nat := [0x100010001000100, 0x110000001100, 0x11001100]
def g_175 : Nat := 0x100000001001100
def bds_175 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_175 : KnownBin bds_175 := by intro b hb; simp [bds_175] at hb
theorem sub_175 : ∀ b ∈ bds_175, m_175 &&& b.1 = b.1 := by intro b hb; simp [bds_175] at hb
theorem gl_175 : ∀ b ∈ bds_175, canon b.1 g_175 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_175] at hb
def forestCodes_175_leaf_0 (j : Nat) : Nat := unpackF 0x7 4 (Nat.sub j 0)
def forestCodes_175 (j : Nat) : Nat := forceW j (fun q => forestCodes_175_leaf_0 q)
def f_175 (j : Nat) : Nat × Nat := forceW (forestCodes_175 j) (fun code => (Nat.shiftRight code 3, Nat.land code (Nat.sub (Nat.shiftLeft 1 3) 1)))
def linkIndex_175_leaf_0 (j : Nat) : Nat := unpackF 0x9 2 (Nat.sub j 0)
def linkIndex_175 (j : Nat) : Nat := forceW j (fun q => linkIndex_175_leaf_0 q)
def linkData_175_leaf_0 (j : Nat) : Nat := unpackF 0x7 4 (Nat.sub j 0)
def linkData_175 (j : Nat) : Nat := forceW j (fun q => linkData_175_leaf_0 q)
def l_175 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_175 linkData_175 1 3 2 p t))
set_option maxHeartbeats 0 in
theorem rc_175 : dagCheckRootsF m_175 g_175 bds_175 (dagRefF 1 (dagTraceF m_175 s_175 2 f_175) l_175 0) s_175 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_175_0 : treeBlockF 0 1 (dagCheckNodeF m_175 g_175 bds_175 1 (dagTraceF m_175 s_175 2 f_175) l_175) = true := by decide +kernel
theorem nc_175 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_175 g_175 bds_175 1 (dagTraceF m_175 s_175 2 f_175) l_175) k = true := (fun _ h1 h2 => treeBlockF_at nb_175_0 h1 h2)
theorem lb_175 : LowerBin m_175 s_175 g_175 3 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_175 sub_175 gl_175 rc_175 nc_175

def m_176 : Nat := 0x1111111100000000
def s_176 : List Nat := [0x101010100000000, 0x11001100000000, 0x111100000000]
def g_176 : Nat := 0x101001100000000
def bds_176 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_176 : KnownBin bds_176 := by intro b hb; simp [bds_176] at hb
theorem sub_176 : ∀ b ∈ bds_176, m_176 &&& b.1 = b.1 := by intro b hb; simp [bds_176] at hb
theorem gl_176 : ∀ b ∈ bds_176, canon b.1 g_176 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_176] at hb
def forestCodes_176_leaf_0 (j : Nat) : Nat := unpackF 0x7 4 (Nat.sub j 0)
def forestCodes_176 (j : Nat) : Nat := forceW j (fun q => forestCodes_176_leaf_0 q)
def f_176 (j : Nat) : Nat × Nat := forceW (forestCodes_176 j) (fun code => (Nat.shiftRight code 3, Nat.land code (Nat.sub (Nat.shiftLeft 1 3) 1)))
def linkIndex_176_leaf_0 (j : Nat) : Nat := unpackF 0x9 2 (Nat.sub j 0)
def linkIndex_176 (j : Nat) : Nat := forceW j (fun q => linkIndex_176_leaf_0 q)
def linkData_176_leaf_0 (j : Nat) : Nat := unpackF 0x7 4 (Nat.sub j 0)
def linkData_176 (j : Nat) : Nat := forceW j (fun q => linkData_176_leaf_0 q)
def l_176 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_176 linkData_176 1 3 2 p t))
set_option maxHeartbeats 0 in
theorem rc_176 : dagCheckRootsF m_176 g_176 bds_176 (dagRefF 1 (dagTraceF m_176 s_176 2 f_176) l_176 0) s_176 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_176_0 : treeBlockF 0 1 (dagCheckNodeF m_176 g_176 bds_176 1 (dagTraceF m_176 s_176 2 f_176) l_176) = true := by decide +kernel
theorem nc_176 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_176 g_176 bds_176 1 (dagTraceF m_176 s_176 2 f_176) l_176) k = true := (fun _ h1 h2 => treeBlockF_at nb_176_0 h1 h2)
theorem lb_176 : LowerBin m_176 s_176 g_176 3 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_176 sub_176 gl_176 rc_176 nc_176

def m_185 : Nat := 0x4400440044004400
def s_185 : List Nat := [0x400040004000400, 0x440000004400, 0x44004400]
def g_185 : Nat := 0x40040004400
def bds_185 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_185 : KnownBin bds_185 := by intro b hb; simp [bds_185] at hb
theorem sub_185 : ∀ b ∈ bds_185, m_185 &&& b.1 = b.1 := by intro b hb; simp [bds_185] at hb
theorem gl_185 : ∀ b ∈ bds_185, canon b.1 g_185 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_185] at hb
def forestCodes_185_leaf_0 (j : Nat) : Nat := unpackF 0x7 4 (Nat.sub j 0)
def forestCodes_185 (j : Nat) : Nat := forceW j (fun q => forestCodes_185_leaf_0 q)
def f_185 (j : Nat) : Nat × Nat := forceW (forestCodes_185 j) (fun code => (Nat.shiftRight code 3, Nat.land code (Nat.sub (Nat.shiftLeft 1 3) 1)))
def linkIndex_185_leaf_0 (j : Nat) : Nat := unpackF 0x9 2 (Nat.sub j 0)
def linkIndex_185 (j : Nat) : Nat := forceW j (fun q => linkIndex_185_leaf_0 q)
def linkData_185_leaf_0 (j : Nat) : Nat := unpackF 0x7 4 (Nat.sub j 0)
def linkData_185 (j : Nat) : Nat := forceW j (fun q => linkData_185_leaf_0 q)
def l_185 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_185 linkData_185 1 3 2 p t))
set_option maxHeartbeats 0 in
theorem rc_185 : dagCheckRootsF m_185 g_185 bds_185 (dagRefF 1 (dagTraceF m_185 s_185 2 f_185) l_185 0) s_185 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_185_0 : treeBlockF 0 1 (dagCheckNodeF m_185 g_185 bds_185 1 (dagTraceF m_185 s_185 2 f_185) l_185) = true := by decide +kernel
theorem nc_185 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_185 g_185 bds_185 1 (dagTraceF m_185 s_185 2 f_185) l_185) k = true := (fun _ h1 h2 => treeBlockF_at nb_185_0 h1 h2)
theorem lb_185 : LowerBin m_185 s_185 g_185 3 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_185 sub_185 gl_185 rc_185 nc_185

def m_188 : Nat := 0x5000500050005000
def s_188 : List Nat := [0x1000100010001000, 0x500000005000, 0x50005000]
def g_188 : Nat := 0x1000100050004000
def bds_188 : List (Nat × List Nat × Nat × Nat) := [(m_39, s_39, 3, g_39)]
theorem kn_188 : KnownBin bds_188 := by
  intro b hb; simp only [bds_188, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_39

theorem sub_188 : ∀ b ∈ bds_188, m_188 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_188, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_188 : ∀ b ∈ bds_188, canon b.1 g_188 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_188, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_188 (_ : Nat) : Nat := 0
def f_188 (j : Nat) : Nat × Nat := forceW (forestCodes_188 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_188_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_188 (j : Nat) : Nat := forceW j (fun q => linkIndex_188_leaf_0 q)
def linkData_188 (_ : Nat) : Nat := 0
def l_188 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_188 linkData_188 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_188 : dagCheckRootsF m_188 g_188 bds_188 (dagRefF 0 (dagTraceF m_188 s_188 3 f_188) l_188 0) s_188 3 = true := by decide +kernel
theorem nc_188 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_188 g_188 bds_188 0 (dagTraceF m_188 s_188 3 f_188) l_188) k = true := by omega
theorem lb_188 : LowerBin m_188 s_188 g_188 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_188 sub_188 gl_188 rc_188 nc_188

def m_192 : Nat := 0x5500550000000000
def s_192 : List Nat := [0x1100110000000000, 0x500050000000000, 0x550000000000]
def g_192 : Nat := 0x1000150000000000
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

def m_206 : Nat := 0xff00ff
def s_206 : List Nat := [0x550055, 0x330033, 0xf000f, 0xff]
def g_206 : Nat := 0x50033
def bds_206 : List (Nat × List Nat × Nat × Nat) := [(m_86, s_86, 3, g_86)]
theorem kn_206 : KnownBin bds_206 := by
  intro b hb; simp only [bds_206, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_86

theorem sub_206 : ∀ b ∈ bds_206, m_206 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_206, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_206 : ∀ b ∈ bds_206, canon b.1 g_206 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_206, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_206 (_ : Nat) : Nat := 0
def f_206 (j : Nat) : Nat × Nat := forceW (forestCodes_206 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_206_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_206 (j : Nat) : Nat := forceW j (fun q => linkIndex_206_leaf_0 q)
def linkData_206 (_ : Nat) : Nat := 0
def l_206 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_206 linkData_206 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_206 : dagCheckRootsF m_206 g_206 bds_206 (dagRefF 0 (dagTraceF m_206 s_206 3 f_206) l_206 0) s_206 3 = true := by decide +kernel
theorem nc_206 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_206 g_206 bds_206 0 (dagTraceF m_206 s_206 3 f_206) l_206) k = true := by omega
theorem lb_206 : LowerBin m_206 s_206 g_206 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_206 sub_206 gl_206 rc_206 nc_206

def m_216 : Nat := 0xf0f00000f0f
def s_216 : List Nat := [0x50500000505, 0x30300000303, 0xf0000000f, 0xf0f]
def g_216 : Nat := 0x70c00000c0c
def bds_216 : List (Nat × List Nat × Nat × Nat) := [(m_117, s_117, 4, g_117)]
theorem kn_216 : KnownBin bds_216 := by
  intro b hb; simp only [bds_216, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_117

theorem sub_216 : ∀ b ∈ bds_216, m_216 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_216, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_216 : ∀ b ∈ bds_216, canon b.1 g_216 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_216, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_216 (_ : Nat) : Nat := 0
def f_216 (j : Nat) : Nat × Nat := forceW (forestCodes_216 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_216_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_216 (j : Nat) : Nat := forceW j (fun q => linkIndex_216_leaf_0 q)
def linkData_216 (_ : Nat) : Nat := 0
def l_216 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_216 linkData_216 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_216 : dagCheckRootsF m_216 g_216 bds_216 (dagRefF 0 (dagTraceF m_216 s_216 4 f_216) l_216 0) s_216 4 = true := by decide +kernel
theorem nc_216 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_216 g_216 bds_216 0 (dagTraceF m_216 s_216 4 f_216) l_216) k = true := by omega
theorem lb_216 : LowerBin m_216 s_216 g_216 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_216 sub_216 gl_216 rc_216 nc_216

def m_218 : Nat := 0x555500005555
def s_218 : List Nat := [0x111100001111, 0x50500000505, 0x5500000055, 0x5555]
def g_218 : Nat := 0x150400004444
def bds_218 : List (Nat × List Nat × Nat × Nat) := [(m_125, s_125, 4, g_125)]
theorem kn_218 : KnownBin bds_218 := by
  intro b hb; simp only [bds_218, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_125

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
theorem rc_218 : dagCheckRootsF m_218 g_218 bds_218 (dagRefF 0 (dagTraceF m_218 s_218 4 f_218) l_218 0) s_218 4 = true := by decide +kernel
theorem nc_218 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_218 g_218 bds_218 0 (dagTraceF m_218 s_218 4 f_218) l_218) k = true := by omega
theorem lb_218 : LowerBin m_218 s_218 g_218 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_218 sub_218 gl_218 rc_218 nc_218

def m_219 : Nat := 0xaaaa0000aaaa
def s_219 : List Nat := [0x222200002222, 0xa0a00000a0a, 0xaa000000aa, 0xaaaa]
def g_219 : Nat := 0x220800008888
def bds_219 : List (Nat × List Nat × Nat × Nat) := [(m_117, s_117, 4, g_117), (m_129, s_129, 4, g_129), (m_131, s_131, 4, g_131), (m_130, s_130, 3, g_130), (m_31, s_31, 3, g_31)]
theorem kn_219 : KnownBin bds_219 := by
  intro b hb; simp only [bds_219, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl
  · exact lb_117
  · exact lb_129
  · exact lb_131
  · exact lb_130
  · exact lb_31

theorem sub_219 : ∀ b ∈ bds_219, m_219 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_219, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_219 : ∀ b ∈ bds_219, canon b.1 g_219 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_219, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def forestCodes_219_leaf_0 (j : Nat) : Nat := unpackF 0xf 5 (Nat.sub j 0)
def forestCodes_219 (j : Nat) : Nat := forceW j (fun q => forestCodes_219_leaf_0 q)
def f_219 (j : Nat) : Nat × Nat := forceW (forestCodes_219 j) (fun code => (Nat.shiftRight code 4, Nat.land code (Nat.sub (Nat.shiftLeft 1 4) 1)))
def linkIndex_219_leaf_0 (j : Nat) : Nat := unpackF 0x9 2 (Nat.sub j 0)
def linkIndex_219 (j : Nat) : Nat := forceW j (fun q => linkIndex_219_leaf_0 q)
def linkData_219_leaf_0 (j : Nat) : Nat := unpackF 0xf 5 (Nat.sub j 0)
def linkData_219 (j : Nat) : Nat := forceW j (fun q => linkData_219_leaf_0 q)
def l_219 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_219 linkData_219 1 4 2 p t))
set_option maxHeartbeats 0 in
theorem rc_219 : dagCheckRootsF m_219 g_219 bds_219 (dagRefF 1 (dagTraceF m_219 s_219 5 f_219) l_219 0) s_219 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_219_0 : treeBlockF 0 1 (dagCheckNodeF m_219 g_219 bds_219 1 (dagTraceF m_219 s_219 5 f_219) l_219) = true := by decide +kernel
theorem nc_219 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_219 g_219 bds_219 1 (dagTraceF m_219 s_219 5 f_219) l_219) k = true := (fun _ h1 h2 => treeBlockF_at nb_219_0 h1 h2)
theorem lb_219 : LowerBin m_219 s_219 g_219 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_219 sub_219 gl_219 rc_219 nc_219

def m_221 : Nat := 0xf0f00000f0f0
def s_221 : List Nat := [0x505000005050, 0x303000003030, 0xf0000000f0, 0xf0f0]
def g_221 : Nat := 0x30000000c0c0
def bds_221 : List (Nat × List Nat × Nat × Nat) := [(m_125, s_125, 4, g_125)]
theorem kn_221 : KnownBin bds_221 := by
  intro b hb; simp only [bds_221, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_125

theorem sub_221 : ∀ b ∈ bds_221, m_221 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_221, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_221 : ∀ b ∈ bds_221, canon b.1 g_221 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_221, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_221 (_ : Nat) : Nat := 0
def f_221 (j : Nat) : Nat × Nat := forceW (forestCodes_221 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_221_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_221 (j : Nat) : Nat := forceW j (fun q => linkIndex_221_leaf_0 q)
def linkData_221 (_ : Nat) : Nat := 0
def l_221 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_221 linkData_221 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_221 : dagCheckRootsF m_221 g_221 bds_221 (dagRefF 0 (dagTraceF m_221 s_221 3 f_221) l_221 0) s_221 3 = true := by decide +kernel
theorem nc_221 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_221 g_221 bds_221 0 (dagTraceF m_221 s_221 3 f_221) l_221) k = true := by omega
theorem lb_221 : LowerBin m_221 s_221 g_221 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_221 sub_221 gl_221 rc_221 nc_221

def m_222 : Nat := 0xff000000ff00
def s_222 : List Nat := [0x550000005500, 0x330000003300, 0xf0000000f00, 0xff00]
def g_222 : Nat := 0x37000000cc00
def bds_222 : List (Nat × List Nat × Nat × Nat) := [(m_119, s_119, 4, g_119)]
theorem kn_222 : KnownBin bds_222 := by
  intro b hb; simp only [bds_222, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_119

theorem sub_222 : ∀ b ∈ bds_222, m_222 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_222, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_222 : ∀ b ∈ bds_222, canon b.1 g_222 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_222, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_222 (_ : Nat) : Nat := 0
def f_222 (j : Nat) : Nat × Nat := forceW (forestCodes_222 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_222_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_222 (j : Nat) : Nat := forceW j (fun q => linkIndex_222_leaf_0 q)
def linkData_222 (_ : Nat) : Nat := 0
def l_222 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_222 linkData_222 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_222 : dagCheckRootsF m_222 g_222 bds_222 (dagRefF 0 (dagTraceF m_222 s_222 4 f_222) l_222 0) s_222 4 = true := by decide +kernel
theorem nc_222 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_222 g_222 bds_222 0 (dagTraceF m_222 s_222 4 f_222) l_222) k = true := by omega
theorem lb_222 : LowerBin m_222 s_222 g_222 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_222 sub_222 gl_222 rc_222 nc_222

def m_223 : Nat := 0xffff00000000
def s_223 : List Nat := [0x555500000000, 0x333300000000, 0xf0f00000000, 0xff00000000]
def g_223 : Nat := 0x370c00000000
def bds_223 : List (Nat × List Nat × Nat × Nat) := [(m_120, s_120, 4, g_120)]
theorem kn_223 : KnownBin bds_223 := by
  intro b hb; simp only [bds_223, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_120

theorem sub_223 : ∀ b ∈ bds_223, m_223 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_223, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_223 : ∀ b ∈ bds_223, canon b.1 g_223 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_223, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_223 (_ : Nat) : Nat := 0
def f_223 (j : Nat) : Nat × Nat := forceW (forestCodes_223 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_223_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_223 (j : Nat) : Nat := forceW j (fun q => linkIndex_223_leaf_0 q)
def linkData_223 (_ : Nat) : Nat := 0
def l_223 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_223 linkData_223 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_223 : dagCheckRootsF m_223 g_223 bds_223 (dagRefF 0 (dagTraceF m_223 s_223 4 f_223) l_223 0) s_223 4 = true := by decide +kernel
theorem nc_223 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_223 g_223 bds_223 0 (dagTraceF m_223 s_223 4 f_223) l_223) k = true := by omega
theorem lb_223 : LowerBin m_223 s_223 g_223 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_223 sub_223 gl_223 rc_223 nc_223

def m_226 : Nat := 0x55005500550055
def s_226 : List Nat := [0x11001100110011, 0x5000500050005, 0x5500000055, 0x550055]
def g_226 : Nat := 0x10000400500044
def bds_226 : List (Nat × List Nat × Nat × Nat) := [(m_148, s_148, 5, g_148)]
theorem kn_226 : KnownBin bds_226 := by
  intro b hb; simp only [bds_226, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_148

theorem sub_226 : ∀ b ∈ bds_226, m_226 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_226, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_226 : ∀ b ∈ bds_226, canon b.1 g_226 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_226, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_226 (_ : Nat) : Nat := 0
def f_226 (j : Nat) : Nat × Nat := forceW (forestCodes_226 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_226_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_226 (j : Nat) : Nat := forceW j (fun q => linkIndex_226_leaf_0 q)
def linkData_226 (_ : Nat) : Nat := 0
def l_226 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_226 linkData_226 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_226 : dagCheckRootsF m_226 g_226 bds_226 (dagRefF 0 (dagTraceF m_226 s_226 5 f_226) l_226 0) s_226 5 = true := by decide +kernel
theorem nc_226 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_226 g_226 bds_226 0 (dagTraceF m_226 s_226 5 f_226) l_226) k = true := by omega
theorem lb_226 : LowerBin m_226 s_226 g_226 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_226 sub_226 gl_226 rc_226 nc_226

def m_228 : Nat := 0xcc00cc00cc00cc
def s_228 : List Nat := [0x44004400440044, 0xc000c000c000c, 0xcc000000cc, 0xcc00cc]
def g_228 : Nat := 0x8000c00c800cc
def bds_228 : List (Nat × List Nat × Nat × Nat) := [(m_145, s_145, 3, g_145)]
theorem kn_228 : KnownBin bds_228 := by
  intro b hb; simp only [bds_228, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_145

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

def m_229 : Nat := 0xf000f000f000f0
def s_229 : List Nat := [0x50005000500050, 0x30003000300030, 0xf0000000f0, 0xf000f0]
def g_229 : Nat := 0x30000000f000c0
def bds_229 : List (Nat × List Nat × Nat × Nat) := [(m_146, s_146, 3, g_146)]
theorem kn_229 : KnownBin bds_229 := by
  intro b hb; simp only [bds_229, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_146

theorem sub_229 : ∀ b ∈ bds_229, m_229 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_229, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_229 : ∀ b ∈ bds_229, canon b.1 g_229 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_229, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_229 (_ : Nat) : Nat := 0
def f_229 (j : Nat) : Nat × Nat := forceW (forestCodes_229 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_229_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_229 (j : Nat) : Nat := forceW j (fun q => linkIndex_229_leaf_0 q)
def linkData_229 (_ : Nat) : Nat := 0
def l_229 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_229 linkData_229 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_229 : dagCheckRootsF m_229 g_229 bds_229 (dagRefF 0 (dagTraceF m_229 s_229 2 f_229) l_229 0) s_229 2 = true := by decide +kernel
theorem nc_229 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_229 g_229 bds_229 0 (dagTraceF m_229 s_229 2 f_229) l_229) k = true := by omega
theorem lb_229 : LowerBin m_229 s_229 g_229 3 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_229 sub_229 gl_229 rc_229 nc_229

def m_230 : Nat := 0xff000000ff0000
def s_230 : List Nat := [0x55000000550000, 0x33000000330000, 0xf0000000f0000, 0xff0000]
def g_230 : Nat := 0x3a000000fa0000
def bds_230 : List (Nat × List Nat × Nat × Nat) := [(m_153, s_153, 3, g_153)]
theorem kn_230 : KnownBin bds_230 := by
  intro b hb; simp only [bds_230, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_153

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

def m_231 : Nat := 0xff00ff00000000
def s_231 : List Nat := [0x55005500000000, 0x33003300000000, 0xf000f00000000, 0xff00000000]
def g_231 : Nat := 0x3a000c00000000
def bds_231 : List (Nat × List Nat × Nat × Nat) := [(m_148, s_148, 5, g_148)]
theorem kn_231 : KnownBin bds_231 := by
  intro b hb; simp only [bds_231, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_148

theorem sub_231 : ∀ b ∈ bds_231, m_231 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_231, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_231 : ∀ b ∈ bds_231, canon b.1 g_231 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_231, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_231 (_ : Nat) : Nat := 0
def f_231 (j : Nat) : Nat × Nat := forceW (forestCodes_231 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_231_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_231 (j : Nat) : Nat := forceW j (fun q => linkIndex_231_leaf_0 q)
def linkData_231 (_ : Nat) : Nat := 0
def l_231 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_231 linkData_231 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_231 : dagCheckRootsF m_231 g_231 bds_231 (dagRefF 0 (dagTraceF m_231 s_231 5 f_231) l_231 0) s_231 5 = true := by decide +kernel
theorem nc_231 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_231 g_231 bds_231 0 (dagTraceF m_231 s_231 5 f_231) l_231) k = true := by omega
theorem lb_231 : LowerBin m_231 s_231 g_231 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_231 sub_231 gl_231 rc_231 nc_231

def m_232 : Nat := 0x303030303030303
def s_232 : List Nat := [0x101010101010101, 0x3000300030003, 0x30300000303, 0x3030303]
def g_232 : Nat := 0x101000301010303
def bds_232 : List (Nat × List Nat × Nat × Nat) := [(m_160, s_160, 3, g_160)]
theorem kn_232 : KnownBin bds_232 := by
  intro b hb; simp only [bds_232, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_160

theorem sub_232 : ∀ b ∈ bds_232, m_232 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_232, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_232 : ∀ b ∈ bds_232, canon b.1 g_232 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_232, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_232 (_ : Nat) : Nat := 0
def f_232 (j : Nat) : Nat × Nat := forceW (forestCodes_232 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_232_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_232 (j : Nat) : Nat := forceW j (fun q => linkIndex_232_leaf_0 q)
def linkData_232 (_ : Nat) : Nat := 0
def l_232 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_232 linkData_232 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_232 : dagCheckRootsF m_232 g_232 bds_232 (dagRefF 0 (dagTraceF m_232 s_232 3 f_232) l_232 0) s_232 3 = true := by decide +kernel
theorem nc_232 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_232 g_232 bds_232 0 (dagTraceF m_232 s_232 3 f_232) l_232) k = true := by omega
theorem lb_232 : LowerBin m_232 s_232 g_232 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_232 sub_232 gl_232 rc_232 nc_232

def m_234 : Nat := 0xa0a0a0a0a0a0a0a
def s_234 : List Nat := [0x202020202020202, 0xa000a000a000a, 0xa0a00000a0a, 0xa0a0a0a]
def g_234 : Nat := 0x20a02080a0a0808
def bds_234 : List (Nat × List Nat × Nat × Nat) := [(m_117, s_117, 4, g_117)]
theorem kn_234 : KnownBin bds_234 := by
  intro b hb; simp only [bds_234, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_117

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
theorem rc_234 : dagCheckRootsF m_234 g_234 bds_234 (dagRefF 0 (dagTraceF m_234 s_234 4 f_234) l_234 0) s_234 4 = true := by decide +kernel
theorem nc_234 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_234 g_234 bds_234 0 (dagTraceF m_234 s_234 4 f_234) l_234) k = true := by omega
theorem lb_234 : LowerBin m_234 s_234 g_234 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_234 sub_234 gl_234 rc_234 nc_234

def m_235 : Nat := 0xc0c0c0c0c0c0c0c
def s_235 : List Nat := [0x404040404040404, 0xc000c000c000c, 0xc0c00000c0c, 0xc0c0c0c]
def g_235 : Nat := 0x8040c08080c0c
def bds_235 : List (Nat × List Nat × Nat × Nat) := [(m_168, s_168, 3, g_168)]
theorem kn_235 : KnownBin bds_235 := by
  intro b hb; simp only [bds_235, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_168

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
theorem rc_235 : dagCheckRootsF m_235 g_235 bds_235 (dagRefF 0 (dagTraceF m_235 s_235 3 f_235) l_235 0) s_235 3 = true := by decide +kernel
theorem nc_235 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_235 g_235 bds_235 0 (dagTraceF m_235 s_235 3 f_235) l_235) k = true := by omega
theorem lb_235 : LowerBin m_235 s_235 g_235 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_235 sub_235 gl_235 rc_235 nc_235

def m_236 : Nat := 0xf000f000f000f00
def s_236 : List Nat := [0x500050005000500, 0x300030003000300, 0xf0000000f00, 0xf000f00]
def g_236 : Nat := 0x20007000a000c00
def bds_236 : List (Nat × List Nat × Nat × Nat) := [(m_119, s_119, 4, g_119), (m_165, s_165, 4, g_165), (m_97, s_97, 3, g_97), (m_160, s_160, 3, g_160), (m_168, s_168, 3, g_168), (m_172, s_172, 3, g_172), (m_31, s_31, 3, g_31)]
theorem kn_236 : KnownBin bds_236 := by
  intro b hb; simp only [bds_236, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_119
  · exact lb_165
  · exact lb_97
  · exact lb_160
  · exact lb_168
  · exact lb_172
  · exact lb_31

theorem sub_236 : ∀ b ∈ bds_236, m_236 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_236, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_236 : ∀ b ∈ bds_236, canon b.1 g_236 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_236, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def forestCodes_236_leaf_0 (j : Nat) : Nat := unpackF 0x23462146363a21342d4020462434202e0423183a041f09360d3208440413000f 16 (Nat.sub j 0)
def forestCodes_236_leaf_1 (j : Nat) : Nat := unpackF 0x7d4004376a4669396929684a042f5b4a5846582e042b474a4d44453145210427 16 (Nat.sub j 16)
def forestCodes_236_leaf_2 (j : Nat) : Nat := unpackF 0x63b99400637052b8d3289440523043b 16 (Nat.sub j 32)
def forestCodes_236_node_0 (j : Nat) : Nat := Bool.rec (forestCodes_236_leaf_2 j) (forestCodes_236_leaf_1 j) (Nat.blt j 32)
def forestCodes_236_node_1 (j : Nat) : Nat := Bool.rec (forestCodes_236_node_0 j) (forestCodes_236_leaf_0 j) (Nat.blt j 16)
def forestCodes_236 (j : Nat) : Nat := forceW j (fun q => forestCodes_236_node_1 q)
def f_236 (j : Nat) : Nat × Nat := forceW (forestCodes_236 j) (fun code => (Nat.shiftRight code 10, Nat.land code (Nat.sub (Nat.shiftLeft 1 10) 1)))
def linkIndex_236_leaf_0 (j : Nat) : Nat := unpackF 0x681a0609805c5705851544101401003c4d207001 10 (Nat.sub j 0)
def linkIndex_236_leaf_1 (j : Nat) : Nat := unpackF 0xa4a90a4290a42549425094214806007c5f0695a0 10 (Nat.sub j 16)
def linkIndex_236_leaf_2 (j : Nat) : Nat := unpackF 0x341cc712c0700bc6d2b06b1 10 (Nat.sub j 32)
def linkIndex_236_node_0 (j : Nat) : Nat := Bool.rec (linkIndex_236_leaf_2 j) (linkIndex_236_leaf_1 j) (Nat.blt j 32)
def linkIndex_236_node_1 (j : Nat) : Nat := Bool.rec (linkIndex_236_node_0 j) (linkIndex_236_leaf_0 j) (Nat.blt j 16)
def linkIndex_236 (j : Nat) : Nat := forceW j (fun q => linkIndex_236_node_1 q)
def linkData_236_leaf_0 (j : Nat) : Nat := unpackF 0xd32113608449e3b9637912b8523803b7837642f542b40271c23141f0413000f 16 (Nat.sub j 0)
def linkData_236_leaf_1 (j : Nat) : Nat := unpackF 0x4d44534a4931452130201012363a241e2d4024343f46394631342846202e183a 16 (Nat.sub j 16)
def linkData_236_leaf_2 (j : Nat) : Nat := unpackF 0x8d3289444435693e0d357d403822764671396d29684a634a192e5c46582e3430 16 (Nat.sub j 32)
def linkData_236_leaf_3 (j : Nat) : Nat := unpackF 0x60398d3599403c21703d 16 (Nat.sub j 48)
def linkData_236_node_0 (j : Nat) : Nat := Bool.rec (linkData_236_leaf_1 j) (linkData_236_leaf_0 j) (Nat.blt j 16)
def linkData_236_node_1 (j : Nat) : Nat := Bool.rec (linkData_236_leaf_3 j) (linkData_236_leaf_2 j) (Nat.blt j 48)
def linkData_236_node_2 (j : Nat) : Nat := Bool.rec (linkData_236_node_1 j) (linkData_236_node_0 j) (Nat.blt j 32)
def linkData_236 (j : Nat) : Nat := forceW j (fun q => linkData_236_node_2 q)
def l_236 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_236 linkData_236 4 10 5 p t))
set_option maxHeartbeats 0 in
theorem rc_236 : dagCheckRootsF m_236 g_236 bds_236 (dagRefF 40 (dagTraceF m_236 s_236 6 f_236) l_236 0) s_236 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_236_0 : treeBlockF 0 16 (dagCheckNodeF m_236 g_236 bds_236 40 (dagTraceF m_236 s_236 6 f_236) l_236) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_236_1 : treeBlockF 16 32 (dagCheckNodeF m_236 g_236 bds_236 40 (dagTraceF m_236 s_236 6 f_236) l_236) = true := by decide +kernel
theorem nj_236_1 : ∀ k, 0 ≤ k → k < 32 → (dagCheckNodeF m_236 g_236 bds_236 40 (dagTraceF m_236 s_236 6 f_236) l_236) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_236_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_236_1 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_236_2 : treeBlockF 32 40 (dagCheckNodeF m_236 g_236 bds_236 40 (dagTraceF m_236 s_236 6 f_236) l_236) = true := by decide +kernel
theorem nj_236_2 : ∀ k, 0 ≤ k → k < 40 → (dagCheckNodeF m_236 g_236 bds_236 40 (dagTraceF m_236 s_236 6 f_236) l_236) k = true := block_join nj_236_1 (fun _ h1 h2 => treeBlockF_at nb_236_2 h1 h2)
theorem nc_236 : ∀ k, 0 ≤ k → k < 40 → (dagCheckNodeF m_236 g_236 bds_236 40 (dagTraceF m_236 s_236 6 f_236) l_236) k = true := nj_236_2
theorem lb_236 : LowerBin m_236 s_236 g_236 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_236 sub_236 gl_236 rc_236 nc_236

def m_238 : Nat := 0xf0f0f0f00000000
def s_238 : List Nat := [0x505050500000000, 0x303030300000000, 0xf000f00000000, 0xf0f00000000]
def g_238 : Nat := 0x20a070c00000000
def bds_238 : List (Nat × List Nat × Nat × Nat) := [(m_120, s_120, 4, g_120), (m_167, s_167, 4, g_167), (m_141, s_141, 3, g_141), (m_161, s_161, 3, g_161), (m_170, s_170, 3, g_170), (m_172, s_172, 3, g_172), (m_32, s_32, 3, g_32)]
theorem kn_238 : KnownBin bds_238 := by
  intro b hb; simp only [bds_238, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_120
  · exact lb_167
  · exact lb_141
  · exact lb_161
  · exact lb_170
  · exact lb_172
  · exact lb_32

theorem sub_238 : ∀ b ∈ bds_238, m_238 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_238, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_238 : ∀ b ∈ bds_238, canon b.1 g_238 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_238, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def forestCodes_238_leaf_0 (j : Nat) : Nat := unpackF 0x3e3438190523323d042b22352432204404231a3a041b0a360c3208440413000f 16 (Nat.sub j 0)
def forestCodes_238_leaf_1 (j : Nat) : Nat := unpackF 0x7c29052f6f4a6d466c19052b5f4a60445c3105273b463a464e3a3a3444403946 16 (Nat.sub j 16)
def forestCodes_238_leaf_2 (j : Nat) : Nat := unpackF 0x63b98400637053b8c4005377e467d4a 16 (Nat.sub j 32)
def forestCodes_238_node_0 (j : Nat) : Nat := Bool.rec (forestCodes_238_leaf_2 j) (forestCodes_238_leaf_1 j) (Nat.blt j 32)
def forestCodes_238_node_1 (j : Nat) : Nat := Bool.rec (forestCodes_238_node_0 j) (forestCodes_238_leaf_0 j) (Nat.blt j 16)
def forestCodes_238 (j : Nat) : Nat := forceW j (fun q => forestCodes_238_node_1 q)
def f_238 (j : Nat) : Nat × Nat := forceW (forestCodes_238 j) (fun code => (Nat.shiftRight code 10, Nat.land code (Nat.sub (Nat.shiftLeft 1 10) 1)))
def linkIndex_238_leaf_0 (j : Nat) : Nat := unpackF 0x6855554141501404c51244101401003c4d207001 10 (Nat.sub j 0)
def linkIndex_238_leaf_1 (j : Nat) : Nat := unpackF 0xa5290a42909524190231795e0781e0709c06c5b0 10 (Nat.sub j 16)
def linkIndex_238_leaf_2 (j : Nat) : Nat := unpackF 0x341cc712c06f1b4ad0b42d0 10 (Nat.sub j 32)
def linkIndex_238_node_0 (j : Nat) : Nat := Bool.rec (linkIndex_238_leaf_2 j) (linkIndex_238_leaf_1 j) (Nat.blt j 32)
def linkIndex_238_node_1 (j : Nat) : Nat := Bool.rec (linkIndex_238_node_0 j) (linkIndex_238_leaf_0 j) (Nat.blt j 16)
def linkIndex_238 (j : Nat) : Nat := forceW j (fun q => linkIndex_238_node_1 q)
def linkData_238_leaf_0 (j : Nat) : Nat := unpackF 0xc32123608449e3b9637913b8937792f692b592735232c2b1c23141b0413000f 16 (Nat.sub j 0)
def linkData_238_leaf_1 (j : Nat) : Nat := unpackF 0x282110114e3a3c1944403e34574652464a3441463819323d24322a3520441a3a 16 (Nat.sub j 16)
def linkData_238_leaf_2 (j : Nat) : Nat := unpackF 0xc3551228c408646814a30397c29774a714618296c194d306044674a49205c31 16 (Nat.sub j 32)
def linkData_238_leaf_3 (j : Nat) : Nat := unpackF 0x7539243555219840823e 16 (Nat.sub j 48)
def linkData_238_node_0 (j : Nat) : Nat := Bool.rec (linkData_238_leaf_1 j) (linkData_238_leaf_0 j) (Nat.blt j 16)
def linkData_238_node_1 (j : Nat) : Nat := Bool.rec (linkData_238_leaf_3 j) (linkData_238_leaf_2 j) (Nat.blt j 48)
def linkData_238_node_2 (j : Nat) : Nat := Bool.rec (linkData_238_node_1 j) (linkData_238_node_0 j) (Nat.blt j 32)
def linkData_238 (j : Nat) : Nat := forceW j (fun q => linkData_238_node_2 q)
def l_238 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_238 linkData_238 4 10 5 p t))
set_option maxHeartbeats 0 in
theorem rc_238 : dagCheckRootsF m_238 g_238 bds_238 (dagRefF 40 (dagTraceF m_238 s_238 6 f_238) l_238 0) s_238 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_238_0 : treeBlockF 0 16 (dagCheckNodeF m_238 g_238 bds_238 40 (dagTraceF m_238 s_238 6 f_238) l_238) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_238_1 : treeBlockF 16 32 (dagCheckNodeF m_238 g_238 bds_238 40 (dagTraceF m_238 s_238 6 f_238) l_238) = true := by decide +kernel
theorem nj_238_1 : ∀ k, 0 ≤ k → k < 32 → (dagCheckNodeF m_238 g_238 bds_238 40 (dagTraceF m_238 s_238 6 f_238) l_238) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_238_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_238_1 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_238_2 : treeBlockF 32 40 (dagCheckNodeF m_238 g_238 bds_238 40 (dagTraceF m_238 s_238 6 f_238) l_238) = true := by decide +kernel
theorem nj_238_2 : ∀ k, 0 ≤ k → k < 40 → (dagCheckNodeF m_238 g_238 bds_238 40 (dagTraceF m_238 s_238 6 f_238) l_238) k = true := block_join nj_238_1 (fun _ h1 h2 => treeBlockF_at nb_238_2 h1 h2)
theorem nc_238 : ∀ k, 0 ≤ k → k < 40 → (dagCheckNodeF m_238 g_238 bds_238 40 (dagTraceF m_238 s_238 6 f_238) l_238) k = true := nj_238_2
theorem lb_238 : LowerBin m_238 s_238 g_238 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_238 sub_238 gl_238 rc_238 nc_238

def m_244 : Nat := 0x3333333300000000
def s_244 : List Nat := [0x1111111100000000, 0x303030300000000, 0x33003300000000, 0x333300000000]
def g_244 : Nat := 0x101003300000000
def bds_244 : List (Nat × List Nat × Nat × Nat) := [(m_161, s_161, 3, g_161)]
theorem kn_244 : KnownBin bds_244 := by
  intro b hb; simp only [bds_244, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_161

theorem sub_244 : ∀ b ∈ bds_244, m_244 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_244, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_244 : ∀ b ∈ bds_244, canon b.1 g_244 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_244, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_244 (_ : Nat) : Nat := 0
def f_244 (j : Nat) : Nat × Nat := forceW (forestCodes_244 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_244_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_244 (j : Nat) : Nat := forceW j (fun q => linkIndex_244_leaf_0 q)
def linkData_244 (_ : Nat) : Nat := 0
def l_244 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_244 linkData_244 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_244 : dagCheckRootsF m_244 g_244 bds_244 (dagRefF 0 (dagTraceF m_244 s_244 3 f_244) l_244 0) s_244 3 = true := by decide +kernel
theorem nc_244 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_244 g_244 bds_244 0 (dagTraceF m_244 s_244 3 f_244) l_244) k = true := by omega
theorem lb_244 : LowerBin m_244 s_244 g_244 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_244 sub_244 gl_244 rc_244 nc_244

def m_246 : Nat := 0x5050505050505050
def s_246 : List Nat := [0x1010101010101010, 0x50005000500050, 0x505000005050, 0x50505050]
def g_246 : Nat := 0x1010100050504040
def bds_246 : List (Nat × List Nat × Nat × Nat) := [(m_125, s_125, 4, g_125)]
theorem kn_246 : KnownBin bds_246 := by
  intro b hb; simp only [bds_246, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_125

theorem sub_246 : ∀ b ∈ bds_246, m_246 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_246, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_246 : ∀ b ∈ bds_246, canon b.1 g_246 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_246, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_246 (_ : Nat) : Nat := 0
def f_246 (j : Nat) : Nat × Nat := forceW (forestCodes_246 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_246_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_246 (j : Nat) : Nat := forceW j (fun q => linkIndex_246_leaf_0 q)
def linkData_246 (_ : Nat) : Nat := 0
def l_246 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_246 linkData_246 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_246 : dagCheckRootsF m_246 g_246 bds_246 (dagRefF 0 (dagTraceF m_246 s_246 4 f_246) l_246 0) s_246 4 = true := by decide +kernel
theorem nc_246 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_246 g_246 bds_246 0 (dagTraceF m_246 s_246 4 f_246) l_246) k = true := by omega
theorem lb_246 : LowerBin m_246 s_246 g_246 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_246 sub_246 gl_246 rc_246 nc_246

def m_247 : Nat := 0x5500550055005500
def s_247 : List Nat := [0x1100110011001100, 0x500050005000500, 0x550000005500, 0x55005500]
def g_247 : Nat := 0x1000150050004400
def bds_247 : List (Nat × List Nat × Nat × Nat) := [(m_126, s_126, 4, g_126), (m_188, s_188, 4, g_188), (m_103, s_103, 3, g_103), (m_175, s_175, 3, g_175), (m_185, s_185, 3, g_185), (m_192, s_192, 3, g_192), (m_39, s_39, 3, g_39)]
theorem kn_247 : KnownBin bds_247 := by
  intro b hb; simp only [bds_247, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_126
  · exact lb_188
  · exact lb_103
  · exact lb_175
  · exact lb_185
  · exact lb_192
  · exact lb_39

theorem sub_247 : ∀ b ∈ bds_247, m_247 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_247, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_247 : ∀ b ∈ bds_247, canon b.1 g_247 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_247, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def forestCodes_247_leaf_0 (j : Nat) : Nat := unpackF 0x34363844342e04332d4e042b213020420427184a041f09460d2208340413000f 16 (Nat.sub j 0)
def forestCodes_247_leaf_1 (j : Nat) : Nat := unpackF 0x79497939043f6b4d6836682e043b564d5d3455415531043737454a3d35444130 16 (Nat.sub j 16)
def forestCodes_247_leaf_2 (j : Nat) : Nat := unpackF 0x63f99400637053b8d22893405337a35 16 (Nat.sub j 32)
def forestCodes_247_node_0 (j : Nat) : Nat := Bool.rec (forestCodes_247_leaf_2 j) (forestCodes_247_leaf_1 j) (Nat.blt j 32)
def forestCodes_247_node_1 (j : Nat) : Nat := Bool.rec (forestCodes_247_node_0 j) (forestCodes_247_leaf_0 j) (Nat.blt j 16)
def forestCodes_247 (j : Nat) : Nat := forceW j (fun q => forestCodes_247_node_1 q)
def f_247 (j : Nat) : Nat × Nat := forceW (forestCodes_247 j) (fun code => (Nat.shiftRight code 10, Nat.land code (Nat.sub (Nat.shiftLeft 1 10) 1)))
def linkIndex_247_leaf_0 (j : Nat) : Nat := unpackF 0x6c1a155550505314c11244101401003c4d207001 10 (Nat.sub j 0)
def linkIndex_247_leaf_1 (j : Nat) : Nat := unpackF 0xb4294a4290a4254906408c630795e0781c2701b1 10 (Nat.sub j 16)
def linkIndex_247_leaf_2 (j : Nat) : Nat := unpackF 0x341cc712c0700bc6d2b42d0 10 (Nat.sub j 32)
def linkIndex_247_node_0 (j : Nat) : Nat := Bool.rec (linkIndex_247_leaf_2 j) (linkIndex_247_leaf_1 j) (Nat.blt j 32)
def linkIndex_247_node_1 (j : Nat) : Nat := Bool.rec (linkIndex_247_node_0 j) (linkIndex_247_leaf_0 j) (Nat.blt j 16)
def linkIndex_247 (j : Nat) : Nat := forceW j (fun q => linkIndex_247_node_1 q)
def linkData_247_leaf_0 (j : Nat) : Nat := unpackF 0xd22114608349e3f9637913b8533743f643b50373033282b1c27141f0413000f 16 (Nat.sub j 0)
def linkData_247_leaf_1 (j : Nat) : Nat := unpackF 0x443010124a3d381e413038444f45454421363c36342e2d4e0d2525302042184a 16 (Nat.sub j 16)
def linkData_247_leaf_2 (j : Nat) : Nat := unpackF 0x8d228934544582357d4979392c2a734d192e6c36682e48405d34624d59415531 16 (Nat.sub j 32)
def linkData_247_leaf_3 (j : Nat) : Nat := unpackF 0x70498d2599404c317c4d 16 (Nat.sub j 48)
def linkData_247_node_0 (j : Nat) : Nat := Bool.rec (linkData_247_leaf_1 j) (linkData_247_leaf_0 j) (Nat.blt j 16)
def linkData_247_node_1 (j : Nat) : Nat := Bool.rec (linkData_247_leaf_3 j) (linkData_247_leaf_2 j) (Nat.blt j 48)
def linkData_247_node_2 (j : Nat) : Nat := Bool.rec (linkData_247_node_1 j) (linkData_247_node_0 j) (Nat.blt j 32)
def linkData_247 (j : Nat) : Nat := forceW j (fun q => linkData_247_node_2 q)
def l_247 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_247 linkData_247 4 10 5 p t))
set_option maxHeartbeats 0 in
theorem rc_247 : dagCheckRootsF m_247 g_247 bds_247 (dagRefF 40 (dagTraceF m_247 s_247 6 f_247) l_247 0) s_247 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_247_0 : treeBlockF 0 16 (dagCheckNodeF m_247 g_247 bds_247 40 (dagTraceF m_247 s_247 6 f_247) l_247) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_247_1 : treeBlockF 16 32 (dagCheckNodeF m_247 g_247 bds_247 40 (dagTraceF m_247 s_247 6 f_247) l_247) = true := by decide +kernel
theorem nj_247_1 : ∀ k, 0 ≤ k → k < 32 → (dagCheckNodeF m_247 g_247 bds_247 40 (dagTraceF m_247 s_247 6 f_247) l_247) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_247_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_247_1 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_247_2 : treeBlockF 32 40 (dagCheckNodeF m_247 g_247 bds_247 40 (dagTraceF m_247 s_247 6 f_247) l_247) = true := by decide +kernel
theorem nj_247_2 : ∀ k, 0 ≤ k → k < 40 → (dagCheckNodeF m_247 g_247 bds_247 40 (dagTraceF m_247 s_247 6 f_247) l_247) k = true := block_join nj_247_1 (fun _ h1 h2 => treeBlockF_at nb_247_2 h1 h2)
theorem nc_247 : ∀ k, 0 ≤ k → k < 40 → (dagCheckNodeF m_247 g_247 bds_247 40 (dagTraceF m_247 s_247 6 f_247) l_247) k = true := nj_247_2
theorem lb_247 : LowerBin m_247 s_247 g_247 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_247 sub_247 gl_247 rc_247 nc_247

def m_249 : Nat := 0x5555555500000000
def s_249 : List Nat := [0x1111111100000000, 0x505050500000000, 0x55005500000000, 0x555500000000]
def g_249 : Nat := 0x1010150400000000
def bds_249 : List (Nat × List Nat × Nat × Nat) := [(m_148, s_148, 5, g_148)]
theorem kn_249 : KnownBin bds_249 := by
  intro b hb; simp only [bds_249, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_148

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
theorem rc_249 : dagCheckRootsF m_249 g_249 bds_249 (dagRefF 0 (dagTraceF m_249 s_249 5 f_249) l_249 0) s_249 5 = true := by decide +kernel
theorem nc_249 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_249 g_249 bds_249 0 (dagTraceF m_249 s_249 5 f_249) l_249) k = true := by omega
theorem lb_249 : LowerBin m_249 s_249 g_249 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_249 sub_249 gl_249 rc_249 nc_249

def m_251 : Nat := 0xa0a0a0a0a0a0a0a0
def s_251 : List Nat := [0x2020202020202020, 0xa000a000a000a0, 0xa0a00000a0a0, 0xa0a0a0a0]
def g_251 : Nat := 0x20202000a0a08080
def bds_251 : List (Nat × List Nat × Nat × Nat) := [(m_129, s_129, 4, g_129)]
theorem kn_251 : KnownBin bds_251 := by
  intro b hb; simp only [bds_251, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_129

theorem sub_251 : ∀ b ∈ bds_251, m_251 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_251, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_251 : ∀ b ∈ bds_251, canon b.1 g_251 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_251, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_251 (_ : Nat) : Nat := 0
def f_251 (j : Nat) : Nat × Nat := forceW (forestCodes_251 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_251_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_251 (j : Nat) : Nat := forceW j (fun q => linkIndex_251_leaf_0 q)
def linkData_251 (_ : Nat) : Nat := 0
def l_251 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_251 linkData_251 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_251 : dagCheckRootsF m_251 g_251 bds_251 (dagRefF 0 (dagTraceF m_251 s_251 4 f_251) l_251 0) s_251 4 = true := by decide +kernel
theorem nc_251 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_251 g_251 bds_251 0 (dagTraceF m_251 s_251 4 f_251) l_251) k = true := by omega
theorem lb_251 : LowerBin m_251 s_251 g_251 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_251 sub_251 gl_251 rc_251 nc_251

def m_254 : Nat := 0xaaaaaaaa00000000
def s_254 : List Nat := [0x2222222200000000, 0xa0a0a0a00000000, 0xaa00aa00000000, 0xaaaa00000000]
def g_254 : Nat := 0x222a220800000000
def bds_254 : List (Nat × List Nat × Nat × Nat) := [(m_131, s_131, 4, g_131)]
theorem kn_254 : KnownBin bds_254 := by
  intro b hb; simp only [bds_254, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_131

theorem sub_254 : ∀ b ∈ bds_254, m_254 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_254, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_254 : ∀ b ∈ bds_254, canon b.1 g_254 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_254, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_254 (_ : Nat) : Nat := 0
def f_254 (j : Nat) : Nat × Nat := forceW (forestCodes_254 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_254_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_254 (j : Nat) : Nat := forceW j (fun q => linkIndex_254_leaf_0 q)
def linkData_254 (_ : Nat) : Nat := 0
def l_254 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_254 linkData_254 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_254 : dagCheckRootsF m_254 g_254 bds_254 (dagRefF 0 (dagTraceF m_254 s_254 4 f_254) l_254 0) s_254 4 = true := by decide +kernel
theorem nc_254 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_254 g_254 bds_254 0 (dagTraceF m_254 s_254 4 f_254) l_254) k = true := by omega
theorem lb_254 : LowerBin m_254 s_254 g_254 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_254 sub_254 gl_254 rc_254 nc_254

def m_255 : Nat := 0xcc00cc00cc00cc00
def s_255 : List Nat := [0x4400440044004400, 0xc000c000c000c00, 0xcc000000cc00, 0xcc00cc00]
def g_255 : Nat := 0x400c800cc00
def bds_255 : List (Nat × List Nat × Nat × Nat) := [(m_168, s_168, 3, g_168)]
theorem kn_255 : KnownBin bds_255 := by
  intro b hb; simp only [bds_255, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_168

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

def m_256 : Nat := 0xcccc0000cccc0000
def s_256 : List Nat := [0x4444000044440000, 0xc0c00000c0c0000, 0xcc000000cc0000, 0xcccc0000]
def g_256 : Nat := 0x80000c8c80000
def bds_256 : List (Nat × List Nat × Nat × Nat) := [(m_153, s_153, 3, g_153)]
theorem kn_256 : KnownBin bds_256 := by
  intro b hb; simp only [bds_256, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_153

theorem sub_256 : ∀ b ∈ bds_256, m_256 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_256, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_256 : ∀ b ∈ bds_256, canon b.1 g_256 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_256, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_256 (_ : Nat) : Nat := 0
def f_256 (j : Nat) : Nat × Nat := forceW (forestCodes_256 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_256_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_256 (j : Nat) : Nat := forceW j (fun q => linkIndex_256_leaf_0 q)
def linkData_256 (_ : Nat) : Nat := 0
def l_256 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_256 linkData_256 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_256 : dagCheckRootsF m_256 g_256 bds_256 (dagRefF 0 (dagTraceF m_256 s_256 3 f_256) l_256 0) s_256 3 = true := by decide +kernel
theorem nc_256 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_256 g_256 bds_256 0 (dagTraceF m_256 s_256 3 f_256) l_256) k = true := by omega
theorem lb_256 : LowerBin m_256 s_256 g_256 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_256 sub_256 gl_256 rc_256 nc_256

def m_257 : Nat := 0xcccccccc00000000
def s_257 : List Nat := [0x4444444400000000, 0xc0c0c0c00000000, 0xcc00cc00000000, 0xcccc00000000]
def g_257 : Nat := 0x8040c00000000
def bds_257 : List (Nat × List Nat × Nat × Nat) := [(m_170, s_170, 3, g_170)]
theorem kn_257 : KnownBin bds_257 := by
  intro b hb; simp only [bds_257, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_170

theorem sub_257 : ∀ b ∈ bds_257, m_257 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_257, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_257 : ∀ b ∈ bds_257, canon b.1 g_257 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_257, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_257 (_ : Nat) : Nat := 0
def f_257 (j : Nat) : Nat × Nat := forceW (forestCodes_257 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_257_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_257 (j : Nat) : Nat := forceW j (fun q => linkIndex_257_leaf_0 q)
def linkData_257 (_ : Nat) : Nat := 0
def l_257 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_257 linkData_257 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_257 : dagCheckRootsF m_257 g_257 bds_257 (dagRefF 0 (dagTraceF m_257 s_257 3 f_257) l_257 0) s_257 3 = true := by decide +kernel
theorem nc_257 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_257 g_257 bds_257 0 (dagTraceF m_257 s_257 3 f_257) l_257) k = true := by omega
theorem lb_257 : LowerBin m_257 s_257 g_257 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_257 sub_257 gl_257 rc_257 nc_257

def m_258 : Nat := 0xf000f000f000f000
def s_258 : List Nat := [0x5000500050005000, 0x3000300030003000, 0xf0000000f000, 0xf000f000]
def g_258 : Nat := 0x30003000f000c000
def bds_258 : List (Nat × List Nat × Nat × Nat) := [(m_188, s_188, 4, g_188)]
theorem kn_258 : KnownBin bds_258 := by
  intro b hb; simp only [bds_258, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_188

theorem sub_258 : ∀ b ∈ bds_258, m_258 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_258, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_258 : ∀ b ∈ bds_258, canon b.1 g_258 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_258, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_258 (_ : Nat) : Nat := 0
def f_258 (j : Nat) : Nat × Nat := forceW (forestCodes_258 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_258_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_258 (j : Nat) : Nat := forceW j (fun q => linkIndex_258_leaf_0 q)
def linkData_258 (_ : Nat) : Nat := 0
def l_258 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_258 linkData_258 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_258 : dagCheckRootsF m_258 g_258 bds_258 (dagRefF 0 (dagTraceF m_258 s_258 3 f_258) l_258 0) s_258 3 = true := by decide +kernel
theorem nc_258 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_258 g_258 bds_258 0 (dagTraceF m_258 s_258 3 f_258) l_258) k = true := by omega
theorem lb_258 : LowerBin m_258 s_258 g_258 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_258 sub_258 gl_258 rc_258 nc_258

def m_262 : Nat := 0xff00ff0000000000
def s_262 : List Nat := [0x5500550000000000, 0x3300330000000000, 0xf000f0000000000, 0xff0000000000]
def g_262 : Nat := 0x3200370000000000
def bds_262 : List (Nat × List Nat × Nat × Nat) := [(m_172, s_172, 3, g_172)]
theorem kn_262 : KnownBin bds_262 := by
  intro b hb; simp only [bds_262, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_172

theorem sub_262 : ∀ b ∈ bds_262, m_262 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_262, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_262 : ∀ b ∈ bds_262, canon b.1 g_262 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_262, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_262 (_ : Nat) : Nat := 0
def f_262 (j : Nat) : Nat × Nat := forceW (forestCodes_262 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_262_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_262 (j : Nat) : Nat := forceW j (fun q => linkIndex_262_leaf_0 q)
def linkData_262 (_ : Nat) : Nat := 0
def l_262 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_262 linkData_262 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_262 : dagCheckRootsF m_262 g_262 bds_262 (dagRefF 0 (dagTraceF m_262 s_262 3 f_262) l_262 0) s_262 3 = true := by decide +kernel
theorem nc_262 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_262 g_262 bds_262 0 (dagTraceF m_262 s_262 3 f_262) l_262) k = true := by omega
theorem lb_262 : LowerBin m_262 s_262 g_262 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_262 sub_262 gl_262 rc_262 nc_262

def m_263 : Nat := 0xffff000000000000
def s_263 : List Nat := [0x5555000000000000, 0x3333000000000000, 0xf0f000000000000, 0xff000000000000]
def g_263 : Nat := 0x323a000000000000
def bds_263 : List (Nat × List Nat × Nat × Nat) := [(m_157, s_157, 3, g_157)]
theorem kn_263 : KnownBin bds_263 := by
  intro b hb; simp only [bds_263, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_157

theorem sub_263 : ∀ b ∈ bds_263, m_263 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_263, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_263 : ∀ b ∈ bds_263, canon b.1 g_263 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_263, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_263 (_ : Nat) : Nat := 0
def f_263 (j : Nat) : Nat × Nat := forceW (forestCodes_263 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_263_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_263 (j : Nat) : Nat := forceW j (fun q => linkIndex_263_leaf_0 q)
def linkData_263 (_ : Nat) : Nat := 0
def l_263 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_263 linkData_263 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_263 : dagCheckRootsF m_263 g_263 bds_263 (dagRefF 0 (dagTraceF m_263 s_263 3 f_263) l_263 0) s_263 3 = true := by decide +kernel
theorem nc_263 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_263 g_263 bds_263 0 (dagTraceF m_263 s_263 3 f_263) l_263) k = true := by omega
theorem lb_263 : LowerBin m_263 s_263 g_263 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_263 sub_263 gl_263 rc_263 nc_263

def m_265 : Nat := 0xffff0000ffff
def s_265 : List Nat := [0x555500005555, 0x333300003333, 0xf0f00000f0f, 0xff000000ff, 0xffff]
def g_265 : Nat := 0x370c0000cccc
def bds_265 : List (Nat × List Nat × Nat × Nat) := [(m_219, s_219, 6, g_219)]
theorem kn_265 : KnownBin bds_265 := by
  intro b hb; simp only [bds_265, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_219

theorem sub_265 : ∀ b ∈ bds_265, m_265 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_265, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_265 : ∀ b ∈ bds_265, canon b.1 g_265 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_265, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_265 (_ : Nat) : Nat := 0
def f_265 (j : Nat) : Nat × Nat := forceW (forestCodes_265 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_265_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_265 (j : Nat) : Nat := forceW j (fun q => linkIndex_265_leaf_0 q)
def linkData_265 (_ : Nat) : Nat := 0
def l_265 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_265 linkData_265 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_265 : dagCheckRootsF m_265 g_265 bds_265 (dagRefF 0 (dagTraceF m_265 s_265 6 f_265) l_265 0) s_265 6 = true := by decide +kernel
theorem nc_265 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_265 g_265 bds_265 0 (dagTraceF m_265 s_265 6 f_265) l_265) k = true := by omega
theorem lb_265 : LowerBin m_265 s_265 g_265 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_265 sub_265 gl_265 rc_265 nc_265

def m_266 : Nat := 0xff00ff00ff00ff
def s_266 : List Nat := [0x55005500550055, 0x33003300330033, 0xf000f000f000f, 0xff000000ff, 0xff00ff]
def g_266 : Nat := 0x3a000c00fa00cc
def bds_266 : List (Nat × List Nat × Nat × Nat) := [(m_226, s_226, 6, g_226)]
theorem kn_266 : KnownBin bds_266 := by
  intro b hb; simp only [bds_266, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_226

theorem sub_266 : ∀ b ∈ bds_266, m_266 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_266, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_266 : ∀ b ∈ bds_266, canon b.1 g_266 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_266, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_266 (_ : Nat) : Nat := 0
def f_266 (j : Nat) : Nat × Nat := forceW (forestCodes_266 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_266_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_266 (j : Nat) : Nat := forceW j (fun q => linkIndex_266_leaf_0 q)
def linkData_266 (_ : Nat) : Nat := 0
def l_266 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_266 linkData_266 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_266 : dagCheckRootsF m_266 g_266 bds_266 (dagRefF 0 (dagTraceF m_266 s_266 6 f_266) l_266 0) s_266 6 = true := by decide +kernel
theorem nc_266 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_266 g_266 bds_266 0 (dagTraceF m_266 s_266 6 f_266) l_266) k = true := by omega
theorem lb_266 : LowerBin m_266 s_266 g_266 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_266 sub_266 gl_266 rc_266 nc_266

def m_267 : Nat := 0xf0f0f0f0f0f0f0f
def s_267 : List Nat := [0x505050505050505, 0x303030303030303, 0xf000f000f000f, 0xf0f00000f0f, 0xf0f0f0f]
def g_267 : Nat := 0x20a070c0a0a0c0c
def bds_267 : List (Nat × List Nat × Nat × Nat) := [(m_236, s_236, 7, g_236)]
theorem kn_267 : KnownBin bds_267 := by
  intro b hb; simp only [bds_267, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_236

theorem sub_267 : ∀ b ∈ bds_267, m_267 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_267, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_267 : ∀ b ∈ bds_267, canon b.1 g_267 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_267, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_267 (_ : Nat) : Nat := 0
def f_267 (j : Nat) : Nat × Nat := forceW (forestCodes_267 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_267_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_267 (j : Nat) : Nat := forceW j (fun q => linkIndex_267_leaf_0 q)
def linkData_267 (_ : Nat) : Nat := 0
def l_267 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_267 linkData_267 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_267 : dagCheckRootsF m_267 g_267 bds_267 (dagRefF 0 (dagTraceF m_267 s_267 7 f_267) l_267 0) s_267 7 = true := by decide +kernel
theorem nc_267 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_267 g_267 bds_267 0 (dagTraceF m_267 s_267 7 f_267) l_267) k = true := by omega
theorem lb_267 : LowerBin m_267 s_267 g_267 8 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_267 sub_267 gl_267 rc_267 nc_267

def m_268 : Nat := 0x3333333333333333
def s_268 : List Nat := [0x1111111111111111, 0x303030303030303, 0x33003300330033, 0x333300003333, 0x33333333]
def g_268 : Nat := 0x101003301013333
def bds_268 : List (Nat × List Nat × Nat × Nat) := [(m_232, s_232, 4, g_232)]
theorem kn_268 : KnownBin bds_268 := by
  intro b hb; simp only [bds_268, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_232

theorem sub_268 : ∀ b ∈ bds_268, m_268 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_268, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_268 : ∀ b ∈ bds_268, canon b.1 g_268 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_268, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_268 (_ : Nat) : Nat := 0
def f_268 (j : Nat) : Nat × Nat := forceW (forestCodes_268 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_268_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_268 (j : Nat) : Nat := forceW j (fun q => linkIndex_268_leaf_0 q)
def linkData_268 (_ : Nat) : Nat := 0
def l_268 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_268 linkData_268 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_268 : dagCheckRootsF m_268 g_268 bds_268 (dagRefF 0 (dagTraceF m_268 s_268 4 f_268) l_268 0) s_268 4 = true := by decide +kernel
theorem nc_268 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_268 g_268 bds_268 0 (dagTraceF m_268 s_268 4 f_268) l_268) k = true := by omega
theorem lb_268 : LowerBin m_268 s_268 g_268 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_268 sub_268 gl_268 rc_268 nc_268

def m_269 : Nat := 0x5555555555555555
def s_269 : List Nat := [0x1111111111111111, 0x505050505050505, 0x55005500550055, 0x555500005555, 0x55555555]
def g_269 : Nat := 0x1010150450504444
def bds_269 : List (Nat × List Nat × Nat × Nat) := [(m_247, s_247, 7, g_247)]
theorem kn_269 : KnownBin bds_269 := by
  intro b hb; simp only [bds_269, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_247

theorem sub_269 : ∀ b ∈ bds_269, m_269 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_269, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_269 : ∀ b ∈ bds_269, canon b.1 g_269 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_269, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_269 (_ : Nat) : Nat := 0
def f_269 (j : Nat) : Nat × Nat := forceW (forestCodes_269 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_269_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_269 (j : Nat) : Nat := forceW j (fun q => linkIndex_269_leaf_0 q)
def linkData_269 (_ : Nat) : Nat := 0
def l_269 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_269 linkData_269 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_269 : dagCheckRootsF m_269 g_269 bds_269 (dagRefF 0 (dagTraceF m_269 s_269 7 f_269) l_269 0) s_269 7 = true := by decide +kernel
theorem nc_269 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_269 g_269 bds_269 0 (dagTraceF m_269 s_269 7 f_269) l_269) k = true := by omega
theorem lb_269 : LowerBin m_269 s_269 g_269 8 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_269 sub_269 gl_269 rc_269 nc_269

def m_270 : Nat := 0xaaaaaaaaaaaaaaaa
def s_270 : List Nat := [0x2222222222222222, 0xa0a0a0a0a0a0a0a, 0xaa00aa00aa00aa, 0xaaaa0000aaaa, 0xaaaaaaaa]
def g_270 : Nat := 0x222a2208aaaa8888
def bds_270 : List (Nat × List Nat × Nat × Nat) := [(m_219, s_219, 6, g_219)]
theorem kn_270 : KnownBin bds_270 := by
  intro b hb; simp only [bds_270, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_219

theorem sub_270 : ∀ b ∈ bds_270, m_270 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_270, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_270 : ∀ b ∈ bds_270, canon b.1 g_270 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_270, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_270 (_ : Nat) : Nat := 0
def f_270 (j : Nat) : Nat × Nat := forceW (forestCodes_270 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_270_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_270 (j : Nat) : Nat := forceW j (fun q => linkIndex_270_leaf_0 q)
def linkData_270 (_ : Nat) : Nat := 0
def l_270 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_270 linkData_270 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_270 : dagCheckRootsF m_270 g_270 bds_270 (dagRefF 0 (dagTraceF m_270 s_270 6 f_270) l_270 0) s_270 6 = true := by decide +kernel
theorem nc_270 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_270 g_270 bds_270 0 (dagTraceF m_270 s_270 6 f_270) l_270) k = true := by omega
theorem lb_270 : LowerBin m_270 s_270 g_270 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_270 sub_270 gl_270 rc_270 nc_270

def m_271 : Nat := 0xcccccccccccccccc
def s_271 : List Nat := [0x4444444444444444, 0xc0c0c0c0c0c0c0c, 0xcc00cc00cc00cc, 0xcccc0000cccc, 0xcccccccc]
def g_271 : Nat := 0x8040cc8c8cccc
def bds_271 : List (Nat × List Nat × Nat × Nat) := [(m_228, s_228, 4, g_228), (m_235, s_235, 4, g_235), (m_255, s_255, 4, g_255), (m_256, s_256, 4, g_256), (m_145, s_145, 3, g_145)]
theorem kn_271 : KnownBin bds_271 := by
  intro b hb; simp only [bds_271, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl
  · exact lb_228
  · exact lb_235
  · exact lb_255
  · exact lb_256
  · exact lb_145

theorem sub_271 : ∀ b ∈ bds_271, m_271 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_271, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_271 : ∀ b ∈ bds_271, canon b.1 g_271 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_271, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def forestCodes_271_leaf_0 (j : Nat) : Nat := unpackF 0x1f 6 (Nat.sub j 0)
def forestCodes_271 (j : Nat) : Nat := forceW j (fun q => forestCodes_271_leaf_0 q)
def f_271 (j : Nat) : Nat × Nat := forceW (forestCodes_271 j) (fun code => (Nat.shiftRight code 5, Nat.land code (Nat.sub (Nat.shiftLeft 1 5) 1)))
def linkIndex_271_leaf_0 (j : Nat) : Nat := unpackF 0x9 2 (Nat.sub j 0)
def linkIndex_271 (j : Nat) : Nat := forceW j (fun q => linkIndex_271_leaf_0 q)
def linkData_271_leaf_0 (j : Nat) : Nat := unpackF 0x1f 6 (Nat.sub j 0)
def linkData_271 (j : Nat) : Nat := forceW j (fun q => linkData_271_leaf_0 q)
def l_271 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_271 linkData_271 1 5 2 p t))
set_option maxHeartbeats 0 in
theorem rc_271 : dagCheckRootsF m_271 g_271 bds_271 (dagRefF 1 (dagTraceF m_271 s_271 5 f_271) l_271 0) s_271 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_271_0 : treeBlockF 0 1 (dagCheckNodeF m_271 g_271 bds_271 1 (dagTraceF m_271 s_271 5 f_271) l_271) = true := by decide +kernel
theorem nc_271 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_271 g_271 bds_271 1 (dagTraceF m_271 s_271 5 f_271) l_271) k = true := (fun _ h1 h2 => treeBlockF_at nb_271_0 h1 h2)
theorem lb_271 : LowerBin m_271 s_271 g_271 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_271 sub_271 gl_271 rc_271 nc_271

def m_272 : Nat := 0xf0f0f0f0f0f0f0f0
def s_272 : List Nat := [0x5050505050505050, 0x3030303030303030, 0xf000f000f000f0, 0xf0f00000f0f0, 0xf0f0f0f0]
def g_272 : Nat := 0x30303000f0f0c0c0
def bds_272 : List (Nat × List Nat × Nat × Nat) := [(m_246, s_246, 5, g_246)]
theorem kn_272 : KnownBin bds_272 := by
  intro b hb; simp only [bds_272, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_246

theorem sub_272 : ∀ b ∈ bds_272, m_272 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_272, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_272 : ∀ b ∈ bds_272, canon b.1 g_272 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_272, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_272 (_ : Nat) : Nat := 0
def f_272 (j : Nat) : Nat × Nat := forceW (forestCodes_272 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_272_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_272 (j : Nat) : Nat := forceW j (fun q => linkIndex_272_leaf_0 q)
def linkData_272 (_ : Nat) : Nat := 0
def l_272 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_272 linkData_272 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_272 : dagCheckRootsF m_272 g_272 bds_272 (dagRefF 0 (dagTraceF m_272 s_272 4 f_272) l_272 0) s_272 4 = true := by decide +kernel
theorem nc_272 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_272 g_272 bds_272 0 (dagTraceF m_272 s_272 4 f_272) l_272) k = true := by omega
theorem lb_272 : LowerBin m_272 s_272 g_272 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_272 sub_272 gl_272 rc_272 nc_272

def m_273 : Nat := 0xff00ff00ff00ff00
def s_273 : List Nat := [0x5500550055005500, 0x3300330033003300, 0xf000f000f000f00, 0xff000000ff00, 0xff00ff00]
def g_273 : Nat := 0x32003700fa00cc00
def bds_273 : List (Nat × List Nat × Nat × Nat) := [(m_236, s_236, 7, g_236)]
theorem kn_273 : KnownBin bds_273 := by
  intro b hb; simp only [bds_273, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_236

theorem sub_273 : ∀ b ∈ bds_273, m_273 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_273, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_273 : ∀ b ∈ bds_273, canon b.1 g_273 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_273, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_273 (_ : Nat) : Nat := 0
def f_273 (j : Nat) : Nat × Nat := forceW (forestCodes_273 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_273_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_273 (j : Nat) : Nat := forceW j (fun q => linkIndex_273_leaf_0 q)
def linkData_273 (_ : Nat) : Nat := 0
def l_273 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_273 linkData_273 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_273 : dagCheckRootsF m_273 g_273 bds_273 (dagRefF 0 (dagTraceF m_273 s_273 7 f_273) l_273 0) s_273 7 = true := by decide +kernel
theorem nc_273 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_273 g_273 bds_273 0 (dagTraceF m_273 s_273 7 f_273) l_273) k = true := by omega
theorem lb_273 : LowerBin m_273 s_273 g_273 8 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_273 sub_273 gl_273 rc_273 nc_273

def m_274 : Nat := 0xffff0000ffff0000
def s_274 : List Nat := [0x5555000055550000, 0x3333000033330000, 0xf0f00000f0f0000, 0xff000000ff0000, 0xffff0000]
def g_274 : Nat := 0x323a0000fafa0000
def bds_274 : List (Nat × List Nat × Nat × Nat) := [(m_230, s_230, 4, g_230)]
theorem kn_274 : KnownBin bds_274 := by
  intro b hb; simp only [bds_274, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_230

theorem sub_274 : ∀ b ∈ bds_274, m_274 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_274, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_274 : ∀ b ∈ bds_274, canon b.1 g_274 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_274, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_274 (_ : Nat) : Nat := 0
def f_274 (j : Nat) : Nat × Nat := forceW (forestCodes_274 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_274_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_274 (j : Nat) : Nat := forceW j (fun q => linkIndex_274_leaf_0 q)
def linkData_274 (_ : Nat) : Nat := 0
def l_274 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_274 linkData_274 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_274 : dagCheckRootsF m_274 g_274 bds_274 (dagRefF 0 (dagTraceF m_274 s_274 4 f_274) l_274 0) s_274 4 = true := by decide +kernel
theorem nc_274 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_274 g_274 bds_274 0 (dagTraceF m_274 s_274 4 f_274) l_274) k = true := by omega
theorem lb_274 : LowerBin m_274 s_274 g_274 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_274 sub_274 gl_274 rc_274 nc_274

def m_275 : Nat := 0xffffffff00000000
def s_275 : List Nat := [0x5555555500000000, 0x3333333300000000, 0xf0f0f0f00000000, 0xff00ff00000000, 0xffff00000000]
def g_275 : Nat := 0x323a370c00000000
def bds_275 : List (Nat × List Nat × Nat × Nat) := [(m_238, s_238, 7, g_238), (m_231, s_231, 6, g_231), (m_249, s_249, 6, g_249), (m_223, s_223, 5, g_223), (m_254, s_254, 5, g_254), (m_148, s_148, 5, g_148), (m_244, s_244, 4, g_244), (m_257, s_257, 4, g_257), (m_262, s_262, 4, g_262), (m_263, s_263, 4, g_263), (m_131, s_131, 4, g_131), (m_152, s_152, 3, g_152), (m_157, s_157, 3, g_157), (m_170, s_170, 3, g_170), (m_176, s_176, 3, g_176)]
theorem kn_275 : KnownBin bds_275 := by
  intro b hb; simp only [bds_275, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_238
  · exact lb_231
  · exact lb_249
  · exact lb_223
  · exact lb_254
  · exact lb_148
  · exact lb_244
  · exact lb_257
  · exact lb_262
  · exact lb_263
  · exact lb_131
  · exact lb_152
  · exact lb_157
  · exact lb_170
  · exact lb_176

theorem sub_275 : ∀ b ∈ bds_275, m_275 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_275, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_275 : ∀ b ∈ bds_275, canon b.1 g_275 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_275, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def packedNum_0 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x826001f, 0x61e02108, 0x8e08460, 0x25061b01, 0x9e084e04, 0xe0a1b010, 0x4085d042, 0x107c149, 0x1ea3])
def forestCodes_275_leaf_0 (j : Nat) : Nat := unpackF packedNum_0 17 (Nat.sub j 0)
set_option maxRecDepth 10000 in
def packedNum_1 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8663d4e, 0x40f12074, 0x78482e2, 0xa21648c9, 0x765f502e, 0x496904b2, 0x8483d2d2, 0x1d170e8a, 0x3aaf])
def forestCodes_275_leaf_1 (j : Nat) : Nat := unpackF packedNum_1 17 (Nat.sub j 16)
set_option maxRecDepth 10000 in
def packedNum_2 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x90b84855, 0x42ea24ec, 0x89849462, 0xaf125492, 0x484a4b24, 0x9810dd48, 0x6ad41569, 0x2e078087, 0x5e1e])
def forestCodes_275_leaf_2 (j : Nat) : Nat := unpackF packedNum_2 17 (Nat.sub j 32)
set_option maxRecDepth 10000 in
def packedNum_3 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x729cb82e, 0x6122e90d, 0xa70043f6, 0xa5b54e5a, 0x8c04436a, 0x7b9139c8, 0xaf148022, 0x3cd25e68, 0x7f1c])
def forestCodes_275_leaf_3 (j : Nat) : Nat := unpackF packedNum_3 17 (Nat.sub j 48)
def forestCodes_275_leaf_4 (j : Nat) : Nat := unpackF 0x1314803a781d0e38371c198e0b814ee0a5b041b872541066082e0533 17 (Nat.sub j 64)
def forestCodes_275_node_0 (j : Nat) : Nat := Bool.rec (forestCodes_275_leaf_1 j) (forestCodes_275_leaf_0 j) (Nat.blt j 16)
def forestCodes_275_node_1 (j : Nat) : Nat := Bool.rec (forestCodes_275_leaf_4 j) (forestCodes_275_leaf_3 j) (Nat.blt j 64)
def forestCodes_275_node_2 (j : Nat) : Nat := Bool.rec (forestCodes_275_node_1 j) (forestCodes_275_leaf_2 j) (Nat.blt j 48)
def forestCodes_275_node_3 (j : Nat) : Nat := Bool.rec (forestCodes_275_node_2 j) (forestCodes_275_node_0 j) (Nat.blt j 32)
def forestCodes_275 (j : Nat) : Nat := forceW j (fun q => forestCodes_275_node_3 q)
def f_275 (j : Nat) : Nat × Nat := forceW (forestCodes_275 j) (fun code => (Nat.shiftRight code 10, Nat.land code (Nat.sub (Nat.shiftLeft 1 10) 1)))
def linkIndex_275_leaf_0 (j : Nat) : Nat := unpackF 0x3646c0c9190320604c01803005c4b81702c23640e001 11 (Nat.sub j 0)
def linkIndex_275_leaf_1 (j : Nat) : Nat := unpackF 0x6a0d4191b20622c41883105e4ad1582b0560778e81d0 11 (Nat.sub j 16)
def linkIndex_275_leaf_2 (j : Nat) : Nat := unpackF 0x90305e084107a8f41d1b91720e41c0b716e0d85a8b50 11 (Nat.sub j 32)
def linkIndex_275_leaf_3 (j : Nat) : Nat := unpackF 0xae35c2b8534a614c281d00a014025acb094324648490 11 (Nat.sub j 48)
def linkIndex_275_leaf_4 (j : Nat) : Nat := unpackF 0x3686c1d81b03606c0c7388708e10c03802c4580 11 (Nat.sub j 64)
def linkIndex_275_node_0 (j : Nat) : Nat := Bool.rec (linkIndex_275_leaf_1 j) (linkIndex_275_leaf_0 j) (Nat.blt j 16)
def linkIndex_275_node_1 (j : Nat) : Nat := Bool.rec (linkIndex_275_leaf_4 j) (linkIndex_275_leaf_3 j) (Nat.blt j 64)
def linkIndex_275_node_2 (j : Nat) : Nat := Bool.rec (linkIndex_275_node_1 j) (linkIndex_275_leaf_2 j) (Nat.blt j 48)
def linkIndex_275_node_3 (j : Nat) : Nat := Bool.rec (linkIndex_275_node_2 j) (linkIndex_275_node_0 j) (Nat.blt j 32)
def linkIndex_275 (j : Nat) : Nat := forceW j (fun q => linkIndex_275_node_3 q)
set_option maxRecDepth 10000 in
def packedNum_4 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x826001f, 0x2198e07c, 0x876a8372, 0x21b40fd6, 0x66ec4f70, 0x1c64ee02, 0x52f4f95a, 0x84118108, 0xa23])
def linkData_275_leaf_0 (j : Nat) : Nat := unpackF packedNum_4 17 (Nat.sub j 0)
set_option maxRecDepth 10000 in
def packedNum_5 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x409c1c4a, 0x62e0913c, 0xc94305d1, 0x36030f06, 0x8c286c0c, 0x30a13830, 0xa414e1ea, 0x13078903, 0x411])
def linkData_275_leaf_1 (j : Nat) : Nat := unpackF packedNum_5 17 (Nat.sub j 16)
set_option maxRecDepth 10000 in
def packedNum_6 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa878502e, 0x2a9c0f4, 0x8ba845c4, 0xa5245191, 0xbc995224, 0x1a892d3a, 0x2653b2c9, 0x1b924d48, 0x2ea2])
def linkData_275_leaf_2 (j : Nat) : Nat := unpackF packedNum_6 17 (Nat.sub j 32)
set_option maxRecDepth 10000 in
def packedNum_7 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc2626350, 0xc2e1d150, 0x8787d5e3, 0x1e224ece, 0x5a944c3c, 0x629090f8, 0x4886c322, 0xab4cd206, 0x58a0])
def linkData_275_leaf_3 (j : Nat) : Nat := unpackF packedNum_7 17 (Nat.sub j 48)
set_option maxRecDepth 10000 in
def packedNum_8 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x903a4f4d, 0xe112e078, 0x284c02e0, 0x21b15389, 0x68bc3c65, 0x53309128, 0x2d538622, 0x3752db27, 0x5da7])
def linkData_275_leaf_4 (j : Nat) : Nat := unpackF packedNum_8 17 (Nat.sub j 64)
set_option maxRecDepth 10000 in
def packedNum_9 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xd09ce446, 0xe1926509, 0xe8af1484, 0x1c3ed25e, 0x2e08117f, 0xdc206608, 0x6ac47880, 0x454b5909, 0x8b25])
def linkData_275_leaf_5 (j : Nat) : Nat := unpackF packedNum_9 17 (Nat.sub j 80)
def linkData_275_leaf_6 (j : Nat) : Nat := unpackF 0x131488b21454b5b89ea0431a10c906e40331c170e08c30661c790e4a 17 (Nat.sub j 96)
def linkData_275_node_0 (j : Nat) : Nat := Bool.rec (linkData_275_leaf_2 j) (linkData_275_leaf_1 j) (Nat.blt j 32)
def linkData_275_node_1 (j : Nat) : Nat := Bool.rec (linkData_275_node_0 j) (linkData_275_leaf_0 j) (Nat.blt j 16)
def linkData_275_node_2 (j : Nat) : Nat := Bool.rec (linkData_275_leaf_4 j) (linkData_275_leaf_3 j) (Nat.blt j 64)
def linkData_275_node_3 (j : Nat) : Nat := Bool.rec (linkData_275_leaf_6 j) (linkData_275_leaf_5 j) (Nat.blt j 96)
def linkData_275_node_4 (j : Nat) : Nat := Bool.rec (linkData_275_node_3 j) (linkData_275_node_2 j) (Nat.blt j 80)
def linkData_275_node_5 (j : Nat) : Nat := Bool.rec (linkData_275_node_4 j) (linkData_275_node_1 j) (Nat.blt j 48)
def linkData_275 (j : Nat) : Nat := forceW j (fun q => linkData_275_node_5 q)
def l_275 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_275 linkData_275 4 10 5 p t))
set_option maxHeartbeats 0 in
theorem rc_275 : dagCheckRootsF m_275 g_275 bds_275 (dagRefF 77 (dagTraceF m_275 s_275 8 f_275) l_275 0) s_275 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_275_0 : treeBlockF 0 16 (dagCheckNodeF m_275 g_275 bds_275 77 (dagTraceF m_275 s_275 8 f_275) l_275) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_275_1 : treeBlockF 16 32 (dagCheckNodeF m_275 g_275 bds_275 77 (dagTraceF m_275 s_275 8 f_275) l_275) = true := by decide +kernel
theorem nj_275_1 : ∀ k, 0 ≤ k → k < 32 → (dagCheckNodeF m_275 g_275 bds_275 77 (dagTraceF m_275 s_275 8 f_275) l_275) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_275_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_275_1 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_275_2 : treeBlockF 32 48 (dagCheckNodeF m_275 g_275 bds_275 77 (dagTraceF m_275 s_275 8 f_275) l_275) = true := by decide +kernel
theorem nj_275_2 : ∀ k, 0 ≤ k → k < 48 → (dagCheckNodeF m_275 g_275 bds_275 77 (dagTraceF m_275 s_275 8 f_275) l_275) k = true := block_join nj_275_1 (fun _ h1 h2 => treeBlockF_at nb_275_2 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_275_3 : treeBlockF 48 64 (dagCheckNodeF m_275 g_275 bds_275 77 (dagTraceF m_275 s_275 8 f_275) l_275) = true := by decide +kernel
theorem nj_275_3 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_275 g_275 bds_275 77 (dagTraceF m_275 s_275 8 f_275) l_275) k = true := block_join nj_275_2 (fun _ h1 h2 => treeBlockF_at nb_275_3 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_275_4 : treeBlockF 64 77 (dagCheckNodeF m_275 g_275 bds_275 77 (dagTraceF m_275 s_275 8 f_275) l_275) = true := by decide +kernel
theorem nj_275_4 : ∀ k, 0 ≤ k → k < 77 → (dagCheckNodeF m_275 g_275 bds_275 77 (dagTraceF m_275 s_275 8 f_275) l_275) k = true := block_join nj_275_3 (fun _ h1 h2 => treeBlockF_at nb_275_4 h1 h2)
theorem nc_275 : ∀ k, 0 ≤ k → k < 77 → (dagCheckNodeF m_275 g_275 bds_275 77 (dagTraceF m_275 s_275 8 f_275) l_275) k = true := nj_275_4
theorem lb_275 : LowerBin m_275 s_275 g_275 9 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_275 sub_275 gl_275 rc_275 nc_275

def m_276 : Nat := 0xffffffffffffffff
def s_276 : List Nat := [0x5555555555555555, 0x3333333333333333, 0xf0f0f0f0f0f0f0f, 0xff00ff00ff00ff, 0xffff0000ffff, 0xffffffff]
def g_276 : Nat := 0x323a370cfafacccc
def bds_276 : List (Nat × List Nat × Nat × Nat) := [(m_275, s_275, 9, g_275), (m_267, s_267, 8, g_267), (m_269, s_269, 8, g_269), (m_273, s_273, 8, g_273), (m_265, s_265, 7, g_265), (m_266, s_266, 7, g_266), (m_270, s_270, 7, g_270), (m_236, s_236, 7, g_236), (m_247, s_247, 7, g_247), (m_271, s_271, 6, g_271), (m_219, s_219, 6, g_219), (m_226, s_226, 6, g_226), (m_268, s_268, 5, g_268), (m_272, s_272, 5, g_272), (m_274, s_274, 5, g_274), (m_216, s_216, 5, g_216), (m_218, s_218, 5, g_218), (m_222, s_222, 5, g_222), (m_223, s_223, 5, g_223), (m_234, s_234, 5, g_234), (m_246, s_246, 5, g_246), (m_251, s_251, 5, g_251), (m_206, s_206, 4, g_206), (m_221, s_221, 4, g_221), (m_228, s_228, 4, g_228), (m_230, s_230, 4, g_230), (m_232, s_232, 4, g_232), (m_256, s_256, 4, g_256), (m_258, s_258, 4, g_258), (m_117, s_117, 4, g_117), (m_120, s_120, 4, g_120), (m_125, s_125, 4, g_125), (m_188, s_188, 4, g_188), (m_229, s_229, 3, g_229), (m_39, s_39, 3, g_39)]
theorem kn_276 : KnownBin bds_276 := by
  intro b hb; simp only [bds_276, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_275
  · exact lb_267
  · exact lb_269
  · exact lb_273
  · exact lb_265
  · exact lb_266
  · exact lb_270
  · exact lb_236
  · exact lb_247
  · exact lb_271
  · exact lb_219
  · exact lb_226
  · exact lb_268
  · exact lb_272
  · exact lb_274
  · exact lb_216
  · exact lb_218
  · exact lb_222
  · exact lb_223
  · exact lb_234
  · exact lb_246
  · exact lb_251
  · exact lb_206
  · exact lb_221
  · exact lb_228
  · exact lb_230
  · exact lb_232
  · exact lb_256
  · exact lb_258
  · exact lb_117
  · exact lb_120
  · exact lb_125
  · exact lb_188
  · exact lb_229
  · exact lb_39

theorem sub_276 : ∀ b ∈ bds_276, m_276 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_276, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_276 : ∀ b ∈ bds_276, canon b.1 g_276 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_276, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def packedNum_10 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4938003f, 0xb404d480, 0x92b026, 0xa57814ab, 0x53070880, 0xc152d82a, 0xb2a4024c, 0xab0614c0, 0x41c5082c, 0xb2b])
def forestCodes_276_leaf_0 (j : Nat) : Nat := unpackF packedNum_10 19 (Nat.sub j 0)
set_option maxRecDepth 10000 in
def packedNum_11 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcaf08252, 0x9a169482, 0x89a65134, 0x694c4d36, 0x3c0b4b61, 0xc2d2f0c2, 0xb2a4024f, 0x9e0e1351, 0xa3853474, 0x1c2c])
def forestCodes_276_leaf_1 (j : Nat) : Nat := unpackF packedNum_11 19 (Nat.sub j 16)
set_option maxRecDepth 10000 in
def packedNum_12 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x22d0e356, 0xbc36d587, 0x8dc5a1b6, 0xc4b404a1, 0x612749c4, 0x89e3493c, 0xb8d24c4b, 0xaa1312f2, 0x85a570b4, 0x2d2e])
def forestCodes_276_leaf_2 (j : Nat) : Nat := unpackF packedNum_12 19 (Nat.sub j 32)
set_option maxRecDepth 10000 in
def packedNum_13 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x89b96d79, 0xf8645709, 0x13145322, 0xa5b0d4b2, 0x6e354c46, 0xc98a61aa, 0xa6a27491, 0xa69d3593, 0x87c59098, 0x3e2d])
def forestCodes_276_leaf_3 (j : Nat) : Nat := unpackF packedNum_13 19 (Nat.sub j 48)
set_option maxRecDepth 10000 in
def packedNum_14 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x9311f242, 0xc27c9b8f, 0x221443e8, 0xd1a51499, 0x4e472887, 0x12630131, 0x629e931a, 0xbc265702, 0x24c59532, 0x4f8c])
def forestCodes_276_leaf_4 (j : Nat) : Nat := unpackF packedNum_14 19 (Nat.sub j 64)
set_option maxRecDepth 10000 in
def packedNum_15 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5239316c, 0xdaa2d654, 0x2a469262, 0xc570992b, 0x51574b2a, 0x959b4ab3, 0xb49c4c98, 0x372da565, 0x2bc55499, 0x5e6b])
def forestCodes_276_leaf_5 (j : Nat) : Nat := unpackF packedNum_15 19 (Nat.sub j 80)
set_option maxRecDepth 10000 in
def packedNum_16 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x9abaf455, 0xe04d16c9, 0x3214463a, 0xd1859499, 0x32672884, 0x5a4a6341, 0x728ad253, 0x2e362426, 0x84d1a5b5, 0x6f28])
def forestCodes_276_leaf_6 (j : Nat) : Nat := unpackF packedNum_16 19 (Nat.sub j 96)
set_option maxRecDepth 10000 in
def packedNum_17 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4a3b7945, 0xc0e491c0, 0x3924f732, 0x4d45d636, 0x4b726d2e, 0x5e497009, 0x926ef51a, 0x9e3c93b7, 0x8f250df4, 0x7f27])
def forestCodes_276_leaf_7 (j : Nat) : Nat := unpackF packedNum_17 19 (Nat.sub j 112)
set_option maxRecDepth 10000 in
def packedNum_18 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4a7bc94e, 0x8af2979e, 0xc1b69832, 0x2d7de5ab, 0x5b798a6f, 0x626b83cc, 0x98d2f318, 0x220094f7, 0xf1c4da34, 0x8e26])
def forestCodes_276_leaf_8 (j : Nat) : Nat := unpackF packedNum_18 19 (Nat.sub j 128)
set_option maxRecDepth 10000 in
def packedNum_19 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8a3c713a, 0x891c9663, 0x46a578d4, 0xad265636, 0x538d6d31, 0xa64a7009, 0x92bd3255, 0x2a0095f9, 0xb3ad6675, 0x9d8a])
def forestCodes_276_leaf_9 (j : Nat) : Nat := unpackF packedNum_19 19 (Nat.sub j 144)
set_option maxRecDepth 10000 in
def packedNum_20 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5a44ec59, 0xa20291e8, 0xd216da32, 0xc5240527, 0x39016874, 0xea1a6d41, 0xb27202d2, 0xaad5c60a, 0xb5c54ab5, 0xaf26])
def forestCodes_276_leaf_10 (j : Nat) : Nat := unpackF packedNum_20 19 (Nat.sub j 160)
set_option maxRecDepth 10000 in
def packedNum_21 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5abd735e, 0xbb64582b, 0x56b5fad6, 0x2d46ae31, 0x60b76ae0, 0xae4a6dc1, 0xb26b7058, 0xa6de14cb, 0xf70d7aec, 0xb76b])
def forestCodes_276_leaf_11 (j : Nat) : Nat := unpackF packedNum_21 19 (Nat.sub j 176)
set_option maxRecDepth 10000 in
def packedNum_22 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5aa6045a, 0xac02d4f0, 0xe2150c36, 0x854b149e, 0x5ec727b8, 0xc05ace1b, 0xb6920314, 0x2a00c5fc, 0x19ad6735])
def forestCodes_276_leaf_12 (j : Nat) : Nat := unpackF packedNum_22 19 (Nat.sub j 192)
def forestCodes_276_node_0 (j : Nat) : Nat := Bool.rec (forestCodes_276_leaf_2 j) (forestCodes_276_leaf_1 j) (Nat.blt j 32)
def forestCodes_276_node_1 (j : Nat) : Nat := Bool.rec (forestCodes_276_node_0 j) (forestCodes_276_leaf_0 j) (Nat.blt j 16)
def forestCodes_276_node_2 (j : Nat) : Nat := Bool.rec (forestCodes_276_leaf_5 j) (forestCodes_276_leaf_4 j) (Nat.blt j 80)
def forestCodes_276_node_3 (j : Nat) : Nat := Bool.rec (forestCodes_276_node_2 j) (forestCodes_276_leaf_3 j) (Nat.blt j 64)
def forestCodes_276_node_4 (j : Nat) : Nat := Bool.rec (forestCodes_276_node_3 j) (forestCodes_276_node_1 j) (Nat.blt j 48)
def forestCodes_276_node_5 (j : Nat) : Nat := Bool.rec (forestCodes_276_leaf_8 j) (forestCodes_276_leaf_7 j) (Nat.blt j 128)
def forestCodes_276_node_6 (j : Nat) : Nat := Bool.rec (forestCodes_276_node_5 j) (forestCodes_276_leaf_6 j) (Nat.blt j 112)
def forestCodes_276_node_7 (j : Nat) : Nat := Bool.rec (forestCodes_276_leaf_10 j) (forestCodes_276_leaf_9 j) (Nat.blt j 160)
def forestCodes_276_node_8 (j : Nat) : Nat := Bool.rec (forestCodes_276_leaf_12 j) (forestCodes_276_leaf_11 j) (Nat.blt j 192)
def forestCodes_276_node_9 (j : Nat) : Nat := Bool.rec (forestCodes_276_node_8 j) (forestCodes_276_node_7 j) (Nat.blt j 176)
def forestCodes_276_node_10 (j : Nat) : Nat := Bool.rec (forestCodes_276_node_9 j) (forestCodes_276_node_6 j) (Nat.blt j 144)
def forestCodes_276_node_11 (j : Nat) : Nat := Bool.rec (forestCodes_276_node_10 j) (forestCodes_276_node_4 j) (Nat.blt j 96)
def forestCodes_276 (j : Nat) : Nat := forceW j (fun q => forestCodes_276_node_11 q)
def f_276 (j : Nat) : Nat × Nat := forceW (forestCodes_276 j) (fun code => (Nat.shiftRight code 11, Nat.land code (Nat.sub (Nat.shiftLeft 1 11) 1)))
def linkIndex_276_leaf_0 (j : Nat) : Nat := unpackF 0x128048112004610da03600d803600d043400b102c00b0028200cc001 14 (Nat.sub j 0)
def linkIndex_276_leaf_1 (j : Nat) : Nat := unpackF 0x1c047001b8464517105a116805811600580160058013184c013004a1 14 (Nat.sub j 16)
def linkIndex_276_leaf_2 (j : Nat) : Nat := unpackF 0x3080c202e90ba02e04b802e00b802c107da1e087611c887201c80720 14 (Nat.sub j 32)
def linkIndex_276_leaf_3 (j : Nat) : Nat := unpackF 0x3b80daa3680da03680d243480d203480d203198c603180c223080c20 14 (Nat.sub j 48)
def linkIndex_276_leaf_4 (j : Nat) : Nat := unpackF 0x41990414084f853e00f803d08f403c84f203c04ee13b80ee03b80ee0 14 (Nat.sub j 64)
def linkIndex_276_leaf_5 (j : Nat) : Nat := unpackF 0x4f013254c813204a912814a012804985203480116545811604489120 14 (Nat.sub j 80)
def linkIndex_276_leaf_6 (j : Nat) : Nat := unpackF 0x5aa96a059896225881620570d582529d4a05205461500d3c24f013c0 14 (Nat.sub j 96)
def linkIndex_276_leaf_7 (j : Nat) : Nat := unpackF 0x7189c607105c407101be365d1922640590063858e063058065f857e0 14 (Nat.sub j 112)
def linkIndex_276_leaf_8 (j : Nat) : Nat := unpackF 0x8201fe57ba1e26770ddc07609d807601d617505d40738dcc17285ca0 14 (Nat.sub j 128)
def linkIndex_276_leaf_9 (j : Nat) : Nat := unpackF 0x8a0628087961e087061a184920c383020c0820a08082020808202080 14 (Nat.sub j 144)
def linkIndex_276_leaf_10 (j : Nat) : Nat := unpackF 0x9d86722999a62294265009402465918240390023a38c163008b862a2 14 (Nat.sub j 160)
def linkIndex_276_leaf_11 (j : Nat) : Nat := unpackF 0xab86ac1ab02a82a88e9e2a60e8c6a096820a0067e19f067829e02780 14 (Nat.sub j 176)
def linkIndex_276_leaf_12 (j : Nat) : Nat := unpackF 0xb602d80b50ad40b486ca4b282ca0b206c80b186c22af0ebc0ae86b05 14 (Nat.sub j 192)
def linkIndex_276_node_0 (j : Nat) : Nat := Bool.rec (linkIndex_276_leaf_2 j) (linkIndex_276_leaf_1 j) (Nat.blt j 32)
def linkIndex_276_node_1 (j : Nat) : Nat := Bool.rec (linkIndex_276_node_0 j) (linkIndex_276_leaf_0 j) (Nat.blt j 16)
def linkIndex_276_node_2 (j : Nat) : Nat := Bool.rec (linkIndex_276_leaf_5 j) (linkIndex_276_leaf_4 j) (Nat.blt j 80)
def linkIndex_276_node_3 (j : Nat) : Nat := Bool.rec (linkIndex_276_node_2 j) (linkIndex_276_leaf_3 j) (Nat.blt j 64)
def linkIndex_276_node_4 (j : Nat) : Nat := Bool.rec (linkIndex_276_node_3 j) (linkIndex_276_node_1 j) (Nat.blt j 48)
def linkIndex_276_node_5 (j : Nat) : Nat := Bool.rec (linkIndex_276_leaf_8 j) (linkIndex_276_leaf_7 j) (Nat.blt j 128)
def linkIndex_276_node_6 (j : Nat) : Nat := Bool.rec (linkIndex_276_node_5 j) (linkIndex_276_leaf_6 j) (Nat.blt j 112)
def linkIndex_276_node_7 (j : Nat) : Nat := Bool.rec (linkIndex_276_leaf_10 j) (linkIndex_276_leaf_9 j) (Nat.blt j 160)
def linkIndex_276_node_8 (j : Nat) : Nat := Bool.rec (linkIndex_276_leaf_12 j) (linkIndex_276_leaf_11 j) (Nat.blt j 192)
def linkIndex_276_node_9 (j : Nat) : Nat := Bool.rec (linkIndex_276_node_8 j) (linkIndex_276_node_7 j) (Nat.blt j 176)
def linkIndex_276_node_10 (j : Nat) : Nat := Bool.rec (linkIndex_276_node_9 j) (linkIndex_276_node_6 j) (Nat.blt j 144)
def linkIndex_276_node_11 (j : Nat) : Nat := Bool.rec (linkIndex_276_node_10 j) (linkIndex_276_node_4 j) (Nat.blt j 96)
def linkIndex_276 (j : Nat) : Nat := forceW j (fun q => linkIndex_276_node_11 q)
set_option maxRecDepth 10000 in
def packedNum_23 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4938003f, 0x66084ac0, 0x8d13f0a2, 0x251c94a1, 0x4f78296e, 0xe60a9c61, 0x248f3857, 0xa1d2a4fa, 0x354d2e9d, 0xb66a])
def linkData_276_leaf_0 (j : Nat) : Nat := unpackF packedNum_23 19 (Nat.sub j 0)
set_option maxRecDepth 10000 in
def packedNum_24 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5ace1353, 0xbf9514f2, 0x1352cc8, 0xa5580dad, 0x53062bc0, 0x252d842, 0xb2a40e11, 0xad069560, 0x4225783c, 0x124a])
def linkData_276_leaf_1 (j : Nat) : Nat := unpackF packedNum_24 19 (Nat.sub j 16)
set_option maxRecDepth 10000 in
def packedNum_25 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xd2d8b253, 0x98329785, 0x71420c2, 0x4a84129, 0x5a0e2ac2, 0x44d26881, 0x54da2899, 0x2f0c23c1, 0xc3654862, 0x226a])
def linkData_276_leaf_2 (j : Nat) : Nat := unpackF packedNum_25 19 (Nat.sub j 32)
set_option maxRecDepth 10000 in
def packedNum_26 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x22d11b5e, 0x9a384d49, 0xf9651e2, 0x316881ab, 0x341d2784, 0x880a10e9, 0xc6904054, 0xa2109520, 0xc4c4b431, 0x2a25])
def linkData_276_leaf_3 (j : Nat) : Nat := unpackF packedNum_26 19 (Nat.sub j 48)
set_option maxRecDepth 10000 in
def packedNum_27 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x49b9612f, 0x8a16508c, 0x9c94c342, 0x538f4a6, 0x654b29e9, 0x540b6271, 0x8476a65b, 0x21892420, 0xc3693859, 0x554a])
def linkData_276_leaf_4 (j : Nat) : Nat := unpackF packedNum_27 19 (Nat.sub j 64)
set_option maxRecDepth 10000 in
def packedNum_28 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x12d9325a, 0xdcb4988b, 0xb0b575d4, 0xd1858a2d, 0x426e8d2c, 0x49d27082, 0x98d25118, 0xaa15c692, 0x85c570b4, 0x2f2e])
def linkData_276_leaf_5 (j : Nat) : Nat := unpackF packedNum_28 19 (Nat.sub j 80)
set_option maxRecDepth 10000 in
def packedNum_29 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8ae18579, 0x5c665f0c, 0x614c2d2, 0xc5b0d4b2, 0x6e374c46, 0xcb8a59c2, 0xb6a27491, 0x971e3593, 0x8644d8b8, 0x3e2c])
def linkData_276_leaf_6 (j : Nat) : Nat := unpackF packedNum_29 19 (Nat.sub j 96)
set_option maxRecDepth 10000 in
def packedNum_30 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1211f96c, 0xc43c9390, 0xa126e414, 0xd1a50e30, 0x32442888, 0x11ca2229, 0xa8d09318, 0x28082404, 0x3c9704d, 0x4cae])
def linkData_276_leaf_7 (j : Nat) : Nat := unpackF packedNum_30 19 (Nat.sub j 112)
set_option maxRecDepth 10000 in
def packedNum_31 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa226d78, 0x5c8e5111, 0x1a9442f2, 0x8908f8a6, 0x611f49c2, 0x54523a7c, 0x326ca4d6, 0xa61b1443, 0x22a908fc, 0x548d])
def linkData_276_leaf_8 (j : Nat) : Nat := unpackF packedNum_31 19 (Nat.sub j 128)
set_option maxRecDepth 10000 in
def packedNum_32 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1a8ab15c, 0xb2b2da56, 0xab96c574, 0x2534dca2, 0x565b49c8, 0x4e09aae2, 0xe2aa844f, 0x2aafb595, 0x87453182, 0x512f])
def linkData_276_leaf_9 (j : Nat) : Nat := unpackF packedNum_32 19 (Nat.sub j 144)
set_option maxRecDepth 10000 in
def packedNum_33 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x52e08240, 0x88c75c08, 0xb2932642, 0xe510a096, 0x5c6b28ac, 0x930aea49, 0x3ad4509a, 0x2d341326, 0xad253192, 0x6a29])
def linkData_276_leaf_10 (j : Nat) : Nat := unpackF packedNum_33 19 (Nat.sub j 160)
set_option maxRecDepth 10000 in
def packedNum_34 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xae32c5a, 0xb8d89091, 0xb6a5c452, 0x64b8a496, 0x443025e5, 0x1c0a2b79, 0xd2ba9457, 0x352ca664, 0x8609aca5, 0x472b])
def linkData_276_leaf_11 (j : Nat) : Nat := unpackF packedNum_34 19 (Nat.sub j 176)
set_option maxRecDepth 10000 in
def packedNum_35 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x923aa942, 0xa2e893dc, 0xbbb69766, 0x6580aa2e, 0x52758d8e, 0x564a92c1, 0x625a575b, 0x97bc92e2, 0x6f64dcb0, 0x7c27])
def linkData_276_leaf_12 (j : Nat) : Nat := unpackF packedNum_35 19 (Nat.sub j 192)
set_option maxRecDepth 10000 in
def packedNum_36 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8a187942, 0x9f00539f, 0x84a3b812, 0xc9485d21, 0x5e2c4a64, 0xe15abc12, 0x78a70cd7, 0x30c445b8, 0x9171a62a, 0xc29])
def linkData_276_leaf_13 (j : Nat) : Nat := unpackF packedNum_36 19 (Nat.sub j 208)
set_option maxRecDepth 10000 in
def packedNum_37 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa348c242, 0x78fa4f1e, 0x823c7f2, 0xe4b09ca9, 0x45562884, 0x211b4c19, 0xd4c0ae55, 0xb83fa487, 0x4504b626, 0x284c])
def linkData_276_leaf_14 (j : Nat) : Nat := unpackF packedNum_37 19 (Nat.sub j 224)
set_option maxRecDepth 10000 in
def packedNum_38 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x496c4d6a, 0x5ef44b8a, 0x94a62302, 0x89b8c131, 0x328d0890, 0x208ad0c9, 0x44af2691, 0xb4cb3499, 0xcf317a5d, 0x8e26])
def linkData_276_leaf_15 (j : Nat) : Nat := unpackF packedNum_38 19 (Nat.sub j 240)
set_option maxRecDepth 10000 in
def packedNum_39 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x9d47937, 0xb32251e4, 0x48844924, 0x41525636, 0x6e842d52, 0xa64a73d5, 0xb2bd3455, 0xa92d2529, 0x4b85096c, 0x5d28])
def linkData_276_leaf_16 (j : Nat) : Nat := unpackF packedNum_39 19 (Nat.sub j 256)
set_option maxRecDepth 10000 in
def packedNum_40 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x9accea54, 0xb33f1567, 0x2f952a08, 0x58980a1, 0x43a1690c, 0xdc8a3b09, 0x429f0a52, 0xb6d19519, 0x4e695a90, 0x7d4b])
def linkData_276_leaf_17 (j : Nat) : Nat := unpackF packedNum_40 19 (Nat.sub j 272)
set_option maxRecDepth 10000 in
def packedNum_41 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xabd3149, 0x630c56dd, 0xd41390b2, 0x2d361cad, 0x31a98b55, 0x6ac9c879, 0x22a64853, 0xa6c415b6, 0x15314aa5, 0xac8c])
def linkData_276_leaf_18 (j : Nat) : Nat := unpackF packedNum_41 19 (Nat.sub j 288)
set_option maxRecDepth 10000 in
def packedNum_42 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa65ac62, 0xa6fe9683, 0xc495b632, 0x2d5eb5aa, 0x5fb36bb6, 0xab8a95a3, 0xf26b60d7, 0xae59160a, 0xcca4d6c1, 0xb06a])
def linkData_276_leaf_19 (j : Nat) : Nat := unpackF packedNum_42 19 (Nat.sub j 304)
set_option maxRecDepth 10000 in
def packedNum_43 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8a9d8364, 0xaf1456d9, 0x5fb5fb76, 0x582b22d, 0x5eba2c57, 0x2f9b75f3, 0x18b55b16, 0xa6b4135b, 0x96516ae4, 0x6926])
def linkData_276_leaf_20 (j : Nat) : Nat := unpackF packedNum_43 19 (Nat.sub j 320)
set_option maxRecDepth 10000 in
def packedNum_44 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc9ab5135, 0xb17a536e, 0x5e14cae8, 0x84d2be2c, 0x56b06b17, 0xaf9b35f3, 0x38d18116, 0xaa5a46ab, 0xd86d5b05, 0xc86b])
def linkData_276_leaf_21 (j : Nat) : Nat := unpackF packedNum_44 19 (Nat.sub j 336)
def linkData_276_leaf_22 (j : Nat) : Nat := unpackF 0xce6b39a9532da4cb95f8b2b6ee55db8a9e393dc527b8c54b10a85ac5a 19 (Nat.sub j 352)
def linkData_276_node_0 (j : Nat) : Nat := Bool.rec (linkData_276_leaf_1 j) (linkData_276_leaf_0 j) (Nat.blt j 16)
def linkData_276_node_1 (j : Nat) : Nat := Bool.rec (linkData_276_leaf_4 j) (linkData_276_leaf_3 j) (Nat.blt j 64)
def linkData_276_node_2 (j : Nat) : Nat := Bool.rec (linkData_276_node_1 j) (linkData_276_leaf_2 j) (Nat.blt j 48)
def linkData_276_node_3 (j : Nat) : Nat := Bool.rec (linkData_276_node_2 j) (linkData_276_node_0 j) (Nat.blt j 32)
def linkData_276_node_4 (j : Nat) : Nat := Bool.rec (linkData_276_leaf_7 j) (linkData_276_leaf_6 j) (Nat.blt j 112)
def linkData_276_node_5 (j : Nat) : Nat := Bool.rec (linkData_276_node_4 j) (linkData_276_leaf_5 j) (Nat.blt j 96)
def linkData_276_node_6 (j : Nat) : Nat := Bool.rec (linkData_276_leaf_10 j) (linkData_276_leaf_9 j) (Nat.blt j 160)
def linkData_276_node_7 (j : Nat) : Nat := Bool.rec (linkData_276_node_6 j) (linkData_276_leaf_8 j) (Nat.blt j 144)
def linkData_276_node_8 (j : Nat) : Nat := Bool.rec (linkData_276_node_7 j) (linkData_276_node_5 j) (Nat.blt j 128)
def linkData_276_node_9 (j : Nat) : Nat := Bool.rec (linkData_276_node_8 j) (linkData_276_node_3 j) (Nat.blt j 80)
def linkData_276_node_10 (j : Nat) : Nat := Bool.rec (linkData_276_leaf_13 j) (linkData_276_leaf_12 j) (Nat.blt j 208)
def linkData_276_node_11 (j : Nat) : Nat := Bool.rec (linkData_276_node_10 j) (linkData_276_leaf_11 j) (Nat.blt j 192)
def linkData_276_node_12 (j : Nat) : Nat := Bool.rec (linkData_276_leaf_16 j) (linkData_276_leaf_15 j) (Nat.blt j 256)
def linkData_276_node_13 (j : Nat) : Nat := Bool.rec (linkData_276_node_12 j) (linkData_276_leaf_14 j) (Nat.blt j 240)
def linkData_276_node_14 (j : Nat) : Nat := Bool.rec (linkData_276_node_13 j) (linkData_276_node_11 j) (Nat.blt j 224)
def linkData_276_node_15 (j : Nat) : Nat := Bool.rec (linkData_276_leaf_19 j) (linkData_276_leaf_18 j) (Nat.blt j 304)
def linkData_276_node_16 (j : Nat) : Nat := Bool.rec (linkData_276_node_15 j) (linkData_276_leaf_17 j) (Nat.blt j 288)
def linkData_276_node_17 (j : Nat) : Nat := Bool.rec (linkData_276_leaf_22 j) (linkData_276_leaf_21 j) (Nat.blt j 352)
def linkData_276_node_18 (j : Nat) : Nat := Bool.rec (linkData_276_node_17 j) (linkData_276_leaf_20 j) (Nat.blt j 336)
def linkData_276_node_19 (j : Nat) : Nat := Bool.rec (linkData_276_node_18 j) (linkData_276_node_16 j) (Nat.blt j 320)
def linkData_276_node_20 (j : Nat) : Nat := Bool.rec (linkData_276_node_19 j) (linkData_276_node_14 j) (Nat.blt j 272)
def linkData_276_node_21 (j : Nat) : Nat := Bool.rec (linkData_276_node_20 j) (linkData_276_node_9 j) (Nat.blt j 176)
def linkData_276 (j : Nat) : Nat := forceW j (fun q => linkData_276_node_21 q)
def l_276 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_276 linkData_276 5 11 6 p t))
set_option maxRecDepth 10000 in
def packedNum_45 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xffffffff, 0x80000000, 0x80000181, 0x181, 0x303, 0xe0000303, 0xe00001e1, 0x300001e1, 0x30000333, 0xf8000333, 0xf800019f, 0xdc00019f, 0xdc0000dc, 0xaa0000dc, 0xaa0000aa, 0xaa, 0xcc, 0x660000cc, 0x66000066, 0x3fc00066, 0x3fc00033, 0x7e600033, 0x7e60001e, 0xcfc0001e, 0xcfc0000f, 0xf800000f, 0xf8000007, 0xfffc0007, 0xfffc0003, 0x66660003, 0x66660066, 0x66])
def cacheDict_276_leaf_0 (j : Nat) : Nat := unpackF packedNum_45 63 (Nat.sub j 0)
set_option maxRecDepth 10000 in
def packedNum_46 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x33ccff, 0x33ccff, 0x80000000, 0xc066007f, 0xc0330cff, 0x80330cff, 0x80199999, 0xf0199999, 0xf00ff00f, 0xf80ff00f, 0xf807f99f, 0xfc07f99f, 0xfc03ff33, 0xfe03ff33, 0xfe01ffff, 0x301ffff, 0x3030303, 0x87830303, 0x87818187, 0x1018187, 0x1014141, 0xa0a14141, 0xa0a0a0a0, 0x7070a0a0, 0x70705050, 0xb9b85050, 0xb9b82829, 0x20202829, 0x20202828, 0x14142828, 0x14141414, 0x1414])
def cacheDict_276_leaf_1 (j : Nat) : Nat := unpackF packedNum_46 63 (Nat.sub j 16)
set_option maxRecDepth 10000 in
def packedNum_47 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa0a0b0b, 0x8a0a0b0b, 0x85050787, 0xc5050787, 0xc2828ece, 0x62828ece, 0x61616161, 0xc1616161, 0xc0c0c0c0, 0x78c0c0c0, 0x78606078, 0x30606078, 0x30343430, 0x1a343430, 0x1a1a1a1a, 0xe1a1a1a, 0xe0e0e0e, 0xe0e0e, 0x78780, 0xc0c78780, 0xc0c3c3c0, 0x103c3c0, 0x101e1e1, 0xa0a1e1e1, 0xa0a0f0f0, 0x6060f0f0, 0x60607878, 0x3c3c7878, 0x3c3c3c3c, 0x66663c3c, 0x66661e1e, 0x1e1e])
def cacheDict_276_leaf_2 (j : Nat) : Nat := unpackF packedNum_47 63 (Nat.sub j 32)
set_option maxRecDepth 10000 in
def packedNum_48 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f3f3f, 0x8f0f3f3f, 0x88888888, 0xc8888888, 0xc8888ccc, 0x68888ccc, 0x66060666, 0x26060666, 0x23232323, 0x3232323, 0x1980198, 0x1980198, 0xcccc00, 0xfecccc00, 0x1ffffff, 0x33666600, 0x33333300, 0xffb33300, 0x19ffffff, 0x88999980, 0x888cccc8, 0x60cccc8, 0x6066666, 0x33366666, 0x33333333, 0xf9fb3333, 0xf9f99999, 0xdddd9999, 0xdddccccd, 0x9998cccd, 0x99986667, 0x6667])
def cacheDict_276_leaf_3 (j : Nat) : Nat := unpackF packedNum_48 63 (Nat.sub j 48)
set_option maxRecDepth 10000 in
def packedNum_49 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3333ff33, 0xb333ff33, 0x9999ffff, 0xd999ffff, 0xccffc03f, 0xecffc03f, 0xffffffff, 0xf67fe01f, 0xf33ff33f, 0xbb3ff33f, 0xb9b9b9b9, 0xcdb9b9b9, 0xccfcfccc, 0x88fcfccc, 0x88888888, 0xff888888, 0xff44ff44, 0x44ff44, 0x2aaa80, 0xcceaaa80, 0xccd5554c, 0x8015554c, 0x800aaaa8, 0x444aaaa8, 0x44455554, 0xaaad5554, 0xaaaaaaaa, 0xdddeaaaa, 0xdddd5555, 0x1ff5555, 0x1feabfe, 0xabfe])
def cacheDict_276_leaf_4 (j : Nat) : Nat := unpackF packedNum_49 63 (Nat.sub j 64)
def cacheDict_276_leaf_5 (j : Nat) : Nat := unpackF 0x7777333377773333 63 (Nat.sub j 80)
def cacheDict_276_node_0 (j : Nat) : Nat := Bool.rec (cacheDict_276_leaf_2 j) (cacheDict_276_leaf_1 j) (Nat.blt j 32)
def cacheDict_276_node_1 (j : Nat) : Nat := Bool.rec (cacheDict_276_node_0 j) (cacheDict_276_leaf_0 j) (Nat.blt j 16)
def cacheDict_276_node_2 (j : Nat) : Nat := Bool.rec (cacheDict_276_leaf_5 j) (cacheDict_276_leaf_4 j) (Nat.blt j 80)
def cacheDict_276_node_3 (j : Nat) : Nat := Bool.rec (cacheDict_276_node_2 j) (cacheDict_276_leaf_3 j) (Nat.blt j 64)
def cacheDict_276_node_4 (j : Nat) : Nat := Bool.rec (cacheDict_276_node_3 j) (cacheDict_276_node_1 j) (Nat.blt j 48)
def cacheDict_276 (j : Nat) : Nat := forceW j (fun q => cacheDict_276_node_4 q)
set_option maxRecDepth 10000 in
def packedNum_50 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5070006a, 0x26bc5c, 0x0, 0x0, 0x80000000, 0x283800bc, 0x79af1717, 0x5071, 0x0, 0x0, 0xf1c009e, 0x7cd78b8a, 0x717785c, 0x5, 0x0, 0x98e004f, 0x4e6bc5c5, 0x838bbc2e, 0x2, 0x90000000, 0x83868017, 0x1b35e2e2, 0xa0e, 0x0, 0xc0000000, 0xe2838013, 0xc09b01e2, 0xa0e1af06, 0x0, 0xe0000000, 0x7141c009, 0x5c4d78e1, 0x5070d783, 0x0, 0xce000000, 0xe57141c6, 0x1ccd78, 0x1af06b87, 0xa0e, 0x88000000, 0x1c342002, 0x49af1714, 0xe1af070, 0xa, 0x44000000, 0xe1a2401, 0x4cd78b8a, 0x70d7838, 0x5, 0x5e400000, 0x8a0e0600, 0x381cd78b, 0x5c, 0x0, 0x4f000000, 0xc5070100, 0x6066bc5, 0x5c381bc, 0x0, 0x36700000, 0xc5a50700, 0xae02b66b, 0x703780c0, 0xb8, 0x13c00000, 0xe2e28380, 0x1bd9af5, 0x170e06f, 0x0, 0xddc0000, 0xf1714080, 0x83824d7a, 0x6f01bd7, 0x170e, 0x4f00000, 0x5c507020, 0xc060a6bc, 0x5c381b])
def cacheRows_276_leaf_0 (j : Nat) : Nat := unpackF packedNum_50 159 (Nat.sub j 0)
set_option maxRecDepth 10000 in
def packedNum_51 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x10100377, 0x935e2e28, 0x609e0e0, 0x5c381bc, 0x0, 0x2838013c, 0xb9af1dae, 0xe06f01b, 0x17, 0x0, 0x406009e, 0x24d78b8a, 0x87037838, 0xb, 0xe0000000, 0x203006e, 0xb66bc5a5, 0x83822e08, 0xb87037, 0x70000000, 0x81018037, 0x9d39e2e2, 0xc1c12684, 0x5c381b, 0xb8000000, 0x4080c01b, 0x4c98f171, 0xe0e09342, 0x2e1c0d, 0x20000000, 0x7040600a, 0x26bc5c50, 0x381bc1c1, 0x5c, 0x10000000, 0x38483005, 0x335e2e28, 0x1c0de0e1, 0x2e, 0x77000000, 0x28101803, 0x90935e2e, 0xbc1c2470, 0x5c381, 0x3c000000, 0x2e280c01, 0x7369af1b, 0x170e06f0, 0x0, 0x5e400000, 0x94941c00, 0x394cd78b, 0x5c, 0x0, 0x4f000000, 0xca4a0400, 0x1c126bc5, 0x5c394bc, 0x0, 0x37700000, 0xf5c50200, 0x845f35e2, 0x4bc1c114, 0x5c39, 0x23300000, 0xe2f5a500, 0xd7045b35, 0x3822908b, 0xb872978, 0xddc0000, 0xb5494080, 0xc116cd78, 0x52f07045, 0x170e, 0x6ee0000, 0x5ca4a040, 0xd093a73c, 0x29783824, 0xb87])
def cacheRows_276_leaf_1 (j : Nat) : Nat := unpackF packedNum_51 159 (Nat.sub j 16)
set_option maxRecDepth 10000 in
def packedNum_52 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50200377, 0xd3633c5c, 0x1c11e298, 0x5c394bc, 0x80000000, 0x281001bb, 0x49af14a4, 0xe08f172, 0x2e1ca5e, 0x0, 0x141c009e, 0x34d8cf17, 0x872978a6, 0xb, 0x0, 0x8a0e004f, 0xce6bc66b, 0xc394bc52, 0x5, 0x80000000, 0x85070027, 0x4935e294, 0xe1ca5e2e, 0x2, 0xc8000000, 0x41c1000b, 0x49af171, 0xf07, 0x0, 0xe0000000, 0xa0908009, 0x4cd78b8, 0xf07041c1, 0x0, 0xee000000, 0xa8a04006, 0x2aa6bc5c, 0x1c104ae1, 0xf0704, 0x77000000, 0x28242003, 0xe36f171b, 0xe08266a, 0x78382, 0xbb800000, 0x94121001, 0x71f78b8f, 0x7041335, 0x3c1c1, 0x9e000000, 0x8a0e1200, 0x104cd78b, 0xf07041c, 0x0, 0x6ee00000, 0xe5070900, 0x5c7de2e3, 0x41c104cd, 0xf070, 0x28800000, 0x41c24200, 0x99af171, 0xe0e08382, 0x1, 0x1bb80000, 0x8141c240, 0x82309af1, 0x1070412b, 0x3c1c, 0xddc0000, 0xb4a0e120, 0xc116cd78, 0x8382095, 0x1e0e, 0x6ee0000, 0x5c507090, 0xd093a73c, 0x41c104c, 0xf07])
def cacheRows_276_leaf_2 (j : Nat) : Nat := unpackF packedNum_52 159 (Nat.sub j 32)
set_option maxRecDepth 10000 in
def packedNum_53 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x24200387, 0x8b8f941c, 0x133571f7, 0xc1c10704, 0x3, 0x1c100144, 0xd78b8a94, 0x42810ac, 0xf07, 0xc0000000, 0x941c00dd, 0x6cd78b4a, 0x2155c11, 0x1e0e085, 0xe0000000, 0x4a0e006e, 0x3263c5c5, 0x810acd09, 0xf07042, 0x80000000, 0x83820027, 0x6135e302, 0xc1c11704, 0x3, 0x38000000, 0x283801b, 0x849d39e3, 0x22e08c26, 0x7838, 0x9c000000, 0x8141c00d, 0x424c98f1, 0x11704613, 0x3c1c, 0xee000000, 0x50384006, 0xc1e6bc60, 0x5c1184d1, 0xf0704, 0x77000000, 0x60502003, 0xe93364bc, 0x2e08c268, 0x78382, 0x34000000, 0x2d283801, 0x7045b35e, 0x3c1c11, 0x0, 0xddc00000, 0x16941c00, 0x5224d88f, 0x8b822d78, 0x1e0e0, 0x6ce00000, 0xa68a0e00, 0x9ab4d3c5, 0xe08b822d, 0x1e0, 0x36700000, 0xd3c50700, 0xcd5a79e2, 0x7045c116, 0xf0, 0x13c00000, 0x6941c100, 0x822d9af1, 0x1e0e08b, 0x0, 0xd9c0000, 0xf16941c0, 0xb3424e9c, 0x1c117045, 0x3c, 0x6ce0000, 0x78b4a0e0, 0xd9a1264c, 0xe08b822, 0x1e])
def cacheRows_276_leaf_3 (j : Nat) : Nat := unpackF packedNum_53 159 (Nat.sub j 48)
set_option maxRecDepth 10000 in
def packedNum_54 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x10100377, 0x535e2d28, 0x8b568e0, 0x783822e, 0x80000000, 0xe1001bb, 0x79af1694, 0x45b3470, 0x3c1c117, 0xc0000000, 0x940800dd, 0x4cd92f16, 0x822d9a3a, 0x1e0e08b, 0xe0000000, 0x704006e, 0x69e2d345, 0xc116cd5a, 0xf07045, 0x60000000, 0xa5070046, 0x875e2d3, 0xd9ab4d1a, 0xe08b822, 0x2800001e, 0xd281802b, 0x8e0cf169, 0xd1a0874e, 0x822d9ab4, 0xdde0e08b, 0xa0e0800d, 0x4f3c5a78, 0xb822d9ab, 0x1e0e08, 0xcc000000, 0x88a0e008, 0xc1113c5a, 0x5b3569e3, 0xc1c11704, 0x78000003, 0x5a507002, 0x45b35e2e, 0x3c1c1170, 0x0, 0xb3800000, 0x9b283801, 0x6ae36f16, 0x822e08b6, 0x783, 0xd9c00000, 0x4f941c00, 0x3571f78b, 0xc117045b, 0x3c1, 0x51000000, 0xa5070400, 0x5b35e2e5, 0xc1c11704, 0x3, 0x37700000, 0xb2838200, 0xae36f169, 0x22e08b66, 0x7838, 0x1bb80000, 0xf941c100, 0x571f78b4, 0x117045b3, 0x3c1c, 0x9e00000, 0xb8a0e080, 0xa1274e78, 0xf07049, 0x0, 0x6ee0000, 0x38507040, 0xe5c71e2e, 0x49a1274, 0xf07])
def cacheRows_276_leaf_4 (j : Nat) : Nat := unpackF packedNum_54 159 (Nat.sub j 64)
set_option maxRecDepth 10000 in
def packedNum_55 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50700268, 0x93263c5c, 0x783824d0, 0x0, 0x80000000, 0x283801bb, 0x49911e2e, 0x8498f0a4, 0x3c1c126, 0xc0000000, 0x141c00d9, 0x72078b90, 0x26849931, 0x3c1c1, 0x0, 0x704004f, 0x3263c5c5, 0x83824d09, 0x7, 0x70000000, 0x83820037, 0x40f17202, 0xd093262e, 0x783824, 0xc0000000, 0xe2810013, 0x419b05e2, 0xe0e08f07, 0x1, 0x9c000000, 0xe2e2800d, 0x423f9afd, 0x11e0e830, 0x3c1c, 0xcc000000, 0xb8f94008, 0xab8fbf78, 0x830423f9, 0xc1c11e0e, 0x77000003, 0x32502003, 0xe3335e2e, 0x3c1d060a, 0x78382, 0xbb800000, 0x1f281001, 0x71f82f17, 0x1e0e8335, 0x3c1c1, 0x9e000000, 0x8a070800, 0x383cd78b, 0xf07049a, 0x0, 0x6ee00000, 0xcb0a0400, 0xeb26bc5, 0x49a383ae, 0xf070, 0x37700000, 0xc5c50200, 0x77d35f3, 0x24d1c1de, 0x7838, 0x13c00000, 0xe2e28100, 0x47499b25, 0x1e0e093, 0x0, 0xddc0000, 0xf1714080, 0x21254d94, 0x9347499, 0x1e0e, 0x6ee0000, 0x5c84a040, 0x95c866bc, 0x49a3a4c, 0xf07])
def cacheRows_276_leaf_5 (j : Nat) : Nat := unpackF packedNum_55 159 (Nat.sub j 80)
set_option maxRecDepth 10000 in
def packedNum_56 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50200377, 0x1426bc5c, 0x1d264bca, 0x783824d, 0x0, 0x1c100144, 0xd88f1714, 0x4785224, 0xf07, 0x0, 0xe0800a2, 0x6bc5c90a, 0x823c5c92, 0x783, 0xe0000000, 0x704006e, 0x6de24365, 0x8b924d5c, 0xf07047, 0x60000000, 0xa5070046, 0x875e243, 0x49ab8d9b, 0xe08f172, 0x2800001e, 0xd281802b, 0x8e0cf121, 0xd9b0874e, 0x17249ab8, 0xe1e0e08f, 0xa0e08009, 0x8dbc5c6c, 0xf07049ab, 0x0, 0xce000000, 0x74a0e006, 0x610ebc5c, 0x93571b3, 0x1e0e, 0x66000000, 0x3a503004, 0xd1c19e2e, 0x1b3610e9, 0xe0e09357, 0xaa800001, 0x2b3a5002, 0x32e0cade, 0xc21d3a38, 0x126ae366, 0x59403c1c, 0xce940c01, 0xb832b78a, 0x874e8e0c, 0x9ab8d9b0, 0x6eef0704, 0xa5070400, 0x875e2e3, 0x49ab8d9b, 0xf070, 0x47600000, 0xd2818200, 0x8e0cf171, 0xd9b0874e, 0x7049ab8, 0x2b28000f, 0x59d28100, 0x970656f1, 0x10e9d1c1, 0x93571b36, 0x9e1e0e0, 0x7ca0e080, 0xab8fbc5c, 0xf07049, 0x0, 0x6ce0000, 0x5c88a0e0, 0xf3e1113c, 0xe093571, 0x1e])
def cacheRows_276_leaf_6 (j : Nat) : Nat := unpackF packedNum_56 159 (Nat.sub j 96)
set_option maxRecDepth 10000 in
def packedNum_57 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x38200377, 0x4f172228, 0x5c7cf844, 0x783824d, 0x80000000, 0x283800bc, 0x19b05e2e, 0xf074, 0x0, 0x0, 0x141c00a2, 0x6c482f17, 0xa0bc2912, 0x783, 0xe0000000, 0x8a05006e, 0x166c178b, 0x8522441c, 0xf07417, 0x80000000, 0xc5070028, 0x9b05e355, 0xe82f0a35, 0x1e0, 0xb8000000, 0x4203801b, 0x909af171, 0xe146b05a, 0x3c1d05, 0xe0000000, 0xc941c009, 0x8ccd78b8, 0xf074182b, 0x0, 0xf0000000, 0x7ca0e004, 0xc7e0bc5c, 0x783a0cd5, 0x0, 0x79000000, 0x28384801, 0xe1335e2e, 0x1e0, 0x0, 0x3c000000, 0x141c1001, 0x4849af17, 0x1e0e1238, 0x0, 0xddc00000, 0xca0e0800, 0xb8fbc5c7, 0x2384849a, 0x1e0e1, 0x51000000, 0xc5070900, 0x2d35e2e2, 0xc1c24a09, 0x3, 0x28800000, 0x41c24400, 0x889af171, 0xe0e12504, 0x1, 0x1bb80000, 0x71412140, 0x84059af1, 0x24a09103, 0x3c1c, 0xa200000, 0x50709040, 0x20a6bc5c, 0x78384ae1, 0x0, 0x6ee0000, 0x5c505890, 0xe042e6bc, 0x95c2410, 0xf07])
def cacheRows_276_leaf_7 (j : Nat) : Nat := unpackF packedNum_57 159 (Nat.sub j 112)
set_option maxRecDepth 10000 in
def packedNum_58 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50700278, 0x535e2e54, 0x1c257095, 0x3c, 0x0, 0x1c240144, 0xd78b9514, 0x95c2554, 0xf07, 0x0, 0x1412009e, 0xb4d78d97, 0x7097839, 0xf, 0xe0000000, 0x8a09006e, 0xfe6bf78b, 0x839b3612, 0xf07097, 0x70000000, 0xe5048037, 0x3ef1b2e3, 0xc1cda6ae, 0x78384b, 0x40000000, 0x41c24014, 0x4d88f171, 0x70978522, 0xf0, 0x20000000, 0xa0e1200a, 0x66bc6ab8, 0x384bc28d, 0x78, 0x10000000, 0x50709005, 0x135e2e30, 0x1c25e2e3, 0x3c, 0x88000000, 0x28384802, 0x49af1724, 0xe12f172, 0x1e, 0xbb800000, 0x941c2401, 0x71b7890d, 0x5e2e4935, 0x3c1c2, 0x9e000000, 0xca0e1200, 0xb8dbc5c6, 0xf07099a, 0x0, 0x4f000000, 0xe5070900, 0x5c7de2e3, 0x78384cd, 0x0, 0x17900000, 0x65c50700, 0xe6d35e3, 0x1e, 0x0, 0x13400000, 0xe375c507, 0x9b006f35, 0x3c1cd, 0x0, 0x8d9c0000, 0xde375c3, 0xedca439b, 0x1cd9b006, 0x3c, 0xc6ee0000, 0x78dd7141, 0x7290e6c3, 0x366c01bb, 0xf07])
def cacheRows_276_leaf_8 (j : Nat) : Nat := unpackF packedNum_58 159 (Nat.sub j 128)
set_option maxRecDepth 10000 in
def packedNum_59 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xb888e367, 0x8466bc6e, 0x6c01bb72, 0xf0736, 0x80000000, 0x5c5071bb, 0x49b11e37, 0x6ef0a4, 0x3c1cd9b, 0xc0000000, 0x1f2838d9, 0x71f78dd7, 0x9b006f35, 0x3c1cd, 0x0, 0x170e004d, 0x5214d84f, 0xf07366c, 0x0, 0x80000000, 0xc5070028, 0x9b11e365, 0xe6cf0a44, 0x1e0, 0xb8000000, 0x4243801b, 0x129af171, 0xe148911b, 0x3c1cd9, 0xe0000000, 0x2941c009, 0x92cd78b9, 0xf07366cb, 0x0, 0xf0000000, 0x7ca0e004, 0xc7de365c, 0x7839b4d5, 0x0, 0x79000000, 0x28383801, 0xe0f35e2e, 0x268, 0x0, 0x3c000000, 0x2c283801, 0x3ac9af17, 0x268e0eb8, 0x0, 0x9e000000, 0x17141c00, 0x1df4d7cf, 0x13470778, 0x0, 0x4f000000, 0x4b8a0e00, 0xeea6bc7, 0x9a383bc, 0x0, 0x17900000, 0xc5c50700, 0x8e93364b, 0x26, 0x0, 0x13400000, 0x6bc5c380, 0x64949f3e, 0x4d1d2, 0x0, 0x9e00000, 0xb90941c0, 0x2b90cd78, 0x1347499, 0x0, 0x4f00000, 0x78b8a0e0, 0x9794284d, 0x9a3a4c])
def cacheRows_276_leaf_9 (j : Nat) : Nat := unpackF packedNum_59 159 (Nat.sub j 144)
set_option maxRecDepth 10000 in
def packedNum_60 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50700278, 0x535e325c, 0x1d264bc6, 0x4d, 0x80000000, 0x283801b3, 0xe4d35e26, 0xc978c992, 0x9a3a4, 0x40000000, 0x141c005e, 0x24d88f17, 0x7852, 0x0, 0x0, 0x705004f, 0x166bc5c5, 0x8522441c, 0x7, 0x70000000, 0x83828037, 0x972de2e2, 0x41c16685, 0x785224, 0xc8000000, 0xe283800b, 0x359af1aa, 0xf0a, 0x0, 0xe0000000, 0xa0e14009, 0x854d78b8, 0xf0a356a3, 0x0, 0xf2000000, 0x60a0e002, 0xc626bc5c, 0x3c5, 0x0, 0x78000000, 0x28386002, 0xe1935e2e, 0x3c5c60c0, 0x0, 0x3c000000, 0x18283801, 0xc249af12, 0x1e2e30b8, 0x0, 0x5e400000, 0x92141c00, 0xb924d78b, 0x78, 0x0, 0x4f000000, 0xc5070b00, 0x1c2e6bc5, 0x78b9224, 0x0, 0x26800000, 0x43650700, 0x4d5c6de2, 0x78b92, 0x0, 0x1b380000, 0x21b28380, 0xde1b8b15, 0xb924d5c6, 0x78, 0x11980000, 0x90d940c0, 0xb147068a, 0x5c6de1b8, 0x78b924d, 0xaca0000, 0x4874a060, 0x63618ec5, 0x1b8b1470, 0x24d5c6de, 0x78b9])
def cacheRows_276_leaf_10 (j : Nat) : Nat := unpackF packedNum_60 159 (Nat.sub j 160)
set_option maxRecDepth 10000 in
def packedNum_61 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50700466, 0x6d22b448, 0x786e2c53, 0xe493571b, 0x800001e2, 0x283801bb, 0x58af121b, 0xae36f0dc, 0x3c5c926, 0x80000000, 0x940c0119, 0x7067890d, 0xde1b8b14, 0xb924d5c6, 0xe0000078, 0xca0e006c, 0x6da34486, 0x93571b78, 0x1e2e4, 0x70000000, 0x65070037, 0x68f1a243, 0xd5c6de1b, 0x78b924, 0xc0000000, 0xb2838013, 0x1b9af121, 0xe2e49357, 0x1, 0xa4000000, 0xd941c005, 0x571b78b8, 0x13, 0x0, 0xf0000000, 0x6ca0e004, 0x7162bc5c, 0x9ab8dbc3, 0x0, 0x67000000, 0x36503003, 0x51c19e2e, 0x1b786e2c, 0x1357, 0x33000000, 0x9b281802, 0x70656f15, 0xe2c51c19, 0x3571b786, 0xddc00001, 0x8d940c00, 0x3834578b, 0x6f0dc58a, 0x26ae3, 0x8ec00000, 0xc74a0600, 0xc762bc5, 0x58a3831b, 0xae36f0dc, 0x56500026, 0xc5674a00, 0xae0cae2b, 0x7063618e, 0xde1b8b14, 0x23b4d5c6, 0x59b28180, 0x832b8af1, 0x1628e0cb, 0xab8dbc37, 0xddc0009, 0xd17141c0, 0x86da4578, 0x36f0dc57, 0x26ae, 0x4f00000, 0x5c6ca0e0, 0xc36d1e34, 0x9ab8db])
def cacheRows_276_leaf_11 (j : Nat) : Nat := unpackF packedNum_61 159 (Nat.sub j 176)
set_option maxRecDepth 10000 in
def packedNum_62 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50700377, 0xef1a2736, 0x36d1a2e4, 0x9ab8dbc, 0x0, 0x28380233, 0xb8b15e27, 0x345c9da1, 0x71b786da, 0x40000135, 0x941c005e, 0xdcd78b8d, 0x9ab8, 0x0, 0x0, 0x8a0e004f, 0x166c578b, 0xab8dbc37, 0x9, 0x70000000, 0xc5030036, 0x1c1a6bc5, 0xb786e2c5, 0x13571, 0x30000000, 0xb2818023, 0x65735e2, 0x2c51c197, 0x571b786e, 0xdc000013, 0x7140c00d, 0x834d8af1, 0xf0dc58a3, 0x26ae36, 0xec000000, 0xaca06008, 0xcae6c578, 0x8a3832e0, 0xe36f0dc5, 0x7800026a, 0x5c507002, 0xb6935e34, 0x4d5c6de1, 0x0, 0xb4800000, 0x1f283800, 0x6ae3ef17, 0x2, 0x0, 0x5e400000, 0x57141c00, 0xf18cd78c, 0x9a, 0x0, 0x4f000000, 0xca0a0e00, 0x5ca26bc5, 0x9af18b1, 0x0, 0x17900000, 0xc5c50700, 0xbc8f363b, 0x26, 0x0, 0x13400000, 0x43c5c380, 0xe3949136, 0x4d791, 0x0, 0x9e00000, 0xb91941c0, 0xeb91cd78, 0x135e478])
def cacheRows_276_leaf_12 (j : Nat) : Nat := unpackF packedNum_62 159 (Nat.sub j 192)
def cacheRows_276_node_0 (j : Nat) : Nat := Bool.rec (cacheRows_276_leaf_2 j) (cacheRows_276_leaf_1 j) (Nat.blt j 32)
def cacheRows_276_node_1 (j : Nat) : Nat := Bool.rec (cacheRows_276_node_0 j) (cacheRows_276_leaf_0 j) (Nat.blt j 16)
def cacheRows_276_node_2 (j : Nat) : Nat := Bool.rec (cacheRows_276_leaf_5 j) (cacheRows_276_leaf_4 j) (Nat.blt j 80)
def cacheRows_276_node_3 (j : Nat) : Nat := Bool.rec (cacheRows_276_node_2 j) (cacheRows_276_leaf_3 j) (Nat.blt j 64)
def cacheRows_276_node_4 (j : Nat) : Nat := Bool.rec (cacheRows_276_node_3 j) (cacheRows_276_node_1 j) (Nat.blt j 48)
def cacheRows_276_node_5 (j : Nat) : Nat := Bool.rec (cacheRows_276_leaf_8 j) (cacheRows_276_leaf_7 j) (Nat.blt j 128)
def cacheRows_276_node_6 (j : Nat) : Nat := Bool.rec (cacheRows_276_node_5 j) (cacheRows_276_leaf_6 j) (Nat.blt j 112)
def cacheRows_276_node_7 (j : Nat) : Nat := Bool.rec (cacheRows_276_leaf_10 j) (cacheRows_276_leaf_9 j) (Nat.blt j 160)
def cacheRows_276_node_8 (j : Nat) : Nat := Bool.rec (cacheRows_276_leaf_12 j) (cacheRows_276_leaf_11 j) (Nat.blt j 192)
def cacheRows_276_node_9 (j : Nat) : Nat := Bool.rec (cacheRows_276_node_8 j) (cacheRows_276_node_7 j) (Nat.blt j 176)
def cacheRows_276_node_10 (j : Nat) : Nat := Bool.rec (cacheRows_276_node_9 j) (cacheRows_276_node_6 j) (Nat.blt j 144)
def cacheRows_276_node_11 (j : Nat) : Nat := Bool.rec (cacheRows_276_node_10 j) (cacheRows_276_node_4 j) (Nat.blt j 96)
def cacheRows_276 (j : Nat) : Nat := forceW j (fun q => cacheRows_276_node_11 q)
def cacheWord_276 (code j : Nat) : Nat := cacheDict_276 (unpackF code 7 j)
def cacheState_276 (j : Nat) : Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  forceW (cacheRows_276 j) (fun row =>
    forceW (Nat.land row 15) (fun fuel =>
      forceW (Nat.land (Nat.shiftRight row 4) 15) (fun nw =>
        forceW (Nat.land (Nat.shiftRight row 8) 15) (fun nh =>
          forceW (Nat.shiftRight row 12) (fun code =>
            forceCacheWords ((List.range nw).map (cacheWord_276 code)) (fun ws =>
              forceCacheHistory ((List.range nh).map (fun h =>
                (cacheWord_276 code (nw + 3*h), cacheWord_276 code (nw + 3*h+1), cacheWord_276 code (nw + 3*h+2))))
                (fun hist => some (fuel, ws, hist))))))))
set_option maxHeartbeats 0 in
theorem cacheEqBlock_276_0 : treeBlockF 0 16 (fun j => decide (cacheState_276 j = (dagTraceF m_276 s_276 10 f_276) j)) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cacheEqBlock_276_1 : treeBlockF 16 32 (fun j => decide (cacheState_276 j = (dagTraceF m_276 s_276 10 f_276) j)) = true := by decide +kernel
theorem cacheEqJoin_276_1 : ∀ k, 0 ≤ k → k < 32 → (fun j => decide (cacheState_276 j = (dagTraceF m_276 s_276 10 f_276) j)) k = true := block_join (fun _ h1 h2 => treeBlockF_at cacheEqBlock_276_0 h1 h2) (fun _ h1 h2 => treeBlockF_at cacheEqBlock_276_1 h1 h2)
set_option maxHeartbeats 0 in
theorem cacheEqBlock_276_2 : treeBlockF 32 48 (fun j => decide (cacheState_276 j = (dagTraceF m_276 s_276 10 f_276) j)) = true := by decide +kernel
theorem cacheEqJoin_276_2 : ∀ k, 0 ≤ k → k < 48 → (fun j => decide (cacheState_276 j = (dagTraceF m_276 s_276 10 f_276) j)) k = true := block_join cacheEqJoin_276_1 (fun _ h1 h2 => treeBlockF_at cacheEqBlock_276_2 h1 h2)
set_option maxHeartbeats 0 in
theorem cacheEqBlock_276_3 : treeBlockF 48 64 (fun j => decide (cacheState_276 j = (dagTraceF m_276 s_276 10 f_276) j)) = true := by decide +kernel
theorem cacheEqJoin_276_3 : ∀ k, 0 ≤ k → k < 64 → (fun j => decide (cacheState_276 j = (dagTraceF m_276 s_276 10 f_276) j)) k = true := block_join cacheEqJoin_276_2 (fun _ h1 h2 => treeBlockF_at cacheEqBlock_276_3 h1 h2)
set_option maxHeartbeats 0 in
theorem cacheEqBlock_276_4 : treeBlockF 64 80 (fun j => decide (cacheState_276 j = (dagTraceF m_276 s_276 10 f_276) j)) = true := by decide +kernel
theorem cacheEqJoin_276_4 : ∀ k, 0 ≤ k → k < 80 → (fun j => decide (cacheState_276 j = (dagTraceF m_276 s_276 10 f_276) j)) k = true := block_join cacheEqJoin_276_3 (fun _ h1 h2 => treeBlockF_at cacheEqBlock_276_4 h1 h2)
set_option maxHeartbeats 0 in
theorem cacheEqBlock_276_5 : treeBlockF 80 96 (fun j => decide (cacheState_276 j = (dagTraceF m_276 s_276 10 f_276) j)) = true := by decide +kernel
theorem cacheEqJoin_276_5 : ∀ k, 0 ≤ k → k < 96 → (fun j => decide (cacheState_276 j = (dagTraceF m_276 s_276 10 f_276) j)) k = true := block_join cacheEqJoin_276_4 (fun _ h1 h2 => treeBlockF_at cacheEqBlock_276_5 h1 h2)
set_option maxHeartbeats 0 in
theorem cacheEqBlock_276_6 : treeBlockF 96 112 (fun j => decide (cacheState_276 j = (dagTraceF m_276 s_276 10 f_276) j)) = true := by decide +kernel
theorem cacheEqJoin_276_6 : ∀ k, 0 ≤ k → k < 112 → (fun j => decide (cacheState_276 j = (dagTraceF m_276 s_276 10 f_276) j)) k = true := block_join cacheEqJoin_276_5 (fun _ h1 h2 => treeBlockF_at cacheEqBlock_276_6 h1 h2)
set_option maxHeartbeats 0 in
theorem cacheEqBlock_276_7 : treeBlockF 112 128 (fun j => decide (cacheState_276 j = (dagTraceF m_276 s_276 10 f_276) j)) = true := by decide +kernel
theorem cacheEqJoin_276_7 : ∀ k, 0 ≤ k → k < 128 → (fun j => decide (cacheState_276 j = (dagTraceF m_276 s_276 10 f_276) j)) k = true := block_join cacheEqJoin_276_6 (fun _ h1 h2 => treeBlockF_at cacheEqBlock_276_7 h1 h2)
set_option maxHeartbeats 0 in
theorem cacheEqBlock_276_8 : treeBlockF 128 144 (fun j => decide (cacheState_276 j = (dagTraceF m_276 s_276 10 f_276) j)) = true := by decide +kernel
theorem cacheEqJoin_276_8 : ∀ k, 0 ≤ k → k < 144 → (fun j => decide (cacheState_276 j = (dagTraceF m_276 s_276 10 f_276) j)) k = true := block_join cacheEqJoin_276_7 (fun _ h1 h2 => treeBlockF_at cacheEqBlock_276_8 h1 h2)
set_option maxHeartbeats 0 in
theorem cacheEqBlock_276_9 : treeBlockF 144 160 (fun j => decide (cacheState_276 j = (dagTraceF m_276 s_276 10 f_276) j)) = true := by decide +kernel
theorem cacheEqJoin_276_9 : ∀ k, 0 ≤ k → k < 160 → (fun j => decide (cacheState_276 j = (dagTraceF m_276 s_276 10 f_276) j)) k = true := block_join cacheEqJoin_276_8 (fun _ h1 h2 => treeBlockF_at cacheEqBlock_276_9 h1 h2)
set_option maxHeartbeats 0 in
theorem cacheEqBlock_276_10 : treeBlockF 160 176 (fun j => decide (cacheState_276 j = (dagTraceF m_276 s_276 10 f_276) j)) = true := by decide +kernel
theorem cacheEqJoin_276_10 : ∀ k, 0 ≤ k → k < 176 → (fun j => decide (cacheState_276 j = (dagTraceF m_276 s_276 10 f_276) j)) k = true := block_join cacheEqJoin_276_9 (fun _ h1 h2 => treeBlockF_at cacheEqBlock_276_10 h1 h2)
set_option maxHeartbeats 0 in
theorem cacheEqBlock_276_11 : treeBlockF 176 192 (fun j => decide (cacheState_276 j = (dagTraceF m_276 s_276 10 f_276) j)) = true := by decide +kernel
theorem cacheEqJoin_276_11 : ∀ k, 0 ≤ k → k < 192 → (fun j => decide (cacheState_276 j = (dagTraceF m_276 s_276 10 f_276) j)) k = true := block_join cacheEqJoin_276_10 (fun _ h1 h2 => treeBlockF_at cacheEqBlock_276_11 h1 h2)
set_option maxHeartbeats 0 in
theorem cacheEqBlock_276_12 : treeBlockF 192 207 (fun j => decide (cacheState_276 j = (dagTraceF m_276 s_276 10 f_276) j)) = true := by decide +kernel
theorem cacheEqJoin_276_12 : ∀ k, 0 ≤ k → k < 207 → (fun j => decide (cacheState_276 j = (dagTraceF m_276 s_276 10 f_276) j)) k = true := block_join cacheEqJoin_276_11 (fun _ h1 h2 => treeBlockF_at cacheEqBlock_276_12 h1 h2)
theorem cacheState_eq_276 (j : Nat) (hj : j < 207) : cacheState_276 j = (dagTraceF m_276 s_276 10 f_276) j := by
  exact of_decide_eq_true (cacheEqJoin_276_12 j (Nat.zero_le j) hj)
def cachedTrace_276 (j : Nat) : Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  forceW j (fun q => if q < 207 then cacheState_276 q else (dagTraceF m_276 s_276 10 f_276) q)
theorem cachedTrace_eq_276 : cachedTrace_276 = (dagTraceF m_276 s_276 10 f_276) := by
  funext j
  unfold cachedTrace_276
  rw [forceW_eq]
  split
  · exact cacheState_eq_276 j (by assumption)
  · rfl
set_option maxHeartbeats 0 in
theorem rc_276 : dagCheckRootsF m_276 g_276 bds_276 (dagRefF 207 cachedTrace_276 l_276 0) s_276 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_0 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_1 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_2 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_3 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_4 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_5 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_6 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_7 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_8 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_9 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_10 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_11 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_12 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 12 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_13 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 13 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_14 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 14 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_15 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 15 = true := by decide +kernel
theorem nb_276_0 : ∀ k, 0 ≤ k → k < 16 → (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_276_0
  · exact nd_276_1
  · exact nd_276_2
  · exact nd_276_3
  · exact nd_276_4
  · exact nd_276_5
  · exact nd_276_6
  · exact nd_276_7
  · exact nd_276_8
  · exact nd_276_9
  · exact nd_276_10
  · exact nd_276_11
  · exact nd_276_12
  · exact nd_276_13
  · exact nd_276_14
  · exact nd_276_15

set_option maxHeartbeats 0 in
theorem nd_276_16 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 16 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_17 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 17 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_18 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 18 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_19 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 19 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_20 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 20 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_21 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 21 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_22 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_23 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 23 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_24 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 24 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_25 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 25 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_26 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 26 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_27 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 27 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_28 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 28 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_29 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 29 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_30 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 30 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_31 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 31 = true := by decide +kernel
theorem nb_276_1 : ∀ k, 16 ≤ k → k < 32 → (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_276_16
  · exact nd_276_17
  · exact nd_276_18
  · exact nd_276_19
  · exact nd_276_20
  · exact nd_276_21
  · exact nd_276_22
  · exact nd_276_23
  · exact nd_276_24
  · exact nd_276_25
  · exact nd_276_26
  · exact nd_276_27
  · exact nd_276_28
  · exact nd_276_29
  · exact nd_276_30
  · exact nd_276_31

theorem nj_276_1 : ∀ k, 0 ≤ k → k < 32 → (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) k = true := block_join nb_276_0 nb_276_1
set_option maxHeartbeats 0 in
theorem nd_276_32 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_33 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 33 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_34 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 34 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_35 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 35 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_36 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 36 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_37 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 37 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_38 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 38 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_39 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 39 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_40 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 40 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_41 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 41 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_42 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 42 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_43 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 43 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_44 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 44 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_45 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 45 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_46 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 46 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_47 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 47 = true := by decide +kernel
theorem nb_276_2 : ∀ k, 32 ≤ k → k < 48 → (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_276_32
  · exact nd_276_33
  · exact nd_276_34
  · exact nd_276_35
  · exact nd_276_36
  · exact nd_276_37
  · exact nd_276_38
  · exact nd_276_39
  · exact nd_276_40
  · exact nd_276_41
  · exact nd_276_42
  · exact nd_276_43
  · exact nd_276_44
  · exact nd_276_45
  · exact nd_276_46
  · exact nd_276_47

theorem nj_276_2 : ∀ k, 0 ≤ k → k < 48 → (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) k = true := block_join nj_276_1 nb_276_2
set_option maxHeartbeats 0 in
theorem nd_276_48 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 48 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_49 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 49 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_50 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 50 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_51 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 51 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_52 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 52 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_53 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 53 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_54 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 54 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_55 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 55 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_56 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 56 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_57 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 57 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_58 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 58 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_59 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 59 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_60 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 60 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_61 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 61 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_62 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 62 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_63 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 63 = true := by decide +kernel
theorem nb_276_3 : ∀ k, 48 ≤ k → k < 64 → (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_276_48
  · exact nd_276_49
  · exact nd_276_50
  · exact nd_276_51
  · exact nd_276_52
  · exact nd_276_53
  · exact nd_276_54
  · exact nd_276_55
  · exact nd_276_56
  · exact nd_276_57
  · exact nd_276_58
  · exact nd_276_59
  · exact nd_276_60
  · exact nd_276_61
  · exact nd_276_62
  · exact nd_276_63

theorem nj_276_3 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) k = true := block_join nj_276_2 nb_276_3
set_option maxHeartbeats 0 in
theorem nd_276_64 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_65 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 65 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_66 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 66 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_67 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 67 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_68 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 68 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_69 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 69 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_70 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 70 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_71 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 71 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_72 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 72 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_73 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 73 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_74 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 74 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_75 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 75 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_76 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 76 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_77 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 77 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_78 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 78 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_79 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 79 = true := by decide +kernel
theorem nb_276_4 : ∀ k, 64 ≤ k → k < 80 → (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_276_64
  · exact nd_276_65
  · exact nd_276_66
  · exact nd_276_67
  · exact nd_276_68
  · exact nd_276_69
  · exact nd_276_70
  · exact nd_276_71
  · exact nd_276_72
  · exact nd_276_73
  · exact nd_276_74
  · exact nd_276_75
  · exact nd_276_76
  · exact nd_276_77
  · exact nd_276_78
  · exact nd_276_79

theorem nj_276_4 : ∀ k, 0 ≤ k → k < 80 → (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) k = true := block_join nj_276_3 nb_276_4
set_option maxHeartbeats 0 in
theorem nd_276_80 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 80 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_81 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 81 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_82 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 82 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_83 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 83 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_84 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 84 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_85 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 85 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_86 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 86 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_87 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 87 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_88 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 88 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_89 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 89 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_90 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 90 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_91 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 91 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_92 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 92 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_93 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 93 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_94 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 94 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_95 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 95 = true := by decide +kernel
theorem nb_276_5 : ∀ k, 80 ≤ k → k < 96 → (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_276_80
  · exact nd_276_81
  · exact nd_276_82
  · exact nd_276_83
  · exact nd_276_84
  · exact nd_276_85
  · exact nd_276_86
  · exact nd_276_87
  · exact nd_276_88
  · exact nd_276_89
  · exact nd_276_90
  · exact nd_276_91
  · exact nd_276_92
  · exact nd_276_93
  · exact nd_276_94
  · exact nd_276_95

theorem nj_276_5 : ∀ k, 0 ≤ k → k < 96 → (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) k = true := block_join nj_276_4 nb_276_5
set_option maxHeartbeats 0 in
theorem nd_276_96 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 96 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_97 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 97 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_98 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 98 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_99 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 99 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_100 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 100 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_101 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 101 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_102 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 102 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_103 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 103 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_104 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 104 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_105 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 105 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_106 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 106 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_107 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 107 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_108 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 108 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_109 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 109 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_110 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 110 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_111 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 111 = true := by decide +kernel
theorem nb_276_6 : ∀ k, 96 ≤ k → k < 112 → (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_276_96
  · exact nd_276_97
  · exact nd_276_98
  · exact nd_276_99
  · exact nd_276_100
  · exact nd_276_101
  · exact nd_276_102
  · exact nd_276_103
  · exact nd_276_104
  · exact nd_276_105
  · exact nd_276_106
  · exact nd_276_107
  · exact nd_276_108
  · exact nd_276_109
  · exact nd_276_110
  · exact nd_276_111

theorem nj_276_6 : ∀ k, 0 ≤ k → k < 112 → (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) k = true := block_join nj_276_5 nb_276_6
set_option maxHeartbeats 0 in
theorem nd_276_112 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 112 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_113 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 113 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_114 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 114 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_115 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 115 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_116 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 116 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_117 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 117 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_118 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 118 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_119 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 119 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_120 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 120 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_121 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 121 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_122 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 122 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_123 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 123 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_124 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 124 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_125 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 125 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_126 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 126 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_127 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 127 = true := by decide +kernel
theorem nb_276_7 : ∀ k, 112 ≤ k → k < 128 → (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_276_112
  · exact nd_276_113
  · exact nd_276_114
  · exact nd_276_115
  · exact nd_276_116
  · exact nd_276_117
  · exact nd_276_118
  · exact nd_276_119
  · exact nd_276_120
  · exact nd_276_121
  · exact nd_276_122
  · exact nd_276_123
  · exact nd_276_124
  · exact nd_276_125
  · exact nd_276_126
  · exact nd_276_127

theorem nj_276_7 : ∀ k, 0 ≤ k → k < 128 → (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) k = true := block_join nj_276_6 nb_276_7
set_option maxHeartbeats 0 in
theorem nd_276_128 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 128 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_129 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 129 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_130 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 130 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_131 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 131 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_132 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 132 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_133 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 133 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_134 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 134 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_135 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 135 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_136 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 136 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_137 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 137 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_138 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 138 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_139 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 139 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_140 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 140 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_141 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 141 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_142 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 142 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_143 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 143 = true := by decide +kernel
theorem nb_276_8 : ∀ k, 128 ≤ k → k < 144 → (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_276_128
  · exact nd_276_129
  · exact nd_276_130
  · exact nd_276_131
  · exact nd_276_132
  · exact nd_276_133
  · exact nd_276_134
  · exact nd_276_135
  · exact nd_276_136
  · exact nd_276_137
  · exact nd_276_138
  · exact nd_276_139
  · exact nd_276_140
  · exact nd_276_141
  · exact nd_276_142
  · exact nd_276_143

theorem nj_276_8 : ∀ k, 0 ≤ k → k < 144 → (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) k = true := block_join nj_276_7 nb_276_8
set_option maxHeartbeats 0 in
theorem nd_276_144 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 144 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_145 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 145 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_146 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 146 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_147 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 147 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_148 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 148 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_149 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 149 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_150 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 150 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_151 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 151 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_152 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 152 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_153 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 153 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_154 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 154 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_155 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 155 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_156 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 156 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_157 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 157 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_158 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 158 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_159 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 159 = true := by decide +kernel
theorem nb_276_9 : ∀ k, 144 ≤ k → k < 160 → (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_276_144
  · exact nd_276_145
  · exact nd_276_146
  · exact nd_276_147
  · exact nd_276_148
  · exact nd_276_149
  · exact nd_276_150
  · exact nd_276_151
  · exact nd_276_152
  · exact nd_276_153
  · exact nd_276_154
  · exact nd_276_155
  · exact nd_276_156
  · exact nd_276_157
  · exact nd_276_158
  · exact nd_276_159

theorem nj_276_9 : ∀ k, 0 ≤ k → k < 160 → (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) k = true := block_join nj_276_8 nb_276_9
set_option maxHeartbeats 0 in
theorem nd_276_160 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 160 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_161 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 161 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_162 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 162 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_163 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 163 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_164 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 164 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_165 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 165 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_166 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 166 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_167 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 167 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_168 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 168 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_169 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 169 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_170 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 170 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_171 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 171 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_172 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 172 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_173 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 173 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_174 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 174 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_175 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 175 = true := by decide +kernel
theorem nb_276_10 : ∀ k, 160 ≤ k → k < 176 → (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_276_160
  · exact nd_276_161
  · exact nd_276_162
  · exact nd_276_163
  · exact nd_276_164
  · exact nd_276_165
  · exact nd_276_166
  · exact nd_276_167
  · exact nd_276_168
  · exact nd_276_169
  · exact nd_276_170
  · exact nd_276_171
  · exact nd_276_172
  · exact nd_276_173
  · exact nd_276_174
  · exact nd_276_175

theorem nj_276_10 : ∀ k, 0 ≤ k → k < 176 → (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) k = true := block_join nj_276_9 nb_276_10
set_option maxHeartbeats 0 in
theorem nd_276_176 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 176 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_177 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 177 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_178 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 178 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_179 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 179 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_180 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 180 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_181 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 181 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_182 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 182 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_183 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 183 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_184 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 184 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_185 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 185 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_186 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 186 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_187 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 187 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_188 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 188 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_189 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 189 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_190 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 190 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_191 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 191 = true := by decide +kernel
theorem nb_276_11 : ∀ k, 176 ≤ k → k < 192 → (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_276_176
  · exact nd_276_177
  · exact nd_276_178
  · exact nd_276_179
  · exact nd_276_180
  · exact nd_276_181
  · exact nd_276_182
  · exact nd_276_183
  · exact nd_276_184
  · exact nd_276_185
  · exact nd_276_186
  · exact nd_276_187
  · exact nd_276_188
  · exact nd_276_189
  · exact nd_276_190
  · exact nd_276_191

theorem nj_276_11 : ∀ k, 0 ≤ k → k < 192 → (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) k = true := block_join nj_276_10 nb_276_11
set_option maxHeartbeats 0 in
theorem nd_276_192 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 192 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_193 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 193 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_194 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 194 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_195 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 195 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_196 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 196 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_197 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 197 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_198 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 198 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_199 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 199 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_200 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 200 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_201 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 201 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_202 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 202 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_203 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 203 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_204 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 204 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_205 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 205 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_276_206 : (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) 206 = true := by decide +kernel
theorem nb_276_12 : ∀ k, 192 ≤ k → k < 207 → (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_276_192
  · exact nd_276_193
  · exact nd_276_194
  · exact nd_276_195
  · exact nd_276_196
  · exact nd_276_197
  · exact nd_276_198
  · exact nd_276_199
  · exact nd_276_200
  · exact nd_276_201
  · exact nd_276_202
  · exact nd_276_203
  · exact nd_276_204
  · exact nd_276_205
  · exact nd_276_206

theorem nj_276_12 : ∀ k, 0 ≤ k → k < 207 → (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) k = true := block_join nj_276_11 nb_276_12
theorem nc_276 : ∀ k, 0 ≤ k → k < 207 → (dagCheckNodeF m_276 g_276 bds_276 207 cachedTrace_276 l_276) k = true := nj_276_12
theorem lb_276 : LowerBin m_276 s_276 g_276 11 :=
  lowerDagF (forest := f_276) (links := l_276) (count := 207) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_276 sub_276 gl_276
    (by simpa only [cachedTrace_eq_276] using rc_276)
    (by simpa only [cachedTrace_eq_276] using nc_276)

theorem root_lb : LowerBin fullMask rootStock (canon fullMask 14827478294274061107) 11 := by
  exact lb_276

end PEqualNP.Outside.L_lib_23145_aux

namespace PEqualNP.Outside.L_lib_23145_aux.Rank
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

end PEqualNP.Outside.L_lib_23145_aux.Rank

namespace PEqualNP.Outside.L_lib_23145_aux.Rank
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def inp (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem not_two (C : Circuit) (fan : FanInTwo C)
    (hc : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
      (14827478294274061107 : Nat).testBit (tableIndex x)) :
    2 ≤ PEqualNP.NotBracket.notCount C := by
  obtain ⟨h,hm,hcap,ho⟩ := circuit_rank (n:=6) C fan
  have fall (x y : Fin 6 → Bool) (xy : x≤y)
      (hx : C.eval (List.ofFn x)=true) (hy : C.eval (List.ofFn y)=false) : h x<h y := by
    apply lt_of_le_of_ne (hm xy)
    intro same
    have bad := ho x y xy same C.output hx
    exact Bool.noConfusion (bad.symm.trans hy)
  have v37 : C.eval (List.ofFn (inp 0))=true := (hc _).trans (by decide +kernel)
  have v39 : C.eval (List.ofFn (inp 2))=false := (hc _).trans (by decide +kernel)
  have v55 : C.eval (List.ofFn (inp 18))=true := (hc _).trans (by decide +kernel)
  have v63 : C.eval (List.ofFn (inp 19))=false := (hc _).trans (by decide +kernel)
  have d1 := fall (inp 0) (inp 2) (by decide +kernel) v37 v39
  have middle := hm (show inp 2 ≤ inp 18 by decide +kernel)
  have d2 := fall (inp 18) (inp 19) (by decide +kernel) v55 v63
  have cap := hcap (inp 19)
  by_contra small
  have cases : PEqualNP.NotBracket.notCount C = 0 ∨ PEqualNP.NotBracket.notCount C = 1 := by omega
  rcases cases with z|z <;> simp [z] at cap <;> omega

end PEqualNP.Outside.L_lib_23145_aux.Rank

namespace PEqualNP.Outside.L_lib_23145_aux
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

theorem floor13 (C : Circuit) (fan : FanInTwo C)
    (hc : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
      (14827478294274061107 : Nat).testBit (tableIndex x)) : 13 ≤ C.size := by
  have binary := binaryCost_from_lowerBin 14827478294274061107 11 root_lb C fan hc
  have neg := PEqualNP.Outside.L_lib_23145_aux.Rank.not_two C fan hc
  have sum := cost_split_without_attribute C.gates
  change binaryCost C.gates + PEqualNP.NotBracket.notCount C = C.size at sum
  omega

end PEqualNP.Outside.L_lib_23145_aux

theorem PEqualNP.Outside.L_lib_23145 : ¬ (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14827478294274061107 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  intro h
  obtain ⟨C, fan, size, hc⟩ := h
  have low := PEqualNP.Outside.L_lib_23145_aux.floor13 C fan hc
  omega

