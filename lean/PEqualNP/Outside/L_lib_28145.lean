import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28145_aux

def nV : ℕ := 21
def adjN : List (List ℕ) := [[1, 7], [2, 3], [3, 9], [4, 5], [5, 11], [6, 7], [0, 13], [8, 14], [1, 9], [10, 16], [3, 11], [12, 18], [5, 13], [7, 20], [15, 16], [8, 16], [17, 18], [10, 18], [19, 20], [12, 20], [1, 14]]
def adjMask : List ℕ := [130, 12, 520, 48, 2080, 192, 8193, 16640, 514, 66560, 2056, 266240, 8224, 1048704, 98304, 65792, 393216, 263168, 1572864, 1052672, 16386]

def maskLoop (P : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if P k then maskLoop P k ||| (1 <<< k) else maskLoop P k

theorem maskLoop_testBit (P : ℕ → Bool) (k x : ℕ) :
    (maskLoop P k).testBit x = (decide (x < k) && P x) := by
  induction k with
  | zero => simp [maskLoop]
  | succ k ih =>
    simp only [maskLoop]
    by_cases hPk : P k = true
    · simp only [hPk, ↓reduceIte, Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
      rw [ih]
      by_cases hxk : x = k
      · subst hxk; simp [hPk]
      · have hk_ne : k ≠ x := Ne.symm hxk
        have hlt : (x < k + 1) ↔ (x < k) := by omega
        simp [hk_ne, hlt]
    · have hPf : P k = false := Bool.eq_false_iff.mpr hPk
      simp only [hPf, Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      by_cases hxk : x = k
      · subst hxk; simp [hPf]
      · have hlt : (x < k + 1) ↔ (x < k) := by omega
        simp [hlt]

def peelStep (m : ℕ) : ℕ :=
  maskLoop (fun x => m.testBit x && ((m &&& adjMask.getD x 0) != 0)) nV

def peel : ℕ → ℕ → ℕ
  | 0, m => m
  | k + 1, m => peel k (peelStep m)

inductive WCert where
  | deadP (x : ℕ)
  | deadQ (x : ℕ)
  | splitP (y : ℕ) (kYes kNo : WCert)
  | splitQ (y : ℕ) (kYes kNo : WCert)

def checkWCert (pr qr fp fq : ℕ) : WCert → Bool
  | .deadP x => pr.testBit x && !((peel nV ((2 ^ nV - 1) ^^^ (qr ||| fp))).testBit x)
  | .deadQ x => qr.testBit x && !((peel nV ((2 ^ nV - 1) ^^^ (pr ||| fq))).testBit x)
  | .splitP y kYes kNo =>
      checkWCert (pr ||| (1 <<< y)) qr fp fq kYes &&
      checkWCert pr qr (fp ||| (1 <<< y)) fq kNo
  | .splitQ y kYes kNo =>
      checkWCert pr (qr ||| (1 <<< y)) fp fq kYes &&
      checkWCert pr qr fp (fq ||| (1 <<< y)) kNo

theorem in_bounds : ∀ x : Fin nV, ∀ y ∈ adjN.getD x.val [],
    y < nV ∧ (adjMask.getD x.val 0).testBit y = true := by decide

def mainWCert : WCert :=
  (.splitP 1 (.splitP 2 (.splitP 9 (.splitQ 4 (.splitQ 5 (.splitQ 6 (.splitQ 13 (.splitP 10 (.splitP 11 (.splitP 18 (.deadQ 3) (.deadP 11)) (.deadP 10)) (.splitP 16 (.deadQ 3) (.deadP 9))) (.deadQ 6)) (.splitQ 7 (.splitQ 14 (.splitP 10 (.splitP 11 (.splitP 12 (.splitP 13 (.splitP 20 (.deadQ 3) (.deadP 13)) (.deadP 12)) (.splitP 18 (.deadQ 3) (.deadP 11))) (.deadP 10)) (.splitP 16 (.deadQ 3) (.deadP 9))) (.deadQ 7)) (.deadQ 5))) (.splitQ 11 (.splitP 16 (.deadQ 3) (.deadP 9)) (.deadQ 4))) (.splitQ 5 (.splitQ 6 (.splitQ 13 (.splitP 10 (.splitP 11 (.splitP 18 (.deadQ 3) (.deadP 11)) (.deadP 10)) (.splitP 16 (.deadQ 3) (.deadP 9))) (.deadQ 6)) (.splitQ 7 (.splitQ 14 (.splitP 10 (.splitP 11 (.splitP 12 (.splitP 13 (.splitP 20 (.deadQ 3) (.deadP 13)) (.deadP 12)) (.splitP 18 (.deadQ 3) (.deadP 11))) (.deadP 10)) (.splitP 16 (.deadQ 3) (.deadP 9))) (.deadQ 7)) (.deadQ 5))) (.deadQ 3))) (.deadP 2)) (.deadP 1)) (.splitP 7 (.splitQ 4 (.splitQ 5 (.splitQ 6 (.splitQ 13 (.splitQ 20 (.deadP 0) (.deadQ 13)) (.deadQ 6)) (.deadQ 5)) (.splitQ 11 (.splitP 8 (.splitP 9 (.splitP 16 (.splitQ 12 (.splitQ 13 (.splitQ 20 (.deadP 0) (.deadQ 13)) (.deadQ 12)) (.splitQ 18 (.deadP 0) (.deadQ 11))) (.deadP 9)) (.deadP 8)) (.splitP 14 (.splitQ 12 (.splitQ 13 (.splitQ 20 (.deadP 0) (.deadQ 13)) (.deadQ 12)) (.splitQ 18 (.deadP 0) (.deadQ 11))) (.deadP 7))) (.deadQ 4))) (.splitQ 5 (.splitQ 6 (.splitQ 13 (.splitQ 20 (.deadP 0) (.deadQ 13)) (.deadQ 6)) (.deadQ 5)) (.deadQ 3))) (.deadP 0)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mainWCert_ok : checkWCert (1 <<< 0) (1 <<< 3) 0 0 mainWCert = true := by
  decide +kernel

theorem and_nz_of_bit {a b y : ℕ} (ha : a.testBit y = true) (hb : b.testBit y = true) :
    ((a &&& b) != 0) = true := by
  refine bne_iff_ne.mpr ?_
  intro h0
  have ht : (a &&& b).testBit y = true := by simp [Nat.testBit_and, ha, hb]
  rw [h0, Nat.zero_testBit] at ht
  cases ht

theorem walk_lt {p : ℕ → ℕ} (hp0 : p 0 < nV)
    (hstep : ∀ i : ℕ, p (i + 1) ∈ adjN.getD (p i) []) : ∀ i : ℕ, p i < nV := by
  intro i
  induction i with
  | zero => exact hp0
  | succ i ih => exact (in_bounds ⟨p i, ih⟩ (p (i + 1)) (hstep i)).1

theorem peel_walk {q : ℕ → ℕ} (hq_lt : ∀ j : ℕ, q j < nV)
    (hq_step : ∀ j : ℕ, q (j + 1) ∈ adjN.getD (q j) []) (k : ℕ) :
    ∀ m : ℕ, (∀ j : ℕ, m.testBit (q j) = true) → ∀ j : ℕ, (peel k m).testBit (q j) = true := by
  induction k with
  | zero => intro m hm j; exact hm j
  | succ k ih =>
    intro m hm j
    apply ih
    intro j'
    unfold peelStep
    rw [maskLoop_testBit]
    have hqj := hq_lt j'
    have hbd := in_bounds ⟨q j', hqj⟩ (q (j' + 1)) (hq_step j')
    have hbd2 : (adjMask.getD (q j') 0).testBit (q (j' + 1)) = true := hbd.2
    have hm1 := hm (j' + 1)
    have hnz : ((m &&& adjMask.getD (q j') 0) != 0) = true := and_nz_of_bit hm1 hbd2
    simp only [hqj, decide_true, hm j', hnz, Bool.and_self]

theorem comp_bit {s x : ℕ} (hx : x < nV) :
    (((2 ^ nV - 1) ^^^ s).testBit x) = !(s.testBit x) := by
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
  simp [hx]

theorem req_or {f : ℕ → ℕ} {r y : ℕ}
    (hr : ∀ z, r.testBit z = true → ∃ i, f i = z) (hy : ∃ i, f i = y) :
    ∀ z, (r ||| (1 <<< y)).testBit z = true → ∃ i, f i = z := by
  intro z hz
  rw [Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, Bool.or_eq_true] at hz
  rcases hz with h1 | h2
  · exact hr z h1
  · have : y = z := by simpa using h2
    subst this; exact hy

theorem forb_or {f : ℕ → ℕ} {fb y : ℕ}
    (hfb : ∀ z, fb.testBit z = true → ∀ i, f i ≠ z) (hy : ∀ i, f i ≠ y) :
    ∀ z, (fb ||| (1 <<< y)).testBit z = true → ∀ i, f i ≠ z := by
  intro z hz i
  rw [Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, Bool.or_eq_true] at hz
  rcases hz with h1 | h2
  · exact hfb z h1 i
  · have : y = z := by simpa using h2
    subst this; exact hy i

theorem checkWCert_sound {p q : ℕ → ℕ}
    (hp_lt : ∀ i, p i < nV) (hq_lt : ∀ j, q j < nV)
    (hp_step : ∀ i, p (i + 1) ∈ adjN.getD (p i) [])
    (hq_step : ∀ j, q (j + 1) ∈ adjN.getD (q j) [])
    (hdisj : ∀ i j, p i ≠ q j) :
    ∀ (cert : WCert) (pr qr fp fq : ℕ),
      (∀ x, pr.testBit x = true → ∃ i, p i = x) →
      (∀ x, qr.testBit x = true → ∃ j, q j = x) →
      (∀ z, fp.testBit z = true → ∀ i, p i ≠ z) →
      (∀ z, fq.testBit z = true → ∀ j, q j ≠ z) →
      checkWCert pr qr fp fq cert = true → False := by
  intro cert
  induction cert with
  | deadP x =>
      intro pr qr fp fq hpr hqr hfp _ hc
      simp only [checkWCert, Bool.and_eq_true, Bool.not_eq_true'] at hc
      obtain ⟨i, hi⟩ := hpr x hc.1
      have hcomp : ∀ i', ((2 ^ nV - 1) ^^^ (qr ||| fp)).testBit (p i') = true := by
        intro i'
        rw [comp_bit (hp_lt i')]
        have h1 : qr.testBit (p i') = false := by
          by_contra h
          have ht : qr.testBit (p i') = true := Bool.eq_true_of_not_eq_false h
          obtain ⟨j, hj⟩ := hqr (p i') ht
          exact hdisj i' j hj.symm
        have h2 : fp.testBit (p i') = false := by
          by_contra h
          have ht : fp.testBit (p i') = true := Bool.eq_true_of_not_eq_false h
          exact hfp (p i') ht i' rfl
        simp [Nat.testBit_or, h1, h2]
      have hpeel := peel_walk hp_lt hp_step nV ((2 ^ nV - 1) ^^^ (qr ||| fp)) hcomp i
      rw [hi, hc.2] at hpeel
      cases hpeel
  | deadQ x =>
      intro pr qr fp fq hpr hqr _ hfq hc
      simp only [checkWCert, Bool.and_eq_true, Bool.not_eq_true'] at hc
      obtain ⟨j, hj⟩ := hqr x hc.1
      have hcomp : ∀ j', ((2 ^ nV - 1) ^^^ (pr ||| fq)).testBit (q j') = true := by
        intro j'
        rw [comp_bit (hq_lt j')]
        have h1 : pr.testBit (q j') = false := by
          by_contra h
          have ht : pr.testBit (q j') = true := Bool.eq_true_of_not_eq_false h
          obtain ⟨i, hi⟩ := hpr (q j') ht
          exact hdisj i j' hi
        have h2 : fq.testBit (q j') = false := by
          by_contra h
          have ht : fq.testBit (q j') = true := Bool.eq_true_of_not_eq_false h
          exact hfq (q j') ht j' rfl
        simp [Nat.testBit_or, h1, h2]
      have hpeel := peel_walk hq_lt hq_step nV ((2 ^ nV - 1) ^^^ (pr ||| fq)) hcomp j
      rw [hj, hc.2] at hpeel
      cases hpeel
  | splitP y kYes kNo ihYes ihNo =>
      intro pr qr fp fq hpr hqr hfp hfq hc
      simp only [checkWCert, Bool.and_eq_true] at hc
      by_cases hy : ∃ i, p i = y
      · exact ihYes (pr ||| (1 <<< y)) qr fp fq (req_or hpr hy) hqr hfp hfq hc.1
      · have hy' : ∀ i, p i ≠ y := fun i hi => hy ⟨i, hi⟩
        exact ihNo pr qr (fp ||| (1 <<< y)) fq hpr hqr (forb_or hfp hy') hfq hc.2
  | splitQ y kYes kNo ihYes ihNo =>
      intro pr qr fp fq hpr hqr hfp hfq hc
      simp only [checkWCert, Bool.and_eq_true] at hc
      by_cases hy : ∃ j, q j = y
      · exact ihYes pr (qr ||| (1 <<< y)) fp fq hpr (req_or hqr hy) hfp hfq hc.1
      · have hy' : ∀ j, q j ≠ y := fun j hj => hy ⟨j, hj⟩
        exact ihNo pr qr fp (fq ||| (1 <<< y)) hpr hqr hfp (forb_or hfq hy') hc.2

theorem no_walks {p q : ℕ → ℕ} (hp0 : p 0 = 0) (hq0 : q 0 = 3)
    (hp_step : ∀ i : ℕ, p (i + 1) ∈ adjN.getD (p i) [])
    (hq_step : ∀ j : ℕ, q (j + 1) ∈ adjN.getD (q j) [])
    (hdisj : ∀ i j : ℕ, p i ≠ q j) : False := by
  have hu : 0 < nV := by decide
  have hv : 3 < nV := by decide
  have hp_lt : ∀ i, p i < nV := walk_lt (show p 0 < nV by omega) hp_step
  have hq_lt : ∀ j, q j < nV := walk_lt (show q 0 < nV by omega) hq_step
  have hpr : ∀ x, ((1 <<< 0 : ℕ)).testBit x = true → ∃ i, p i = x := by
    intro x hx
    rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow] at hx
    have : (0 : ℕ) = x := by simpa using hx
    subst this; exact ⟨0, hp0⟩
  have hqr : ∀ x, ((1 <<< 3 : ℕ)).testBit x = true → ∃ j, q j = x := by
    intro x hx
    rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow] at hx
    have : (3 : ℕ) = x := by simpa using hx
    subst this; exact ⟨0, hq0⟩
  have hfp : ∀ z, (0 : ℕ).testBit z = true → ∀ i, p i ≠ z := by
    intro z hz; simp at hz
  have hfq : ∀ z, (0 : ℕ).testBit z = true → ∀ j, q j ≠ z := by
    intro z hz; simp at hz
  exact checkWCert_sound hp_lt hq_lt hp_step hq_step hdisj mainWCert (1 <<< 0) (1 <<< 3) 0 0 hpr hqr hfp hfq mainWCert_ok

end PEqualNP.Outside.L_lib_28145_aux

theorem PEqualNP.Outside.L_lib_28145 : (let N : List (List ℕ) := [[1, 7], [2, 3], [3, 9], [4, 5], [5, 11], [6, 7], [0, 13], [8, 14], [1, 9], [10, 16], [3, 11], [12, 18], [5, 13], [7, 20], [15, 16], [8, 16], [17, 18], [10, 18], [19, 20], [12, 20], [1, 14]]
¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 3 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j))) := by
  intro N
  rintro ⟨p, q, hp0, hq0, hstep, hdisj⟩
  exact PEqualNP.Outside.L_lib_28145_aux.no_walks hp0 hq0 (fun i => (hstep i).1) (fun i => (hstep i).2) hdisj
