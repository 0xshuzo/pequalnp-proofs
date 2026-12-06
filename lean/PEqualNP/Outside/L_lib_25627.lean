import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25627_aux

def T (nv nc : ℕ) (var : ℕ→ℕ→ℕ) (neg : ℕ→ℕ→Bool) (a b : ℕ) : ℕ :=
    if b < nv then
      (if a = b then 6
       else if a + b = 2 * nv + 2 then 5
       else if b < a ∧ a + b < 2 * nv + 2 then 2
       else if b + 1 = nv+4*nc then 10 else 1)
    else if a < nv then
      (if (b - nv) % 4 = 1 ∨ (b - nv) % 4 = 3 then
         (if var ((b - nv) / 4) ((b - nv) % 4 / 2) = a then (if b + 1 = nv+4*nc then 4 else 8)
          else if var ((b - nv) / 4) ((b - nv) % 4 / 2) < a then 11
          else if b + 1 = nv+4*nc then 10 else 1)
       else 1)
    else if a = nv then
      (if (b - nv) % 4 = 0 ∨ (b - nv) % 4 = 2 then 6
       else if (b - nv) % 4 = 1 then (if neg ((b - nv) / 4) 0 = true then 7 else 3)
       else (if neg ((b - nv) / 4) 1 = true then 3 else 7))
    else if a = nv + 1 then
      (if (b - nv) % 4 = 0 then 5 else if (b - nv) % 4 = 1 then 1 else if (b - nv) % 4 = 2 then 12 else 10)
    else if a = nv + 2 then
      (if (b - nv) % 4 = 1 then 6
       else if (b - nv) % 4 = 2 then (if neg ((b - nv) / 4) 2 = true then 7 else 3)
       else 0)
    else
      (if (b - nv) % 4 = 1 then
         (if var ((b - nv) / 4) 2 + a = 2 * nv + 2 then 9
          else if var ((b - nv) / 4) 2 + a < 2 * nv + 2 then 11
          else 1)
       else if b + 1 = nv+4*nc then 10 else 1)

def Rel (t : ℕ) (pw pe pn ps : Bool) : Prop :=
    (t = 1 → pw = pe) ∧ (t = 2 → pn = ps) ∧ (t = 3 → pw = pn) ∧ (t = 4 → pw = ps) ∧
    (t = 5 → pe = pn) ∧ (t = 6 → pe = ps) ∧ (t = 7 → pw ≠ pn) ∧
    (t = 8 → pw = pe ∧ pe = ps) ∧ (t = 9 → pw = pe ∧ pe = pn) ∧
    (t = 11 → pw = pe ∧ pn = ps) ∧
    (t = 12 → pw = pe ∧ ¬ (pw = !pn ∧ !pn = ps))

abbrev Bits := ℕ→ℕ→Bool
abbrev Vars := ℕ→Bool
def clause (nv q t : ℕ) := nv+4*q+t
def mirror (nv i : ℕ) := 2*nv+2-i

def valid (nv nc : ℕ) (var : ℕ→ℕ→ℕ) (neg : Bits) (h v : Bits) : Prop :=
  ∀ a b, a<2*nv+3 → b<nv+4*nc →
    Rel (T nv nc var neg a b) (h a b) (h a (b+1)) (v a b) (v (a+1) b)

def sat (nc : ℕ) (var : ℕ→ℕ→ℕ) (neg : Bits) (x : Vars) : Prop :=
  ∀ q<nc, ¬ ((x (var q 0) != neg q 0) = (x (var q 1) != neg q 1) ∧
      (x (var q 1) != neg q 1) = (x (var q 2) != neg q 2))

theorem rel_one {w e n s : Bool} (h : Rel 1 w e n s) : w=e := h.1 rfl
theorem rel_two {w e n s : Bool} (h : Rel 2 w e n s) : n=s := h.2.1 rfl
theorem rel_five {w e n s : Bool} (h : Rel 5 w e n s) : e=n := h.2.2.2.2.1 rfl
theorem rel_six {w e n s : Bool} (h : Rel 6 w e n s) : e=s := h.2.2.2.2.2.1 rfl
theorem rel_eight {w e n s : Bool} (h : Rel 8 w e n s) : w=s := by
  have hh := h.2.2.2.2.2.2.2.1 rfl
  exact hh.1.trans hh.2
theorem rel_nine {w e n s : Bool} (h : Rel 9 w e n s) : w=n := by
  have hh := h.2.2.2.2.2.2.2.2.1 rfl
  exact hh.1.trans hh.2
theorem rel_eleven {w e n s : Bool} (h : Rel 11 w e n s) : n=s := (h.2.2.2.2.2.2.2.2.2.1 rfl).2
theorem rel_clause : ∀ w e n s : Bool, Rel 12 w e n s ↔
    w=e ∧ ¬ (w=Bool.not n ∧ Bool.not n=s) := by
  intro w e n s
  cases w <;> cases e <;> cases n <;> cases s <;> simp [Rel]

theorem rel_horizontal {t : ℕ} {w e n s : Bool} (h : Rel t w e n s)
    (ht : t=1 ∨ t=8 ∨ t=9 ∨ t=11) : w=e := by
  rcases ht with rfl|rfl|rfl|rfl
  · exact rel_one h
  · exact (h.2.2.2.2.2.2.2.1 rfl).1
  · exact (h.2.2.2.2.2.2.2.2.1 rfl).1
  · exact (h.2.2.2.2.2.2.2.2.2.1 rfl).1

theorem rel_top_input : ∀ (w e n s : Bool) (b : Prop) [Decidable b],
    Rel (if b then 4 else 8) w e n s → w=s := by
  intro w e n s b _ h
  by_cases hb : b
  · exact h.2.2.2.1 (if_pos hb)
  · rw [if_neg hb] at h
    exact rel_eight h

theorem rel_pos : ∀ z w e n s : Bool,
    Rel (if z=true then 7 else 3) w e n s ↔ w = (n != z) := by
  intro z w e n s
  cases z <;> cases w <;> cases n <;> simp [Rel]

theorem rel_inverse : ∀ z w e n s : Bool,
    Rel (if z=true then 3 else 7) w e n s ↔ w = Bool.not (n != z) := by
  intro z w e n s
  cases z <;> cases w <;> cases n <;> simp [Rel]

theorem xor_sym : ∀ x y z : Bool, x=(y != z) → y=(x != z) := by decide +kernel

theorem clause_div (nv q t : ℕ) (h : t<4) : (clause nv q t-nv)/4=q := by
  unfold clause
  omega

theorem clause_mod (nv q t : ℕ) (h : t<4) : (clause nv q t-nv)%4=t := by
  unfold clause
  omega

theorem varBounds {nv nc : ℕ} {v : ℕ→ℕ→ℕ}
    (h : ∀ q k, q<nc → k<3 → v q k<nv) {q : ℕ} (hq : q<nc) :
    v q 0<nv ∧ v q 1<nv ∧ v q 2<nv :=
  ⟨h q 0 hq (by decide),h q 1 hq (by decide),h q 2 hq (by decide)⟩

theorem propagate {f : ℕ→Bool} {s t : ℕ} (h : s≤t)
    (edge : ∀ a, s≤a → a<t → f a=f (a+1)) : f s=f t := by
  induction t with
  | zero =>
    have z : s=0 := by omega
    subst s
    rfl
  | succ t ih =>
    by_cases he : s=t+1
    · rw [he]
    · have hs : s≤t := by omega
      exact (ih hs (fun a ha ht => edge a ha (by omega))).trans (edge t hs (by omega))

theorem top_pass {nv nc : ℕ} {var : ℕ→ℕ→ℕ} {neg : Bits} {a b : ℕ}
    (ha : a<nv) (hb : a<b) (hB : b+1<nv+4*nc) :
    T nv nc var neg a b=1 ∨ T nv nc var neg a b=8 ∨
      T nv nc var neg a b=9 ∨ T nv nc var neg a b=11 := by
  have hz : b+1≠nv+4*nc := by omega
  by_cases h : b<nv
  · have h₁ : a≠b := by omega
    have h₂ : a+b≠2*nv+2 := by omega
    have h₃ : ¬ b<a := by omega
    simp [T,h,h₁,h₂,h₃,hz]
  · simp only [T,if_neg h,if_pos ha,if_neg hz]
    split_ifs <;> simp

theorem mirror_pass {nv nc : ℕ} {var : ℕ→ℕ→ℕ} {neg : Bits} {i b : ℕ}
    (hi : i<nv) (hb : i<b) (hB : b+1<nv+4*nc) :
    T nv nc var neg (mirror nv i) b=1 ∨ T nv nc var neg (mirror nv i) b=8 ∨
      T nv nc var neg (mirror nv i) b=9 ∨ T nv nc var neg (mirror nv i) b=11 := by
  have hz : b+1≠nv+4*nc := by omega
  have hm : nv+2 < mirror nv i := by unfold mirror; omega
  by_cases h : b<nv
  · have h₁ : mirror nv i≠b := by omega
    have h₂ : mirror nv i+b≠2*nv+2 := by unfold mirror; omega
    have h₃ : ¬ mirror nv i+b<2*nv+2 := by unfold mirror; omega
    simp [T,h,h₁,h₂,h₃,hz]
  · have hm₁ : ¬ mirror nv i<nv := by omega
    have hm₂ : mirror nv i≠nv := by omega
    have hm₃ : mirror nv i≠nv+1 := by omega
    have hm₄ : mirror nv i≠nv+2 := by omega
    simp only [T,if_neg h,if_neg hz,if_neg hm₁,if_neg hm₂,if_neg hm₃,if_neg hm₄]
    split_ifs <;> simp

theorem top_wire {nv nc : ℕ} {var : ℕ→ℕ→ℕ} {neg h v : Bits}
    (H : valid nv nc var neg h v) {a b : ℕ} (ha : a<nv) (hab : a<b) (hb : b<nv+4*nc) :
    h a (a+1)=h a b := by
  apply propagate (by omega)
  intro w hw hw'
  exact rel_horizontal (H a w (by omega) (by omega)) (top_pass ha (by omega) (by omega))

theorem lower_wire {nv nc : ℕ} {var : ℕ→ℕ→ℕ} {neg h v : Bits}
    (H : valid nv nc var neg h v) {i b : ℕ} (hi : i<nv) (hib : i<b) (hb : b<nv+4*nc) :
    h i (i+1)=h (mirror nv i) b := by
  have hM : mirror nv i+i=2*nv+2 := by unfold mirror; omega
  have hN : mirror nv i≠i := by omega
  have raw := H i i (by omega) (by omega)
  simp only [T,if_pos hi,ite_true] at raw
  have hv := propagate (f := fun a => v a i) (s := i+1) (t := mirror nv i) (by omega) (by
    intro a ha ha'
    have raw := H a i (by omega) (by omega)
    have he : a≠i := by omega
    have he' : a+i≠2*nv+2 := by omega
    have he'' : i<a ∧ a+i<2*nv+2 := by omega
    exact rel_two (by simpa only [T,if_pos hi,if_neg he,if_neg he',if_pos he''] using raw))
  have lower := H (mirror nv i) i (by omega) (by omega)
  simp only [T,if_pos hi,if_neg hN,if_pos hM] at lower
  have hh := propagate (f := h (mirror nv i)) (s := i+1) (t := b) (by omega) (by
    intro w hw hw'
    exact rel_horizontal (H _ _ (by omega) (by omega)) (mirror_pass hi (by omega) (by omega)))
  exact (rel_six raw).trans (hv.trans ((rel_five lower).symm.trans hh))

theorem enter_top {nv nc : ℕ} {var : ℕ→ℕ→ℕ} {neg h v : Bits}
    (H : valid nv nc var neg h v) (q t : ℕ) (hq : q<nc) (ht : t=1 ∨ t=3)
    (hw : var q (t/2)<nv) :
    v nv (clause nv q t)=h (var q (t/2)) (var q (t/2)+1) := by
  let a := var q (t/2)
  let b := clause nv q t
  have htd : t<4 := by omega
  have hqD : (b-nv)/4=q := clause_div _ _ _ htd
  have htM : (b-nv)%4=t := clause_mod _ _ _ htd
  have hba : a<b := by unfold b clause; omega
  have hb : b<nv+4*nc := by unfold b clause; omega
  have hbn : ¬ b<nv := by unfold b clause; omega
  have hi : T nv nc var neg a b=(if b+1=nv+4*nc then 4 else 8) := by
    simp [T,hbn,hw,hqD,htM,ht,a]
  have hI := H a b (by omega) hb
  rw [hi] at hI
  have hJ := rel_top_input _ _ _ _ _ hI
  have hV := propagate (f := fun z => v z b) (s := a+1) (t := nv) (by omega) (by
    intro z hz hz'
    have he : var q (t/2)≠z := by change a≠z; omega
    have he' : var q (t/2)<z := by change a<z; omega
    apply rel_eleven
    simpa only [T,if_neg hbn,if_pos hz',htM,if_pos ht,hqD,if_neg he,if_pos he'] using
      (H z b (by omega) hb))
  exact (hV.symm.trans hJ.symm).trans (top_wire H hw hba hb).symm

theorem enter_bottom {nv nc : ℕ} {var : ℕ→ℕ→ℕ} {neg h v : Bits}
    (H : valid nv nc var neg h v) (q : ℕ) (hq : q<nc) (hw : var q 2<nv) :
    v (nv+3) (clause nv q 1)=h (var q 2) (var q 2+1) := by
  let i := var q 2
  let b := clause nv q 1
  let a := mirror nv i
  have hA : i+a=2*nv+2 := by unfold a mirror; omega
  have hqD : (b-nv)/4=q := clause_div _ _ _ (by decide)
  have htM : (b-nv)%4=1 := clause_mod _ _ _ (by decide)
  have hba : i<b := by unfold b clause; omega
  have hb : b<nv+4*nc := by unfold b clause; omega
  have hbn : ¬ b<nv := by unfold b clause; omega
  have eqT {z : ℕ} (hz : nv+2<z) :
      T nv nc var neg z b=(if i+z=2*nv+2 then 9 else if i+z<2*nv+2 then 11 else 1) := by
    have h₁ : ¬ z<nv := by omega
    have h₂ : z≠nv := by omega
    have h₃ : z≠nv+1 := by omega
    have h₄ : z≠nv+2 := by omega
    simp [T,hbn,h₁,h₂,h₃,h₄,hqD,htM,i]
  have hI := H a b (by omega) hb
  rw [eqT (by omega),if_pos hA] at hI
  have hV := propagate (f := fun z => v z b) (s := nv+3) (t := a) (by omega) (by
    intro z hz hz'
    have h₁ : i+z≠2*nv+2 := by omega
    have h₂ : i+z<2*nv+2 := by omega
    apply rel_eleven
    simpa only [eqT (by omega : nv+2<z),if_neg h₁,if_pos h₂] using H z b (by omega) hb)
  exact hV.trans ((rel_nine hI).symm.trans (lower_wire H hw hba hb).symm)

theorem horizontal_clause {nv nc : ℕ} {var : ℕ→ℕ→ℕ} {neg h v : Bits}
    (H : valid nv nc var neg h v) {q : ℕ} (hq : q<nc)
    {a t : ℕ} (ha : a<2*nv+3) (ht : t<4) :
    Rel (T nv nc var neg a (clause nv q t)) (h a (clause nv q t)) (h a (clause nv q (t+1)))
      (v a (clause nv q t)) (v (a+1) (clause nv q t)) := by
  have hB : clause nv q t<nv+4*nc := by unfold clause; omega
  have he : clause nv q t+1=clause nv q (t+1) := by unfold clause; omega
  rw [← he]; exact H a _ ha hB

theorem frame {nv nc : ℕ} {var : ℕ→ℕ→ℕ} {neg : Bits}
    (q t : ℕ) (ht : t<4) :
    (T nv nc var neg nv (clause nv q t) =
      (if t=0 ∨ t=2 then 6 else if t=1 then (if neg q 0=true then 7 else 3) else (if neg q 1=true then 3 else 7))) ∧
    (T nv nc var neg (nv+1) (clause nv q t) =
      (if t=0 then 5 else if t=1 then 1 else if t=2 then 12 else 10)) ∧
    (T nv nc var neg (nv+2) (clause nv q t) =
      (if t=1 then 6 else if t=2 then (if neg q 2=true then 7 else 3) else 0)) := by
  have hb : ¬ clause nv q t<nv := by unfold clause; omega
  have h₁ : ¬ nv+1<nv := by omega
  have h₂ : ¬ nv+2<nv := by omega
  have h₃ : nv+1≠nv := by omega
  have h₄ : nv+2≠nv := by omega
  have h₅ : nv+2≠nv+1 := by omega
  simp [T,hb,h₁,h₂,h₃,h₄,h₅,clause_div nv q t ht,clause_mod nv q t ht]

theorem sound {nv nc : ℕ} {var : ℕ→ℕ→ℕ} {neg h v : Bits}
    (hv : ∀ q k, q<nc → k<3 → var q k<nv) (H : valid nv nc var neg h v) :
    sat nc var neg (fun j => h j (j+1)) := by
  intro q hq
  let c := clause nv q
  obtain ⟨v0,v1,v2⟩ := varBounds hv hq
  have hF : v nv (c 1)=h (var q 0) (var q 0+1) := enter_top H q 1 hq (Or.inl rfl) v0
  have hS : v nv (c 3)=h (var q 1) (var q 1+1) := enter_top H q 3 hq (Or.inr rfl) v1
  have hT : v (nv+3) (c 1)=h (var q 2) (var q 2+1) := enter_bottom H q hq v2
  have cell (a t : ℕ) (ha : a<2*nv+3) (ht : t<4) := horizontal_clause H hq ha ht
  have f0 := cell nv 0 (by omega) (by decide)
  have f1 := cell nv 1 (by omega) (by decide)
  have f2 := cell nv 2 (by omega) (by decide)
  have f3 := cell nv 3 (by omega) (by decide)
  have g0 := cell (nv+1) 0 (by omega) (by decide)
  have g1 := cell (nv+1) 1 (by omega) (by decide)
  have g2 := cell (nv+1) 2 (by omega) (by decide)
  have j1 := cell (nv+2) 1 (by omega) (by decide)
  have j2 := cell (nv+2) 2 (by omega) (by decide)
  simp only [(frame q 0 (by decide)).1,(frame q 1 (by decide)).1,(frame q 2 (by decide)).1,
    (frame q 3 (by decide)).1,(frame q 0 (by decide)).2.1,(frame q 1 (by decide)).2.1,
    (frame q 2 (by decide)).2.1,(frame q 1 (by decide)).2.2,(frame q 2 (by decide)).2.2] at *
  have e0 : h (nv+1) (c 2) = (h (var q 0) (var q 0+1) != neg q 0) := by
    have L := (rel_pos _ _ _ _ _).mp (by simpa using f1)
    rw [hF] at L
    exact (rel_one (by simpa using g1)).symm.trans
      ((rel_five (by simpa using g0)).trans ((rel_six (by simpa using f0)).symm.trans L))
  have e1 : v (nv+1) (c 2) = Bool.not (h (var q 1) (var q 1+1) != neg q 1) := by
    have L := (rel_inverse _ _ _ _ _).mp (by simpa using f3)
    rw [hS] at L
    exact (rel_six (by simpa using f2)).symm.trans L
  have e2 : v (nv+2) (c 2) = (h (var q 2) (var q 2+1) != neg q 2) := by
    have L := (rel_pos (neg q 2) (h (nv+2) (c 2)) _ (v (nv+2) (c 2)) _).mp (by simpa using j2)
    have R := rel_six (by simpa using j1)
    rw [hT] at R
    exact (xor_sym _ _ _ L).trans (congrArg (fun z : Bool => z != neg q 2) R)
  have no := ((rel_clause (h (nv+1) (c 2)) _ (v (nv+1) (c 2)) (v (nv+2) (c 2))).mp (by simpa using g2)).2
  rwa [e0,e1,e2,Bool.not_not] at no

def lit (var : ℕ→ℕ→ℕ) (neg : Bits) (x : Vars) (q t : ℕ) :=
  x (var q t) != neg q t

def Hc (nv : ℕ) (var : ℕ→ℕ→ℕ) (neg : Bits) (x : Vars) (a q t : ℕ) : Bool :=
  if a<nv then x a
  else if a=nv then
    (if t=1 then lit var neg x q 0 else if t=3 then Bool.not (lit var neg x q 1) else false)
  else if a=nv+1 then
    (if t=0 then false else lit var neg x q 0)
  else if a=nv+2 then
    (if t=2 then x (var q 2) else false)
  else x (mirror nv a)

def Vc (nv : ℕ) (var : ℕ→ℕ→ℕ) (neg : Bits) (x : Vars) (a q t : ℕ) : Bool :=
  if a≤nv then
    (if t=1 then x (var q 0) else if t=3 then x (var q 1) else false)
  else if a=nv+1 then
    (if t=0 then lit var neg x q 0 else if t=2 then Bool.not (lit var neg x q 1) else false)
  else if a=nv+2 then
    (if t=2 then lit var neg x q 2 else false)
  else if t=1 then x (var q 2) else false

def Hb (nv : ℕ) (var : ℕ→ℕ→ℕ) (neg : Bits) (x : Vars) (a b : ℕ) : Bool :=
  Hc nv var neg x a ((b-nv)/4) ((b-nv)%4)

def Vb (nv : ℕ) (var : ℕ→ℕ→ℕ) (neg : Bits) (x : Vars) (a b : ℕ) : Bool :=
  if b<nv then x b else Vc nv var neg x a ((b-nv)/4) ((b-nv)%4)

theorem hb_eval (nv : ℕ) (var : ℕ→ℕ→ℕ) (neg : Bits) (x : Vars) (a q t : ℕ) (ht : t<4) :
    Hb nv var neg x a (clause nv q t) = Hc nv var neg x a q t := by
  simp [Hb,clause_div nv q t ht,clause_mod nv q t ht]

theorem vb_eval (nv : ℕ) (var : ℕ→ℕ→ℕ) (neg : Bits) (x : Vars) (a q t : ℕ) (ht : t<4) :
    Vb nv var neg x a (clause nv q t) = Vc nv var neg x a q t := by
  have he : ¬ clause nv q t<nv := by unfold clause; omega
  simp [Vb,he,clause_div nv q t ht,clause_mod nv q t ht]

theorem top_H {nv : ℕ} {var : ℕ→ℕ→ℕ} {neg : Bits} {x : Vars} {a : ℕ} (ha : a<nv) (b : ℕ) :
    Hb nv var neg x a b=x a := by simp [Hb,Hc,ha]

theorem bottom_H {nv : ℕ} {var : ℕ→ℕ→ℕ} {neg : Bits} {x : Vars} {a : ℕ} (ha : nv+2<a) (b : ℕ) :
    Hb nv var neg x a b=x (mirror nv a) := by
  have h₁ : ¬ a<nv := by omega
  have h₂ : a≠nv := by omega
  have h₃ : a≠nv+1 := by omega
  have h₄ : a≠nv+2 := by omega
  simp [Hb,Hc,h₁,h₂,h₃,h₄]

theorem raw_fit {nv nc : ℕ} {var : ℕ→ℕ→ℕ} {neg : Bits} {x : Vars} {a b : ℕ} (hb : b<nv) :
    Rel (T nv nc var neg a b) (Hb nv var neg x a b) (Hb nv var neg x a (b+1))
      (Vb nv var neg x a b) (Vb nv var neg x (a+1) b) := by
  simp only [T,if_pos hb,Vb]
  by_cases he : a=b
  · subst a
    simp [Rel,top_H hb]
  · rw [if_neg he]
    by_cases hs : a+b=2*nv+2
    · rw [if_pos hs]
      have hM : mirror nv a=b := by unfold mirror; omega
      simp [Rel,bottom_H (show nv+2<a by omega),hM]
    · rw [if_neg hs]
      by_cases hlt : b<a ∧ a+b<2*nv+2
      · simp [Rel,hlt]
      · rw [if_neg hlt]
        split
        · simp [Rel]
        · by_cases ha : a<nv
          · simp [Rel,top_H ha]
          · have hB : nv+2<a := by by_contra! hn; exact hlt ⟨by omega,by omega⟩
            simp [Rel,bottom_H hB]

theorem top_fit {nv nc : ℕ} {var : ℕ→ℕ→ℕ} {neg : Bits} {x : Vars}
    {a q t : ℕ} (ha : a<nv) (ht : t<4) :
    Rel (T nv nc var neg a (clause nv q t))
      (Hb nv var neg x a (clause nv q t)) (Hb nv var neg x a (clause nv q t+1))
      (Vb nv var neg x a (clause nv q t)) (Vb nv var neg x (a+1) (clause nv q t)) := by
  have hB : ¬ clause nv q t<nv := by unfold clause; omega
  rw [top_H ha,top_H ha,vb_eval _ _ _ _ _ _ _ ht,vb_eval _ _ _ _ _ _ _ ht]
  simp only [T,if_neg hB,if_pos ha,clause_div _ _ _ ht,clause_mod _ _ _ ht,Vc,
    if_pos (show a≤nv by omega),if_pos (show a+1≤nv by omega)]
  have hk : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
  rcases hk with rfl|rfl|rfl|rfl
  · simp [Rel]
  · norm_num
    split_ifs with h₁ h₂ h₃ h₄ <;> simp [Rel,h₁] at *
  · simp [Rel]
  · norm_num
    split_ifs with h₁ h₂ h₃ h₄ <;> simp [Rel,h₁] at *

theorem bottom_fit {nv nc : ℕ} {var : ℕ→ℕ→ℕ} {neg : Bits} {x : Vars}
    {a q t : ℕ} (ha : nv+2<a) (ht : t<4) :
    Rel (T nv nc var neg a (clause nv q t))
      (Hb nv var neg x a (clause nv q t)) (Hb nv var neg x a (clause nv q t+1))
      (Vb nv var neg x a (clause nv q t)) (Vb nv var neg x (a+1) (clause nv q t)) := by
  have hB : ¬ clause nv q t<nv := by unfold clause; omega
  rw [bottom_H ha,bottom_H ha,vb_eval _ _ _ _ _ _ _ ht,vb_eval _ _ _ _ _ _ _ ht]
  have L : ¬ a<nv := by omega
  have K : a≠nv := by omega
  have J : a≠nv+1 := by omega
  have I : a≠nv+2 := by omega
  have L₁ : ¬ a≤nv := by omega
  have K₁ : ¬ a+1≤nv := by omega
  have J₁ : a+1≠nv+1 := by omega
  have I₁ : a+1≠nv+2 := by omega
  simp only [T,if_neg hB,if_neg L,if_neg K,if_neg J,if_neg I,
    clause_div _ _ _ ht,clause_mod _ _ _ ht,Vc,if_neg L₁,if_neg K₁,if_neg J₁,if_neg I₁]
  by_cases he : t=1
  · subst t
    simp only [ite_true]
    by_cases ho : var q 2+a=2*nv+2
    · have e : mirror nv a=var q 2 := by unfold mirror; omega
      simp [Rel,ho,e]
    · split_ifs <;> simp [Rel] at *
  · split_ifs <;> simp [Rel] at *

theorem middle_fit {nv nc : ℕ} {var : ℕ→ℕ→ℕ} {neg : Bits} {x : Vars}
    {q t : ℕ} (ht : t<4) (hSat : sat nc var neg x) (hq : q<nc) :
    let h := Hb nv var neg x
    let v := Vb nv var neg x
    let b := clause nv q t
    ∀ a, nv≤a → a≤nv+2 →
      Rel (T nv nc var neg a b) (h a b) (h a (b+1)) (v a b) (v (a+1) b) := by
  intro h v b a ha ha'
  have A₁ : ¬ nv+1<nv := by omega
  have A₂ : ¬ nv+2<nv := by omega
  have A₃ : ¬ nv+3<nv := by omega
  have B₁ : ¬ nv+1≤nv := by omega
  have B₂ : ¬ nv+2≤nv := by omega
  have B₃ : ¬ nv+3≤nv := by omega
  have C₁ : nv+1≠nv := by omega
  have C₂ : nv+2≠nv := by omega
  have D₁ : nv+2≠nv+1 := by omega
  have D₂ : nv+1≠nv+2 := by omega
  have D₃ : nv+3≠nv+1 := by omega
  have D₄ : nv+3≠nv+2 := by omega
  have S₁ : (nv+1)+1=nv+2 := by omega
  have S₂ : (nv+2)+1=nv+3 := by omega
  have hv1 := vb_eval nv var neg x a q t ht
  have hv2 := vb_eval nv var neg x (a+1) q t ht
  have hh1 := hb_eval nv var neg x a q t ht
  have hh2 : h a (b+1)=Hc nv var neg x a (q+(t+1)/4) ((t+1)%4) := by
    have he : b+1=clause nv (q+(t+1)/4) ((t+1)%4) := by
      dsimp [b,clause]
      omega
    rw [he]
    exact hb_eval _ _ _ _ _ _ _ (Nat.mod_lt _ (by decide))
  change Rel (T nv nc var neg a b) (h a b) (h a (b+1)) (v a b) (v (a+1) b)
  rw [hh2]
  change Rel (T nv nc var neg a (clause nv q t)) _ _ _ _
  dsimp only [h,v,b]
  rw [hh1,hv1,hv2]
  have row : a=nv ∨ a=nv+1 ∨ a=nv+2 := by omega
  have col : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
  have Fs := frame (nv := nv) (nc := nc) (var := var) (neg := neg) q t ht
  rcases row with rfl|rfl|rfl <;> rcases col with rfl|rfl|rfl|rfl
  all_goals simp only [Fs.1,Fs.2.1,Fs.2.2,Hc,Vc,S₁,S₂]
  all_goals try norm_num [A₁,A₂,A₃,B₁,B₂,B₃,C₁,C₂,D₁,D₂,D₃,D₄]
  all_goals first
    | exact (rel_pos _ _ _ _ _).2 rfl
    | exact (rel_inverse _ _ _ _ _).2 rfl
    | exact (rel_pos _ _ _ _ _).2 (xor_sym (lit var neg x q 2) (x (var q 2)) (neg q 2) rfl)
    | exact (rel_clause _ _ _ _).2 ⟨rfl,by simpa only [Bool.not_not,lit] using hSat q hq⟩
    | simp [Rel]

theorem complete {nv nc : ℕ} {var : ℕ→ℕ→ℕ} {neg : Bits} {x : Vars} (h : sat nc var neg x) :
    valid nv nc var neg (Hb nv var neg x) (Vb nv var neg x) := by
  intro a b ha hb
  by_cases hB : b<nv
  · exact raw_fit hB
  · let q := (b-nv)/4
    let t := (b-nv)%4
    have hq : q<nc := by dsimp [q]; omega
    have ht : t<4 := by dsimp [t]; omega
    have he : b=clause nv q t := by dsimp [clause,q,t]; omega
    rw [he]
    rcases Nat.lt_or_ge a nv with hL|hR
    · exact top_fit hL ht
    · rcases le_or_gt a (nv+2) with hM|hG
      · exact middle_fit ht h hq a hR hM
      · exact bottom_fit hG ht

theorem equivalent {nv nc : ℕ} (var : ℕ→ℕ→ℕ) (neg : Bits)
    (hv : ∀ q k, q<nc → k<3 → var q k<nv) :
    (∃ h v, valid nv nc var neg h v) ↔ ∃ x, sat nc var neg x := by
  constructor
  · rintro ⟨h,v,H⟩
    exact ⟨_,sound hv H⟩
  · rintro ⟨x,H⟩
    exact ⟨_,_,complete H⟩

end PEqualNP.Outside.L_lib_25627_aux

theorem PEqualNP.Outside.L_lib_25627 :
    ∀ (nv nc : ℕ) (var : ℕ → ℕ → ℕ) (neg : ℕ → ℕ → Bool),
  (∀ q k : ℕ, q < nc → k < 3 → var q k < nv) →
  let TR : ℕ := 2 * nv + 3
  let TC : ℕ := nv + 4 * nc
  let T : ℕ → ℕ → ℕ := fun a b =>
    if b < nv then
      (if a = b then 6
       else if a + b = 2 * nv + 2 then 5
       else if b < a ∧ a + b < 2 * nv + 2 then 2
       else if b + 1 = TC then 10 else 1)
    else if a < nv then
      (if (b - nv) % 4 = 1 ∨ (b - nv) % 4 = 3 then
         (if var ((b - nv) / 4) ((b - nv) % 4 / 2) = a then (if b + 1 = TC then 4 else 8)
          else if var ((b - nv) / 4) ((b - nv) % 4 / 2) < a then 11
          else if b + 1 = TC then 10 else 1)
       else 1)
    else if a = nv then
      (if (b - nv) % 4 = 0 ∨ (b - nv) % 4 = 2 then 6
       else if (b - nv) % 4 = 1 then (if neg ((b - nv) / 4) 0 = true then 7 else 3)
       else (if neg ((b - nv) / 4) 1 = true then 3 else 7))
    else if a = nv + 1 then
      (if (b - nv) % 4 = 0 then 5 else if (b - nv) % 4 = 1 then 1 else if (b - nv) % 4 = 2 then 12 else 10)
    else if a = nv + 2 then
      (if (b - nv) % 4 = 1 then 6
       else if (b - nv) % 4 = 2 then (if neg ((b - nv) / 4) 2 = true then 7 else 3)
       else 0)
    else
      (if (b - nv) % 4 = 1 then
         (if var ((b - nv) / 4) 2 + a = 2 * nv + 2 then 9
          else if var ((b - nv) / 4) 2 + a < 2 * nv + 2 then 11
          else 1)
       else if b + 1 = TC then 10 else 1)
  let relS : ℕ → Bool → Bool → Bool → Bool → Prop := fun t pw pe pn ps =>
    (t = 1 → pw = pe) ∧ (t = 2 → pn = ps) ∧ (t = 3 → pw = pn) ∧ (t = 4 → pw = ps) ∧
    (t = 5 → pe = pn) ∧ (t = 6 → pe = ps) ∧ (t = 7 → pw ≠ pn) ∧
    (t = 8 → pw = pe ∧ pe = ps) ∧ (t = 9 → pw = pe ∧ pe = pn) ∧
    (t = 11 → pw = pe ∧ pn = ps) ∧
    (t = 12 → pw = pe ∧ ¬ (pw = !pn ∧ !pn = ps))
  ((∃ hb vb : ℕ → ℕ → Bool, ∀ a b : ℕ, a < TR → b < TC →
      relS (T a b) (hb a b) (hb a (b + 1)) (vb a b) (vb (a + 1) b)) ↔
   (∃ x : ℕ → Bool, ∀ q : ℕ, q < nc →
      ¬ ((x (var q 0) != neg q 0) = (x (var q 1) != neg q 1) ∧
         (x (var q 1) != neg q 1) = (x (var q 2) != neg q 2)))) := by
  intro nv nc var neg hv
  exact PEqualNP.Outside.L_lib_25627_aux.equivalent var neg hv
