import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28132

inductive Tr where
  | lf : Tr
  | tip : List Nat → Tr
  | nd : Tr → Tr → Tr

def lv (a : Nat → Bool) (l : Nat) : Bool := if l % 2 = 0 then a (l / 2) else !a (l / 2)

def cv (a : Nat → Bool) (c : List Nat) : Bool := c.any (lv a)

def TrAll (P : List Nat → Prop) : Tr → Prop
  | .lf => True
  | .tip c => P c
  | .nd l r => TrAll P l ∧ TrAll P r

noncomputable def tget (t : Tr) : Nat → Option (List Nat) :=
  Tr.rec (motive := fun _ => Nat → Option (List Nat)) (fun _ => none) (fun c _ => some c)
    (fun _ _ gl gr k => Bool.rec (motive := fun _ => Option (List Nat)) (gr (Nat.div k 2)) (gl (Nat.div k 2))
      (Nat.beq (Nat.mod k 2) 0)) t

noncomputable def kl (t : Tr) : Tr := Tr.rec (motive := fun _ => Tr) Tr.lf (fun _ => Tr.lf) (fun l _ _ _ => l) t

noncomputable def kr (t : Tr) : Tr := Tr.rec (motive := fun _ => Tr) Tr.lf (fun _ => Tr.lf) (fun _ r _ _ => r) t

noncomputable def tins (c : List Nat) (D : Nat) : Tr → Nat → Tr :=
  Nat.rec (motive := fun _ => Tr → Nat → Tr) (fun _ _ => Tr.tip c)
    (fun _ ih t k => Bool.rec (motive := fun _ => Tr) (Tr.nd (kl t) (ih (kr t) (Nat.div k 2)))
      (Tr.nd (ih (kl t) (Nat.div k 2)) (kr t)) (Nat.beq (Nat.mod k 2) 0)) D

noncomputable def tbuild (D : Nat) (F : List (List Nat)) : Tr → Nat → Tr :=
  List.rec (motive := fun _ => Tr → Nat → Tr) (fun t _ => t)
    (fun c _ ih t k => ih (tins c D t k) (Nat.succ k)) F

def neg (l : Nat) : Nat := if l % 2 = 0 then l + 1 else l - 1

def bt (fs x : Nat) : Bool := Nat.beq (Nat.mod (Nat.shiftRight fs x) 2) 1

noncomputable def initF (c : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun l _ r => Nat.lor r (Nat.pow 2 l)) c

noncomputable def unk (fs : Nat) (d : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) [] (fun x _ r => Bool.rec (motive := fun _ => List Nat) (x :: r) r (bt fs x)) d

noncomputable def step (u : List Nat) (k : Nat → Bool) (fs : Nat) : Bool :=
  List.rec (motive := fun _ => Bool) true
    (fun l r _ => List.rec (motive := fun _ => Bool) (k (Nat.lor fs (Nat.pow 2 (neg l)))) (fun _ _ _ => false) r) u

noncomputable def rup (t : Tr) (hs : List Nat) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => false)
    (fun h _ ih fs => Option.rec (motive := fun _ => Bool) false (fun d => step (unk fs d) ih fs) (tget t h)) hs

noncomputable def lrun (D : Nat) (ps : List (List Nat × List Nat)) : Tr → Nat → Bool :=
  List.rec (motive := fun _ => Tr → Nat → Bool) (fun _ _ => false)
    (fun p _ ih t k => rup t p.2 (initF p.1) && (p.1.isEmpty || ih (tins p.1 D t k) (Nat.succ k))) ps

noncomputable def unpack (B : Nat) (fuel : Nat) : Nat → List Nat :=
  Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun _ ih n => Bool.rec (motive := fun _ => List Nat) (Nat.sub (Nat.mod n B) 1 :: ih (Nat.div n B)) []
      (Nat.beq n 0)) fuel

noncomputable def dec (B n : Nat) : List Nat × List Nat :=
  List.rec (motive := fun _ => List Nat × List Nat) ([], []) (fun k r _ => (r.take k, r.drop k)) (unpack B 255 n)

noncomputable def lchk (D B : Nat) (F : List (List Nat)) (cert : List Nat) : Bool :=
  lrun D (cert.map (dec B)) (tbuild D F Tr.lf 0) F.length

theorem tget_lf (k : Nat) : tget Tr.lf k = none := rfl

theorem tget_tip (c : List Nat) (k : Nat) : tget (Tr.tip c) k = some c := rfl

theorem tget_nd (l r : Tr) (k : Nat) :
    tget (Tr.nd l r) k = Bool.rec (motive := fun _ => Option (List Nat)) (tget r (Nat.div k 2)) (tget l (Nat.div k 2))
      (Nat.beq (Nat.mod k 2) 0) := rfl

theorem tins_zero (c : List Nat) (t : Tr) (k : Nat) : tins c 0 t k = Tr.tip c := rfl

theorem tins_succ (c : List Nat) (d : Nat) (t : Tr) (k : Nat) :
    tins c (d + 1) t k = Bool.rec (motive := fun _ => Tr) (Tr.nd (kl t) (tins c d (kr t) (Nat.div k 2)))
      (Tr.nd (tins c d (kl t) (Nat.div k 2)) (kr t)) (Nat.beq (Nat.mod k 2) 0) := rfl

theorem tbuild_nil (D : Nat) (t : Tr) (k : Nat) : tbuild D [] t k = t := rfl

theorem tbuild_cons (D : Nat) (c : List Nat) (F : List (List Nat)) (t : Tr) (k : Nat) :
    tbuild D (c :: F) t k = tbuild D F (tins c D t k) (Nat.succ k) := rfl

theorem initF_nil : initF [] = 0 := rfl

theorem initF_cons (l : Nat) (c : List Nat) : initF (l :: c) = Nat.lor (initF c) (Nat.pow 2 l) := rfl

theorem unk_cons (fs x : Nat) (d : List Nat) :
    unk fs (x :: d) = Bool.rec (motive := fun _ => List Nat) (x :: unk fs d) (unk fs d) (bt fs x) := rfl

theorem step_one (l : Nat) (k : Nat → Bool) (fs : Nat) : step [l] k fs = k (Nat.lor fs (Nat.pow 2 (neg l))) := rfl

theorem step_two (l m : Nat) (r : List Nat) (k : Nat → Bool) (fs : Nat) : step (l :: m :: r) k fs = false := rfl

theorem rup_nil (t : Tr) (fs : Nat) : rup t [] fs = false := rfl

theorem rup_cons (t : Tr) (h : Nat) (hs : List Nat) (fs : Nat) :
    rup t (h :: hs) fs = Option.rec (motive := fun _ => Bool) false (fun d => step (unk fs d) (rup t hs) fs) (tget t h) :=
  rfl

theorem lrun_nil (D : Nat) (t : Tr) (k : Nat) : lrun D [] t k = false := rfl

theorem lrun_cons (D : Nat) (p : List Nat × List Nat) (ps : List (List Nat × List Nat)) (t : Tr) (k : Nat) :
    lrun D (p :: ps) t k = (rup t p.2 (initF p.1) && (p.1.isEmpty || lrun D ps (tins p.1 D t k) (Nat.succ k))) := rfl

theorem kl_all (P : List Nat → Prop) (t : Tr) (ht : TrAll P t) : TrAll P (kl t) := by
  cases t with
  | lf => exact trivial
  | tip c => exact trivial
  | nd l r => simp only [TrAll] at ht; exact ht.1

theorem kr_all (P : List Nat → Prop) (t : Tr) (ht : TrAll P t) : TrAll P (kr t) := by
  cases t with
  | lf => exact trivial
  | tip c => exact trivial
  | nd l r => simp only [TrAll] at ht; exact ht.2

theorem tget_all (P : List Nat → Prop) (t : Tr) :
    ∀ (k : Nat) (c : List Nat), TrAll P t → tget t k = some c → P c := by
  induction t with
  | lf => intro k c _ h; rw [tget_lf] at h; cases h
  | tip d => intro k c ht h; rw [tget_tip] at h; cases h; exact ht
  | nd l r ihl ihr =>
    intro k c ht h
    simp only [TrAll] at ht
    rw [tget_nd] at h
    cases hb : Nat.beq (Nat.mod k 2) 0
    · rw [hb] at h; exact ihr _ c ht.2 h
    · rw [hb] at h; exact ihl _ c ht.1 h

theorem tins_all (P : List Nat → Prop) (c : List Nat) (hc : P c) :
    ∀ (d : Nat) (t : Tr) (k : Nat), TrAll P t → TrAll P (tins c d t k) := by
  intro d
  induction d with
  | zero => intro t k _; rw [tins_zero]; exact hc
  | succ d ih =>
    intro t k ht
    have h1 := kl_all P t ht
    have h2 := kr_all P t ht
    rw [tins_succ]
    cases Nat.beq (Nat.mod k 2) 0
    · show TrAll P (Tr.nd (kl t) (tins c d (kr t) (Nat.div k 2)))
      simp only [TrAll]; exact ⟨h1, ih _ _ h2⟩
    · show TrAll P (Tr.nd (tins c d (kl t) (Nat.div k 2)) (kr t))
      simp only [TrAll]; exact ⟨ih _ _ h1, h2⟩

theorem tbuild_all (P : List Nat → Prop) (D : Nat) :
    ∀ (F : List (List Nat)) (t : Tr) (k : Nat), TrAll P t → (∀ c ∈ F, P c) → TrAll P (tbuild D F t k) := by
  intro F
  induction F with
  | nil => intro t k ht _; rw [tbuild_nil]; exact ht
  | cons c F ih =>
    intro t k ht hF
    rw [tbuild_cons]
    exact ih _ _ (tins_all P c (hF c (by simp)) D t k ht) (fun x hx => hF x (by simp [hx]))

theorem lv_neg (a : Nat → Bool) (l : Nat) : lv a (neg l) = !lv a l := by
  unfold lv neg
  by_cases h : l % 2 = 0
  · have h1 : ¬ (l + 1) % 2 = 0 := by omega
    have h2 : (l + 1) / 2 = l / 2 := by omega
    simp only [ite_eq_left h, ite_eq_right h1, h2]
  · have h1 : (l - 1) % 2 = 0 := by omega
    have h2 : (l - 1) / 2 = l / 2 := by omega
    simp only [ite_eq_right h, ite_eq_left h1, h2, Bool.not_not]

theorem lv_pos (a : Nat → Bool) (k : Nat) : lv a (2 * k) = a k := by
  unfold lv
  have h1 : 2 * k % 2 = 0 := by omega
  have h2 : 2 * k / 2 = k := by omega
  rw [ite_eq_left h1, h2]

theorem lv_negv (a : Nat → Bool) (k : Nat) : lv a (2 * k + 1) = !a k := by
  unfold lv
  have h1 : ¬ (2 * k + 1) % 2 = 0 := by omega
  have h2 : (2 * k + 1) / 2 = k := by omega
  rw [ite_eq_right h1, h2]

theorem beq_dec (m n : Nat) : Nat.beq m n = decide (m = n) := by
  cases h : Nat.beq m n
  · have : m ≠ n := Nat.ne_of_beq_eq_false h
    simp [this]
  · have : m = n := Nat.eq_of_beq_eq_true h
    simp [this]

theorem bt_eq (fs x : Nat) : bt fs x = Nat.testBit fs x := by
  rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow]
  exact beq_dec _ _

theorem bt_zero (x : Nat) : bt 0 x = false := by
  rw [bt_eq, Nat.zero_testBit]

theorem bt_or (fs l x : Nat) : bt (Nat.lor fs (Nat.pow 2 l)) x = (bt fs x || decide (l = x)) := by
  rw [bt_eq, bt_eq]
  show Nat.testBit (fs ||| 2 ^ l) x = _
  rw [Nat.testBit_or, Nat.testBit_two_pow]

theorem initF_bit (c : List Nat) : ∀ x, bt (initF c) x = true → x ∈ c := by
  induction c with
  | nil => intro x h; rw [initF_nil, bt_zero] at h; cases h
  | cons l c ih =>
    intro x h
    rw [initF_cons, bt_or, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact List.mem_cons_of_mem _ (ih x h)
    · subst h; simp

theorem mem_unk (fs y : Nat) (d : List Nat) (hy : y ∈ d) (hb : bt fs y = false) : y ∈ unk fs d := by
  induction d with
  | nil => cases hy
  | cons x d ih =>
    rw [unk_cons]
    rcases List.mem_cons.1 hy with h | h
    · rw [h] at hb ⊢
      rw [hb]
      show x ∈ x :: unk fs d
      simp
    · cases bt fs x
      · show y ∈ x :: unk fs d
        exact List.mem_cons_of_mem _ (ih h)
      · show y ∈ unk fs d
        exact ih h

theorem rup_sound (a : Nat → Bool) (t : Tr) (ht : TrAll (fun c => cv a c = true) t) :
    ∀ (hs : List Nat) (fs : Nat), (∀ l, bt fs l = true → lv a l = false) → rup t hs fs = true → False := by
  intro hs
  induction hs with
  | nil => intro fs _ h; rw [rup_nil] at h; cases h
  | cons h hs ih =>
    intro fs hfs hr
    rw [rup_cons] at hr
    cases hg : tget t h with
    | none => rw [hg] at hr; cases hr
    | some d =>
      rw [hg] at hr
      change step (unk fs d) (rup t hs) fs = true at hr
      have hd : cv a d = true := tget_all (fun c => cv a c = true) t h d ht hg
      obtain ⟨y, hy, hyv⟩ : ∃ y, y ∈ d ∧ lv a y = true := by
        unfold cv at hd; exact List.any_eq_true.1 hd
      have hyb : bt fs y = false := by
        cases hb : bt fs y
        · rfl
        · have := hfs y hb; rw [hyv] at this; cases this
      have hyu := mem_unk fs y d hy hyb
      cases hu : unk fs d with
      | nil => rw [hu] at hyu; cases hyu
      | cons l rest =>
        cases rest with
        | nil =>
          rw [hu, step_one] at hr
          apply ih _ _ hr
          intro x hx
          rw [bt_or, Bool.or_eq_true, decide_eq_true_eq] at hx
          rcases hx with hx | hx
          · exact hfs x hx
          · subst hx
            rw [hu] at hyu
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hyu
            subst hyu
            rw [lv_neg, hyv]; rfl
        | cons m rest2 => rw [hu, step_two] at hr; cases hr

theorem rup_clause (a : Nat → Bool) (t : Tr) (ht : TrAll (fun c => cv a c = true) t) (c hs : List Nat)
    (h : rup t hs (initF c) = true) : cv a c = true := by
  cases hc : cv a c
  · exfalso
    apply rup_sound a t ht hs (initF c) _ h
    intro x hx
    have hxc := initF_bit c x hx
    cases hv : lv a x
    · rfl
    · have : cv a c = true := by unfold cv; exact List.any_eq_true.2 ⟨x, hxc, hv⟩
      rw [hc] at this; cases this
  · rfl

theorem lrun_sound (a : Nat → Bool) (D : Nat) :
    ∀ (ps : List (List Nat × List Nat)) (t : Tr) (k : Nat),
      TrAll (fun c => cv a c = true) t → lrun D ps t k = true → False := by
  intro ps
  induction ps with
  | nil => intro t k _ h; rw [lrun_nil] at h; cases h
  | cons p ps ih =>
    intro t k ht h
    rw [lrun_cons, Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    have hc := rup_clause a t ht p.1 p.2 h1
    rcases h2 with h2 | h2
    · rw [List.isEmpty_iff] at h2
      rw [h2] at hc
      simp [cv] at hc
    · exact ih _ _ (tins_all (fun c => cv a c = true) p.1 hc D t k ht) h2

theorem lchk_sound (D B : Nat) (F : List (List Nat)) (cert : List Nat) (h : lchk D B F cert = true)
    (a : Nat → Bool) (hF : ∀ c ∈ F, cv a c = true) : False :=
  lrun_sound a D _ _ _ (tbuild_all (fun c => cv a c = true) D F Tr.lf 0 trivial hF) h

def wasg (sf tf : Nat → Bool) (k : Nat) : Bool := if k % 2 = 0 then sf (k / 2) else tf (k / 2)

def wcnf (N : List (List Nat)) (s t : Nat) : List (List Nat) :=
  [[2 * (2 * s)], [2 * (2 * t + 1)]] ++
  (List.range N.length).map (fun v => (2 * (2 * v) + 1) :: (N.getD v []).map (fun w => 2 * (2 * w))) ++
  (List.range N.length).map (fun v => (2 * (2 * v + 1) + 1) :: (N.getD v []).map (fun w => 2 * (2 * w + 1))) ++
  (List.range N.length).map (fun v => [2 * (2 * v) + 1, 2 * (2 * v + 1) + 1])

theorem wasg_s (sf tf : Nat → Bool) (v : Nat) : wasg sf tf (2 * v) = sf v := by
  unfold wasg
  have h1 : 2 * v % 2 = 0 := by omega
  have h2 : 2 * v / 2 = v := by omega
  rw [ite_eq_left h1, h2]

theorem wasg_t (sf tf : Nat → Bool) (v : Nat) : wasg sf tf (2 * v + 1) = tf v := by
  unfold wasg
  have h1 : ¬ (2 * v + 1) % 2 = 0 := by omega
  have h2 : (2 * v + 1) / 2 = v := by omega
  rw [ite_eq_right h1, h2]

theorem wcnf_sat (N : List (List Nat)) (s t : Nat) (sf tf : Nat → Bool)
    (hs : ∀ v, sf v = true → ∃ w ∈ N.getD v [], sf w = true)
    (ht : ∀ v, tf v = true → ∃ w ∈ N.getD v [], tf w = true)
    (hst : ∀ v, ¬ (sf v = true ∧ tf v = true)) (hs0 : sf s = true) (ht0 : tf t = true) :
    ∀ c ∈ wcnf N s t, cv (wasg sf tf) c = true := by
  intro c hc
  simp only [wcnf, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false] at hc
  rcases hc with (((rfl | rfl) | ⟨v, _, rfl⟩) | ⟨v, _, rfl⟩) | ⟨v, _, rfl⟩
  · simp only [cv, List.any_cons, List.any_nil, lv_pos, wasg_s, hs0, Bool.true_or]
  · simp only [cv, List.any_cons, List.any_nil, lv_pos, wasg_t, ht0, Bool.true_or]
  · simp only [cv, List.any_cons, lv_negv, wasg_s, List.any_map, Function.comp_def, lv_pos, Bool.or_eq_true,
      Bool.not_eq_true', List.any_eq_true]
    cases hv : sf v
    · exact Or.inl rfl
    · obtain ⟨w, hw, hw'⟩ := hs v hv
      exact Or.inr ⟨w, hw, hw'⟩
  · simp only [cv, List.any_cons, lv_negv, wasg_t, List.any_map, Function.comp_def, lv_pos, Bool.or_eq_true,
      Bool.not_eq_true', List.any_eq_true]
    cases hv : tf v
    · exact Or.inl rfl
    · obtain ⟨w, hw, hw'⟩ := ht v hv
      exact Or.inr ⟨w, hw, hw'⟩
  · simp only [cv, List.any_cons, List.any_nil, lv_negv, wasg_s, wasg_t, Bool.or_false, Bool.or_eq_true,
      Bool.not_eq_true']
    cases h1 : sf v
    · exact Or.inl rfl
    · cases h2 : tf v
      · exact Or.inr rfl
      · exact absurd ⟨h1, h2⟩ (hst v)

def nbrs : List (List Nat) := [[2, 9], [2, 3, 4, 6, 7], [3, 9], [4, 10, 11], [5, 11], [6, 12, 13], [7, 13], [8, 14, 15], [0, 15], [10, 16, 17], [11, 17], [12, 18, 19], [13, 19], [14, 20, 21], [15, 21], [0, 22], [1, 17], [1, 18], [1, 19], [1, 20], [1, 21], [1, 22], [0, 1]]

set_option maxRecDepth 100000 in
def cert : List Nat := [
0x30294483, 0x3608f9b263c586, 0x6204202, 0x6408302, 0xe24896e203b50cd1985903068e1e4ca159735a83, 0x6b24334661640c1a4ca15408514022fc83e9858bcb9555683,
0x92d19859078fbd1c5502145008bf20fa6162ef26cb9555283, 0x7249d7631d4e3c7de8e793502145008bf20fa6132854b17952ea82, 0x18973ec82, 0x8d3ec02, 0x8f42e02,
0x29954a002, 0x22954d202, 0x28a34de02, 0x10d5a751002, 0xe493b595af4e6c986, 0x3ef5f0e98565ae3662685, 0x131f4f16216b12e8d55c6cc04, 0x593d5de2b5c9cd85,
0xb4c8af93cbab45c02, 0x20ad6ce02, 0x672641d747ad597835dd6b915503, 0x1eb2f033592d19859032b5c8315484, 0x2f5d272e282, 0x14977e482, 0x857e402,
0x159782682, 0x8782602, 0x898a802, 0x26b791a02, 0xfdbb994c02, 0x12e4c795802, 0x1ecd9ca02, 0x24c39d602, 0xee7d3a0802, 0x15f4e7b9a1382,
0x12745cada8582, 0x75ad302, 0x67b0502, 0x91b7701]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk : lchk 7 128 (wcnf nbrs 0 1) cert = true := by decide +kernel

end PEqualNP.Outside.L_lib_28132

theorem PEqualNP.Outside.L_lib_28132 : (
  let N : List (List ℕ) := [[2, 9], [2, 3, 4, 6, 7], [3, 9], [4, 10, 11], [5, 11], [6, 12, 13], [7, 13], [8, 14, 15], [0, 15], [10, 16, 17], [11, 17], [12, 18, 19], [13, 19], [14, 20, 21], [15, 21], [0, 22], [1, 17], [1, 18], [1, 19], [1, 20], [1, 21], [1, 22], [0, 1]]
  ¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j))
  ) := by
  intro N
  rintro ⟨p, q, hp0, hq0, hstep, hdis⟩
  classical

  let sf : ℕ → Bool := fun v => decide (∃ i, p i = v)
  let tf : ℕ → Bool := fun v => decide (∃ j, q j = v)
  have hs : ∀ v, sf v = true → ∃ w ∈ N.getD v [], sf w = true := by
    intro v hv
    simp only [sf, decide_eq_true_eq] at hv ⊢
    obtain ⟨i, rfl⟩ := hv
    exact ⟨p (i + 1), (hstep i).1, i + 1, rfl⟩
  have ht : ∀ v, tf v = true → ∃ w ∈ N.getD v [], tf w = true := by
    intro v hv
    simp only [tf, decide_eq_true_eq] at hv ⊢
    obtain ⟨j, rfl⟩ := hv
    exact ⟨q (j + 1), (hstep j).2, j + 1, rfl⟩
  have hst : ∀ v, ¬ (sf v = true ∧ tf v = true) := by
    rintro v ⟨h1, h2⟩
    simp only [sf, tf, decide_eq_true_eq] at h1 h2
    obtain ⟨i, rfl⟩ := h1
    obtain ⟨j, hj⟩ := h2
    exact hdis i j hj.symm
  have hs0 : sf 0 = true := by simp only [sf, decide_eq_true_eq]; exact ⟨0, hp0⟩
  have ht0 : tf 1 = true := by simp only [tf, decide_eq_true_eq]; exact ⟨0, hq0⟩
  exact PEqualNP.Outside.L_lib_28132.lchk_sound _ _ _ _ PEqualNP.Outside.L_lib_28132.chk _ (PEqualNP.Outside.L_lib_28132.wcnf_sat N 0 1 sf tf hs ht hst hs0 ht0)
