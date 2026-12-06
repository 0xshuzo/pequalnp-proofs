import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27670.Chk

noncomputable section

def neg (l : Nat) : Nat :=
  match Nat.beq (Nat.mod l (nat_lit 2)) (nat_lit 0) with
  | true => Nat.add l (nat_lit 1)
  | false => Nat.sub l (nat_lit 1)

def bit (T l : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight T l) (nat_lit 1)) (nat_lit 1)

def setBit (T u : Nat) : Nat := Nat.lor T (Nat.shiftLeft (nat_lit 1) u)

theorem bit_eq_testBit (T l : Nat) : bit T l = T.testBit l := by
  have h : Nat.land (Nat.shiftRight T l) 1 = (T >>> l) % 2 := Nat.and_one_is_mod _
  unfold bit
  rw [h, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow, Bool.eq_iff_iff,
    decide_eq_true_eq]
  exact ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl _⟩

theorem bit_setBit (T u l : Nat) : bit (setBit T u) l = (bit T l || decide (u = l)) := by
  have h : setBit T u = T ||| (1 <<< u) := rfl
  rw [h, bit_eq_testBit, bit_eq_testBit, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]

def litVal (a : Nat → Bool) (l : Nat) : Bool := a (l / 2) == (l % 2 == 0)

def ClauseSat (a : Nat → Bool) (c : List Nat) : Prop := ∃ l ∈ c, litVal a l = true

def FormulaSat (F : List (List Nat)) : Prop := ∃ a : Nat → Bool, ∀ c ∈ F, ClauseSat a c

theorem litVal_neg (a : Nat → Bool) (l : Nat) : litVal a (neg l) = !litVal a l := by
  have hn : neg l = if l % 2 = 0 then l + 1 else l - 1 := by
    unfold neg
    cases hb : Nat.beq (Nat.mod l 2) 0 with
    | false =>
      have h1 : ¬ (l % 2 = 0) := Nat.ne_of_beq_eq_false hb
      rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]; rfl
    | true =>
      have h1 : l % 2 = 0 := Nat.eq_of_beq_eq_true hb
      rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
  rw [hn]
  unfold litVal
  by_cases h : l % 2 = 0
  · have h1 : (l + 1) / 2 = l / 2 := by omega
    have h2 : (l + 1) % 2 = 1 := by omega
    rw [ite_eq_left_of_eq_true _ _ (eq_true h), h1, h2, h]
    cases a (l / 2) <;> rfl
  · have h1 : (l - 1) / 2 = l / 2 := by omega
    have h2 : (l - 1) % 2 = 0 := by omega
    have h3 : l % 2 = 1 := by omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false h), h1, h2, h3]
    cases a (l / 2) <;> rfl

inductive Trie where
  | nil : Trie
  | node (v : Option Nat) (l r : Trie) : Trie

namespace Trie

def get (t : Trie) : Nat → Option Nat :=
  Trie.rec (motive := fun _ => Nat → Option Nat) (fun _ => none)
    (fun v _ _ ihl ihr k =>
      Bool.rec
        (Bool.rec (ihr (Nat.sub (Nat.div k (nat_lit 2)) (nat_lit 1))) (ihl (Nat.div k (nat_lit 2)))
          (Nat.beq (Nat.mod k (nat_lit 2)) (nat_lit 1)))
        v (Nat.beq k (nat_lit 0))) t

def root (t : Trie) : Option Nat := Trie.rec (motive := fun _ => Option Nat) none (fun v _ _ _ _ => v) t
def left (t : Trie) : Trie := Trie.rec (motive := fun _ => Trie) .nil (fun _ l _ _ _ => l) t
def right (t : Trie) : Trie := Trie.rec (motive := fun _ => Trie) .nil (fun _ _ r _ _ => r) t

def set (fuel : Nat) : Trie → Nat → Option Nat → Trie :=
  Nat.rec (motive := fun _ => Trie → Nat → Option Nat → Trie) (fun t _ _ => t)
    (fun _ ih t k o =>
      Bool.rec
        (Bool.rec (.node t.root t.left (ih t.right (Nat.sub (Nat.div k (nat_lit 2)) (nat_lit 1)) o))
          (.node t.root (ih t.left (Nat.div k (nat_lit 2)) o) t.right)
          (Nat.beq (Nat.mod k (nat_lit 2)) (nat_lit 1)))
        (.node o t.left t.right) (Nat.beq k (nat_lit 0))) fuel

def All (P : Nat → Prop) : Trie → Prop
  | .nil => True
  | .node v l r => (∀ c, v = some c → P c) ∧ All P l ∧ All P r

theorem All.get {P : Nat → Prop} :
    ∀ {t : Trie} {k : Nat} {c : Nat}, All P t → t.get k = some c → P c
  | .nil, _, _, _, h => by simp [Trie.get] at h
  | .node v l r, k, c, ⟨hv, hl, hr⟩, h => by
    change Bool.rec (Bool.rec (r.get _) (l.get _) _) v _ = some c at h
    cases h0 : Nat.beq k 0
    · rw [h0] at h
      cases h1 : Nat.beq (Nat.mod k 2) 1
      · rw [h1] at h; exact All.get hr h
      · rw [h1] at h; exact All.get hl h
    · rw [h0] at h; exact hv c h

theorem All.root {P : Nat → Prop} {t : Trie} (h : All P t) :
    ∀ c, t.root = some c → P c := by
  cases t with
  | nil => intro c hc; cases hc
  | node v l r => exact h.1

theorem All.left {P : Nat → Prop} {t : Trie} (h : All P t) : All P t.left := by
  cases t with
  | nil => trivial
  | node v l r => exact h.2.1

theorem All.right {P : Nat → Prop} {t : Trie} (h : All P t) : All P t.right := by
  cases t with
  | nil => trivial
  | node v l r => exact h.2.2

theorem All.set {P : Nat → Prop} :
    ∀ (fuel : Nat) {t : Trie} (k : Nat) {o : Option Nat},
      All P t → (∀ c, o = some c → P c) → All P (Trie.set fuel t k o)
  | 0, _, _, _, ht, _ => ht
  | fuel + 1, t, k, o, ht, ho => by
    change All P (Bool.rec (Bool.rec (.node t.root t.left (Trie.set fuel t.right _ o))
      (.node t.root (Trie.set fuel t.left _ o) t.right) _) (.node o t.left t.right) _)
    cases h0 : Nat.beq k 0
    · cases h1 : Nat.beq (Nat.mod k 2) 1
      · exact ⟨ht.root, ht.left, All.set fuel _ ht.right ho⟩
      · exact ⟨ht.root, All.set fuel _ ht.left ho, ht.right⟩
    · exact ⟨ho, ht.left, ht.right⟩

end Trie

theorem bit_land (x y l : Nat) : bit (Nat.land x y) l = (bit x l && bit y l) := by
  rw [bit_eq_testBit, bit_eq_testBit, bit_eq_testBit]
  exact Nat.testBit_and x y l

theorem bit_xor (x y l : Nat) : bit (Nat.xor x y) l = (bit x l ^^ bit y l) := by
  rw [bit_eq_testBit, bit_eq_testBit, bit_eq_testBit]
  exact Nat.testBit_xor x y l

theorem bit_zero (l : Nat) : bit 0 l = false := by
  rw [bit_eq_testBit]; exact Nat.zero_testBit l

theorem bit_pow (u l : Nat) : bit (Nat.shiftLeft 1 u) l = decide (u = l) := by
  have h : Nat.shiftLeft 1 u = 1 <<< u := rfl
  rw [bit_eq_testBit, h, Nat.one_shiftLeft, Nat.testBit_two_pow]

def mask : List Nat → Nat
  | [] => 0
  | l :: ls => setBit (mask ls) l

theorem bit_mask : ∀ (c : List Nat) (l : Nat), bit (mask c) l = true ↔ l ∈ c
  | [], l => by simp [mask, bit_zero]
  | x :: xs, l => by
    rw [mask, bit_setBit, Bool.or_eq_true, bit_mask xs l, decide_eq_true_eq, List.mem_cons]
    exact ⟨fun h => h.elim Or.inr (fun h => Or.inl h.symm),
      fun h => h.elim (fun h => Or.inr h.symm) Or.inl⟩

abbrev Cont := Trie → Nat → Bool → Nat → Nat → Nat → Bool

def stepRead (k : Cont) (db : Trie) (id C F P x : Nat) : Bool :=
  Bool.rec
    (Bool.rec (k db id false (setBit C x) F P) (k db id true C C 0) (Nat.beq x (nat_lit 0)))
    (k db (Nat.succ x) false C F P)
    (Nat.beq id (nat_lit 0))

def stepUnit (k : Cont) (db : Trie) (id C F P x : Nat) : Bool :=
  Bool.rec false (k db id true C (setBit F (neg x)) 0) (Nat.beq P (Nat.shiftLeft (nat_lit 1) x))

def stepClause (k : Cont) (db : Trie) (id C F D : Nat) : Bool :=
  Bool.rec (k db id true C F (Nat.xor D (Nat.land D F)))
    (Bool.rec (k (db.set 64 (Nat.sub id (nat_lit 1)) (some C)) 0 false 0 0 0) true
      (Nat.beq C (nat_lit 0)))
    (Nat.beq (Nat.xor D (Nat.land D F)) (nat_lit 0))

def stepHint (k : Cont) (db : Trie) (id C F x : Nat) : Bool :=
  Option.rec false (stepClause k db id C F) (db.get x)

def tokenStep (k : Cont) (x : Nat) : Cont := fun db id mode C F P =>
  Bool.rec (stepRead k db id C F P x)
    (Bool.rec (stepUnit k db id C F P x) (stepHint k db id C F x) (Nat.beq P (nat_lit 0)))
    mode

def stop : Cont := fun _ _ _ _ _ _ => false

def runS (e : Cont) (toks : List Nat) : Cont :=
  List.rec (motive := fun _ => Cont) e (fun x _ k => tokenStep k x) toks

def runWord (W M fuel w : Nat) (k : Cont) : Cont :=
  Nat.rec (motive := fun _ => Nat → Cont) (fun _ => k)
    (fun _ ih w =>
      Bool.rec (tokenStep (ih (Nat.shiftRight w W)) (Nat.land w M)) k (Nat.beq w (nat_lit 1)))
    fuel w

def fuelW : Nat := 1024

def runW (e : Cont) (W : Nat) (words : List Nat) : Cont :=
  List.rec (motive := fun _ => Cont) e
    (fun w _ k => runWord W (Nat.sub (Nat.shiftLeft (nat_lit 1) W) (nat_lit 1)) fuelW w k) words

def entryIn (db : Trie) (e : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun q lits _ =>
      Option.rec false (fun D => Nat.beq D (mask lits)) (db.get (Nat.sub q (nat_lit 1)))) e

def verify (B : List (List Nat)) : Cont := fun db _ _ _ _ _ =>
  List.rec (motive := fun _ => Bool) true (fun e _ ih => Bool.rec false ih (entryIn db e)) B

def loadF : List (List Nat) → List Nat → Trie → Trie
  | [], _, t => t
  | _ :: _, [], t => t
  | c :: cs, q :: qs, t =>
    loadF cs qs (Bool.rec (t.set 64 (Nat.sub q 1) (some (mask c))) t (Nat.beq q 0))

def loadB : List (List Nat) → Trie → Trie
  | [], t => t
  | [] :: es, t => loadB es t
  | (q :: lits) :: es, t => loadB es (t.set 64 (Nat.sub q 1) (some (mask lits)))

def check (F : List (List Nat)) (fk : List Nat) (toks : List Nat) : Bool :=
  runS stop toks (loadF F fk .nil) 0 false 0 0 0

def checkW (F : List (List Nat)) (fk : List Nat) (W : Nat) (words : List Nat) : Bool :=
  runW stop W words (loadF F fk .nil) 0 false 0 0 0

def checkFirst (F : List (List Nat)) (fk : List Nat) (W : Nat) (words : List Nat)
    (B : List (List Nat)) : Bool :=
  runW (verify B) W words (loadF F fk .nil) 0 false 0 0 0

def checkSeg (B : List (List Nat)) (W : Nat) (words : List Nat) (B' : List (List Nat)) : Bool :=
  runW (verify B') W words (loadB B .nil) 0 false 0 0 0

def checkLast (B : List (List Nat)) (W : Nat) (words : List Nat) : Bool :=
  runW stop W words (loadB B .nil) 0 false 0 0 0

section Soundness

variable (a : Nat → Bool)

def MaskSat (m : Nat) : Prop := ∃ l, bit m l = true ∧ litVal a l = true

def BitsFalse (F : Nat) : Prop := ∀ l, bit F l = true → litVal a l = false

def EntriesSat (B : List (List Nat)) : Prop := ∀ e ∈ B, ClauseSat a e.tail

def HintInv (C F P : Nat) : Prop :=
  (∀ x, bit C x = true → litVal a x = false) →
    BitsFalse a F ∧ (P = 0 ∨ ∃ w, bit P w = true ∧ litVal a w = true)

theorem witness_U {F D : Nat} (hF : BitsFalse a F) (hD : MaskSat a D) :
    ∃ w, bit (Nat.xor D (Nat.land D F)) w = true ∧ litVal a w = true := by
  obtain ⟨w, hwD, hwv⟩ := hD
  have hwF : bit F w = false := by
    cases hb : bit F w
    · rfl
    · rw [hF w hb] at hwv; exact absurd hwv (by simp)
  exact ⟨w, by rw [bit_xor, bit_land, hwD, hwF]; rfl, hwv⟩

def Good (Q : Prop) (k : Cont) : Prop :=
  ∀ db id mode C F P, db.All (MaskSat a) → (mode = true → HintInv a C F P) →
    k db id mode C F P = true → Q

theorem stop_good (Q : Prop) : Good a Q stop := by
  intro _ _ _ _ _ _ _ _ h
  exact absurd h (by simp [stop])

theorem tokenStep_good {Q : Prop} {k : Cont} (hk : Good a Q k) (x : Nat) :
    Good a Q (tokenStep k x) := by
  intro db id mode C F P hdb hinv h
  change Bool.rec (stepRead k db id C F P x)
    (Bool.rec (stepUnit k db id C F P x) (stepHint k db id C F x) (Nat.beq P 0)) mode = true at h
  cases mode with
  | false =>
    change Bool.rec
      (Bool.rec (k db id false (setBit C x) F P) (k db id true C C 0) (Nat.beq x 0))
      (k db (Nat.succ x) false C F P) (Nat.beq id 0) = true at h
    cases hi : Nat.beq id 0
    · rw [hi] at h
      cases hx : Nat.beq x 0
      · rw [hx] at h
        exact hk db id false _ F P hdb (by simp) h
      · rw [hx] at h
        exact hk db id true C C 0 hdb (fun _ hC => ⟨hC, Or.inl rfl⟩) h
    · rw [hi] at h
      exact hk db _ false C F P hdb (by simp) h
  | true =>
    have hinv := hinv rfl
    cases hP : Nat.beq P 0
    ·
      rw [hP] at h
      change Bool.rec false (k db id true C (setBit F (neg x)) 0)
        (Nat.beq P (Nat.shiftLeft 1 x)) = true at h
      cases hu : Nat.beq P (Nat.shiftLeft 1 x)
      · rw [hu] at h; exact absurd h (by simp)
      · rw [hu] at h
        refine hk db id true C _ 0 hdb (fun _ hC => ⟨?_, Or.inl rfl⟩) h
        obtain ⟨hF, hPw⟩ := hinv hC
        rcases hPw with hP0 | ⟨w, hw, hwv⟩
        · rw [hP0] at hP; exact absurd hP (by simp)
        · rw [Nat.eq_of_beq_eq_true hu, bit_pow, decide_eq_true_eq] at hw
          subst hw
          intro l hl
          rw [bit_setBit, Bool.or_eq_true, decide_eq_true_eq] at hl
          rcases hl with hl | rfl
          · exact hF l hl
          · rw [litVal_neg, hwv]; rfl
    ·
      rw [hP] at h
      change Option.rec false (stepClause k db id C F) (db.get x) = true at h
      cases hg : db.get x with
      | none => rw [hg] at h; exact absurd h (by simp)
      | some D =>
        rw [hg] at h
        have hD : MaskSat a D := Trie.All.get hdb hg
        change Bool.rec (k db id true C F (Nat.xor D (Nat.land D F)))
          (Bool.rec (k (db.set 64 (Nat.sub id 1) (some C)) 0 false 0 0 0) true
            (Nat.beq C 0))
          (Nat.beq (Nat.xor D (Nat.land D F)) 0) = true at h
        cases hU : Nat.beq (Nat.xor D (Nat.land D F)) 0
        · rw [hU] at h
          refine hk db id true C F _ hdb (fun _ hC => ⟨(hinv hC).1, Or.inr ?_⟩) h
          exact witness_U a (hinv hC).1 hD
        · rw [hU] at h

          have hCsat : MaskSat a C := by
            apply Classical.byContradiction
            intro hn
            have hC : ∀ y, bit C y = true → litVal a y = false := by
              intro y hy
              cases hv : litVal a y
              · rfl
              · exact absurd ⟨y, hy, hv⟩ hn
            obtain ⟨w, hw, _⟩ := witness_U a (hinv hC).1 hD
            rw [Nat.eq_of_beq_eq_true hU, bit_zero] at hw
            exact absurd hw (by simp)
          cases hC0 : Nat.beq C 0
          · rw [hC0] at h
            exact hk _ _ false 0 0 0
              (Trie.All.set 64 _ hdb (fun c hc => by cases hc; exact hCsat)) (by simp) h
          · obtain ⟨w, hw, _⟩ := hCsat
            rw [Nat.eq_of_beq_eq_true hC0, bit_zero] at hw
            exact absurd hw (by simp)

theorem runS_good {Q : Prop} {e : Cont} (he : Good a Q e) :
    ∀ toks : List Nat, Good a Q (runS e toks)
  | [] => he
  | x :: xs => tokenStep_good a (runS_good he xs) x

theorem runWord_good {Q : Prop} (W M : Nat) {k : Cont} (hk : Good a Q k) :
    ∀ fuel w, Good a Q (runWord W M fuel w k)
  | 0, _ => hk
  | fuel + 1, w => by
    change Good a Q (Bool.rec (tokenStep (runWord W M fuel (Nat.shiftRight w W) k)
      (Nat.land w M)) k (Nat.beq w 1))
    cases Nat.beq w 1
    · exact tokenStep_good a (runWord_good W M hk fuel _) _
    · exact hk

theorem runW_good {Q : Prop} {e : Cont} (he : Good a Q e) (W : Nat) :
    ∀ words : List Nat, Good a Q (runW e W words)
  | [] => he
  | w :: ws => by
    have h := runWord_good a W (Nat.sub (Nat.shiftLeft 1 W) 1) (runW_good he W ws) fuelW w
    exact h

theorem clauseSat_of_maskSat {c : List Nat} (h : MaskSat a (mask c)) : ClauseSat a c := by
  obtain ⟨l, hl, hv⟩ := h
  exact ⟨l, (bit_mask c l).mp hl, hv⟩

theorem maskSat_of_clauseSat {c : List Nat} (h : ClauseSat a c) : MaskSat a (mask c) := by
  obtain ⟨l, hl, hv⟩ := h
  exact ⟨l, (bit_mask c l).mpr hl, hv⟩

theorem verify_good (B : List (List Nat)) : Good a (EntriesSat a B) (verify B) := by
  intro db _ _ _ _ _ hdb _ h
  induction B with
  | nil => intro e he; simp at he
  | cons e es ih =>
    change Bool.rec false (List.rec (motive := fun _ => Bool) true
      (fun e _ ih => Bool.rec false ih (entryIn db e)) es) (entryIn db e) = true at h
    cases he : entryIn db e
    · rw [he] at h; exact absurd h (by simp)
    · rw [he] at h
      intro e' he'
      rcases List.mem_cons.mp he' with rfl | he'
      · cases e' with
        | nil => simp [entryIn] at he
        | cons q lits =>
          change Option.rec false (fun D => Nat.beq D (mask lits)) (db.get (Nat.sub q 1)) = true
            at he
          cases hg : db.get (Nat.sub q 1) with
          | none => rw [hg] at he; exact absurd he (by simp)
          | some D =>
            rw [hg] at he
            have hD := Trie.All.get hdb hg
            rw [Nat.eq_of_beq_eq_true he] at hD
            exact clauseSat_of_maskSat a hD
      · exact ih h e' he'

theorem loadF_all : ∀ (F : List (List Nat)) (fk : List Nat) {t : Trie}, t.All (MaskSat a) →
    (∀ c ∈ F, ClauseSat a c) → (loadF F fk t).All (MaskSat a)
  | [], _, _, ht, _ => ht
  | _ :: _, [], _, ht, _ => ht
  | c :: cs, q :: qs, t, ht, hF => by
    unfold loadF
    apply loadF_all cs qs _ (fun c' hc' => hF c' (List.mem_cons_of_mem _ hc'))
    cases Nat.beq q 0
    · exact Trie.All.set 64 _ ht (fun c' hc' => by
        cases hc'; exact maskSat_of_clauseSat a (hF c List.mem_cons_self))
    · exact ht

theorem loadB_all : ∀ (B : List (List Nat)) {t : Trie}, t.All (MaskSat a) →
    EntriesSat a B → (loadB B t).All (MaskSat a)
  | [], _, ht, _ => ht
  | [] :: es, _, ht, hB => loadB_all es ht (fun e he => hB e (List.mem_cons_of_mem _ he))
  | (q :: lits) :: es, t, ht, hB => by
    unfold loadB
    apply loadB_all es _ (fun e he => hB e (List.mem_cons_of_mem _ he))
    exact Trie.All.set 64 _ ht (fun c' hc' => by
      cases hc'; exact maskSat_of_clauseSat a (hB _ List.mem_cons_self))

end Soundness

theorem check_sound (F : List (List Nat)) (fk toks : List Nat) (h : check F fk toks = true) :
    ¬ FormulaSat F := by
  rintro ⟨a, ha⟩
  exact runS_good a (stop_good a False) toks _ _ false 0 0 0
    (loadF_all a F fk (t := .nil) trivial ha) (by simp) h

theorem checkW_sound (F : List (List Nat)) (fk : List Nat) (W : Nat) (words : List Nat)
    (h : checkW F fk W words = true) : ¬ FormulaSat F := by
  rintro ⟨a, ha⟩
  exact runW_good a (stop_good a False) W words _ _ false 0 0 0
    (loadF_all a F fk (t := .nil) trivial ha) (by simp) h

theorem checkFirst_sound (F : List (List Nat)) (fk : List Nat) (W : Nat) (words : List Nat)
    (B : List (List Nat)) (h : checkFirst F fk W words B = true) :
    ∀ a, (∀ c ∈ F, ClauseSat a c) → EntriesSat a B := fun a ha =>
  runW_good a (verify_good a B) W words _ _ false 0 0 0
    (loadF_all a F fk (t := .nil) trivial ha) (by simp) h

theorem checkSeg_sound (B : List (List Nat)) (W : Nat) (words : List Nat) (B' : List (List Nat))
    (h : checkSeg B W words B' = true) : ∀ a, EntriesSat a B → EntriesSat a B' := fun a hB =>
  runW_good a (verify_good a B') W words _ _ false 0 0 0
    (loadB_all a B (t := .nil) trivial hB) (by simp) h

theorem checkLast_sound (B : List (List Nat)) (W : Nat) (words : List Nat)
    (h : checkLast B W words = true) : ∀ a, EntriesSat a B → False := fun a hB =>
  runW_good a (stop_good a False) W words _ _ false 0 0 0
    (loadB_all a B (t := .nil) trivial hB) (by simp) h

def unpackWord (W M fuel w : Nat) (rest : List Nat) : List Nat :=
  Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => rest)
    (fun _ ih w => Bool.rec (Nat.land w M :: ih (Nat.shiftRight w W)) rest (Nat.beq w (nat_lit 1)))
    fuel w

def unpack (W : Nat) (words : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) []
    (fun w _ ih => unpackWord W (Nat.sub (Nat.shiftLeft (nat_lit 1) W) (nat_lit 1)) 1024 w ih)
    words

def decodeF (toks : List Nat) : List (List Nat) :=
  List.rec (motive := fun _ => List (List Nat)) []
    (fun x _ acc =>
      Bool.rec (List.rec (motive := fun _ => List (List Nat)) [[x]] (fun c cs _ => (x :: c) :: cs) acc)
        ([] :: acc) (Nat.beq x (nat_lit 0)))
    toks

end

end PEqualNP.Outside.L_lib_27670.Chk

namespace PEqualNP.Outside.L_lib_27670
open PEqualNP.Outside.L_lib_27670.Chk

def cnfC (k n : ℕ) (E : List (ℕ × ℕ)) : List (List ℕ) :=
  (List.range n).map (fun v => (List.range k).map (fun c => 2 * (k * v + c + 1))) ++
  E.flatMap (fun e => (List.range k).map (fun c => [2 * (k * e.1 + c + 1) + 1, 2 * (k * e.2 + c + 1) + 1]))

open Classical in
theorem col_sat (k n : ℕ) (hk : 0 < k) (E : List (ℕ × ℕ)) (col : ℕ → Fin k)
    (h : ∀ e ∈ E, col e.1 ≠ col e.2) : FormulaSat (cnfC k n E) := by
  let a : ℕ → Bool := fun x => decide (1 ≤ x ∧ ((col ((x - 1) / k)) : ℕ) = (x - 1) % k)
  have av : ∀ v c, c < k → (a (k * v + c + 1) = true ↔ ((col v) : ℕ) = c) := by
    intro v c hc
    have h1 : (k * v + c + 1 - 1) / k = v := by
      rw [show k * v + c + 1 - 1 = c + k * v by omega, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt hc]; simp
    have h2 : (k * v + c + 1 - 1) % k = c := by
      rw [show k * v + c + 1 - 1 = c + k * v by omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
    simp only [a, h1, h2, decide_eq_true_eq]; omega
  have lp : ∀ x, litVal a (2 * x) = a x := by
    intro x; unfold litVal; rw [show 2 * x / 2 = x by omega, show 2 * x % 2 = 0 by omega]; simp
  have ln : ∀ x, litVal a (2 * x + 1) = !a x := by
    intro x; unfold litVal; rw [show (2 * x + 1) / 2 = x by omega, show (2 * x + 1) % 2 = 1 by omega]
    cases a x <;> rfl
  refine ⟨a, ?_⟩
  intro cl hcl
  simp only [cnfC, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap] at hcl
  rcases hcl with ⟨v, _, rfl⟩ | ⟨e, he, c, hc, rfl⟩
  · refine ⟨2 * (k * v + (col v : ℕ) + 1), List.mem_map.2 ⟨_, List.mem_range.2 (col v).isLt, rfl⟩, ?_⟩
    rw [lp, av _ _ (col v).isLt]
  · by_cases h1 : ((col e.1) : ℕ) = c
    · have h2 : ((col e.2) : ℕ) ≠ c := fun h2 => h e he (Fin.ext (h1.trans h2.symm))
      have hf : a (k * e.2 + c + 1) = false := by
        cases hh : a (k * e.2 + c + 1)
        · rfl
        · exact absurd ((av _ _ hc).1 hh) h2
      refine ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), ?_⟩
      rw [ln, hf]; rfl
    · have hf : a (k * e.1 + c + 1) = false := by
        cases hh : a (k * e.1 + c + 1)
        · rfl
        · exact absurd ((av _ _ hc).1 hh) h1
      refine ⟨_, List.mem_cons_self .., ?_⟩
      rw [ln, hf]; rfl

def E0 : List (ℕ × ℕ) := [(0, 16), (0, 30), (0, 34), (0, 47), (1, 6), (1, 34), (1, 43), (1, 45), (2, 6), (2, 33), (2, 41), (3, 25), (3, 37), (3, 42), (3, 47), (4, 17), (4, 33), (4, 49), (5, 6), (5, 9), (5, 16), (5, 34), (6, 25), (7, 22), (7, 23), (7, 31), (7, 35), (8, 21), (8, 40), (8, 48), (9, 25), (9, 26), (9, 27), (10, 20), (10, 24), (10, 37), (10, 52), (11, 15), (11, 30), (11, 50), (12, 30), (12, 37), (12, 47), (12, 50), (13, 25), (13, 26), (13, 39), (13, 42), (14, 18), (14, 49), (14, 53), (15, 19), (15, 26), (15, 27), (15, 38), (15, 39), (15, 46), (16, 27), (16, 46), (17, 20), (17, 28), (17, 29), (17, 33), (17, 41), (17, 49), (18, 41), (18, 53), (19, 36), (19, 56), (20, 44), (20, 55), (21, 28), (21, 32), (21, 37), (22, 40), (22, 48), (23, 24), (23, 40), (23, 52), (24, 35), (24, 54), (28, 48), (29, 48), (29, 55), (30, 46), (31, 48), (31, 55), (32, 40), (32, 52), (32, 54), (34, 51), (35, 44), (35, 55), (36, 38), (36, 43), (36, 45), (37, 43), (37, 54), (38, 50), (39, 56), (41, 53), (42, 51), (42, 56), (43, 50), (44, 52), (44, 54), (45, 51), (45, 56), (47, 51)]

def fk : List ℕ := [1,  2,  3,  4,  5,  6,  7,  8,  9,  10,  11,  12,  13,  14,  15,  16,  17,  18,  19,  20,  21,  22,  23,  24,  25,  26,  27,  28,  29,  30,  31,  32,  33,  34,  35,  36,  37,  38,  39,  40,  41,  42,  43,  44,  45,  46,  47,  48,  49,  50,  51,  52,  53,  54,  55,  56,  57,  58,  59,  60,  61,  62,  63,  64,  65,  66,  67,  68,  69,  70,  71,  72,  73,  74,  75,  76,  77,  78,  79,  80,  81,  82,  83,  84,  85,  86,  87,  88,  89,  90,  91,  92,  93,  94,  95,  96,  97,  98,  99,  100,  101,  102,  103,  104,  105,  106,  107,  108,  109,  110,  111,  112,  113,  114,  115,  116,  117,  118,  119,  120,  121,  122,  123,  124,  125,  126,  127,  128,  129,  130,  131,  132,  133,  134,  135,  136,  137,  138,  139,  140,  141,  142,  143,  144,  145,  146,  147,  148,  149,  150,  151,  152,  153,  154,  155,  156,  157,  158,  159,  160,  161,  162,  163,  164,  165,  166,  167,  168,  169,  170,  171,  172,  173,  174,  175,  176,  177,  178,  179,  180,  181,  182,  183,  184,  185,  186,  187,  188,  189,  190,  191,  192,  193,  194,  195,  196,  197,  198,  199,  200,  201,  202,  203,  204,  205,  206,  207,  208,  209,  210,  211,  212,  213,  214,  215,  216,  217,  218,  219,  220,  221,  222,  223,  224,  225,  226,  227,  228,  229,  230,  231,  232,  233,  234,  235,  236,  237,  238,  239,  240,  241,  242,  243,  244,  245,  246,  247,  248,  249,  250,  251,  252,  253,  254,  255,  256,  257,  258,  259,  260,  261,  262,  263,  264,  265,  266,  267,  268,  269,  270,  271,  272,  273,  274,  275,  276,  277,  278,  279,  280,  281,  282,  283,  284,  285,  286,  287,  288,  289,  290,  291,  292,  293,  294,  295,  296,  297,  298,  299,  300,  301,  302,  303,  304,  305,  306,  307,  308,  309,  310,  311,  312,  313,  314,  315,  316,  317,  318,  319,  320,  321,  322,  323,  324,  325,  326,  327,  328,  329,  330,  331,  332,  333,  334,  335,  336,  337,  338,  339,  340,  341,  342,  343,  344,  345,  346,  347,  348,  349,  350,  351,  352,  353,  354,  355,  356,  357,  358,  359,  360,  361,  362,  363,  364,  365,  366,  367,  368,  369,  370,  371,  372,  373,  374,  375,  376,  377,  378,  379,  380,  381,  382,  383,  384]

def words : List ℕ := [
  0x1140c00ef7a021626f5908bd04c6102382ec3a0a36473a1a4fee70e16436eac5a2d206d47ae2062800a54f2450a70a4059960694d82555fa80349c0ca7d2c99498e0123b4d29836a96d28dae600797dc5181745dcea57246e6e62082e83c673b8f4e8b91e99474240281000213c00c7ece11346913619ce6fe07224805f1d5badd631f3212818160193d6c192f80268e569268b8502608829951b51eb949953804a940c39548975080294e24910f28081ba486a8e930c0668a7a0a24b9140055ef4042c4d8c2062d0a78349dc8de7204605d239247c79281861d127ea74ba868c362102a935d41c5482a30052a44e3572487c2cc98550b1340a298c20190218b3f1aa39e82879c5d0c1645c706e92930c24b91449fc5c077bc8862830048984ae48a085992143d67ef346b1040320431e2637462102a81872a838ad968d5220092bd984ae416471c11290a3192132a74b92b7d3edeecb7a074ce18019a82307ad1356a172f1b5dee212ab838e18a2ae1c800aa151836042b65a3548c9061278e2282c878b8cd1a893fbc8502e03bd67e83893de443141b1040900bb0e828d91ce8693f53908153db923e3c415043058940c43eece5af31e8c9795802973491429b49234170a03e160501190659c8245a071c60059685086b41b29bdf8f814bf4b2120103ca8c810b34d61e0215d981b364a0632dc85171c00953e9941c08639a1421a9601d417f95d926e091c71e737f3f052f92b83804132b33042c934868085b6707cdc00a24b5f4ca0e04320cfa00d4ac0ea1c00b2ca00510e25ac79ba58310f01252cc0d9a4ac0e64084b2ca66958e01209008defc0795df0297ed9ce7012db440145953e9941c0863865335e4c55e4e06118164b589155600972dc9848c68ca62af97e108c0b75b7492aa3003cbf8b8bcd48aab5b07a66bc5c8f4ca3a2703008005de1896b70190a382f8fdfa6c339cd240e4169628013490419b49c2e14098280463020677498ceb1a170830519710022cba4e190be501400b17825de18063f67089a279110144b8050b58bc0f30e284389004820cda69270b850260a0118a194cd79315793818460592d624555adb112fc23adba495500241066d3493861281305020c500416490691da022150199e78139bc00d21408411890288cf2253bb4044660833c7e631c80b0e65c1aa5b51b7180240d25b270c250260a041880818dce671dc585c06004666c051eae03cbbc3002411a5b1909802c38be3ab78f90c940c020009eb3038f801205d93005860818dce671dc585c06004666c051eae03cb755910164757cc0652fc2197071b71badbaa96d12554600797f05335e2ed664e0612d6e213c00c7f1c17b38451fbf34690009bc820cda69270b850260a30a246fd55bb51840add02682db9cf5f004be0cea6d610123b4b8e532a0c00f4e8a40d8900aa77288cec0054270ca5014083061e5bcd5723d8b0b808008dba40e3b33040c6e45206d529b1e0247381329d87673110144b808cb894ed950b5800ba4e17ca0281000b040d2ab08a6be5106934194fa5932930028138501ce0434a36127d2c54068e012535f0ed289a0ca64f626030f4e82b38801409c280a04b80,
  0x1562487c2c7d81c5e8218a011c17450591b2043c5c00f34822058d11b526eb47a243058c21043ee6c7a1cf8693b65b162400a54f2450a4820c58cc184963727492202c360421e2e3346a2d00f2140c00ef7a03d6422f41318408e0bb0e828d918d516c58900277224820c58cb7fd006a6e09516ce737f3f052f965d0da07165001f4596540688353904a836537bf0e2caa1b4000f92cb2e03441a9c82543681c594580716cd25766506ca6f7e4a062f814cb5f6fd7c00254fa369a601421a9c02545689cd966f7e506ca007c96cd26964084340466bd43e6836044d6fa0e9b4012b651a0d00002e540fa201e7942c129034aabf1ea5538194c9ec426f130185653090081e577c0a5f6cf8f991365b0b00c539d84d6c9eb60c97dc82570e59231f4b0627aa64aa80800a21e51c7937ebe15eef36044d6fa2cb3655a0a5e41b7022eb480134914292475341407c2c0a04010fd649b82456071ce025b68d106b4167d0ecc717e801f65867b2ce4122d038deff2bb3c0141381619e0f2fe68c39898aed72b22603096b78e0be4244338ecbad26dc08011e84280ea4e1e01c05a20797f3461cc4c576b959130184b5bc705f212219c7606000172a03cf2858252069557e3d4aa7032993d884df1f3226cb626030580629cec26b64f5b064bee412b872c918fa58302b29cf54c955004804400503ca843ca32042e3c9b35eaaf779b0226b7bbeb40cbd0d2f20db81175a4009a4aa450a491d4d0501f0b0281004680d92818868092d7d87cd06c089ade81d3500254cb346841e5fcd18731315dae5644c0612d6f1c17c8488671d8180005ca80f3ca1609481a555f8f52a9c0ca64f621378980d1f3226cb709ad8a73a160193d6c192fb904ae1cb2463e960c4f54c95501001443ca38f262b29848040f2a32042cd7aabdde6c089acce1cc752f20db81175a4009a4aa450a7d3292475341407c2c0a04011a05dcc3384ccab4cf4240288ce63a048e73eb91eb6e044f5b426b69b2d80f3d1f3205806192f975a4009a3954075280f0401402e543cbb9badd631a171281917739357662084c33467732a037197129db25e07985aea20d295329f4b175a4db8119474b91e80210a03a93872050167c1e5f6c985aea60da8834a973295329f4b198203804994ec3b398880a253d34844d1a44d86739bfc805f1d2133c7e631c802691e50170782001e786739bfcde912017b40451d2133c7e02ce4c5771f5c2e5644ccac249ad325030029b3e08ce00b2300268e56d170a0290a0233a1e5bcd5763e8b0b80c008cba00a3a32040c79b8db8cc00f2fe68cf97004c210da692e1345c28088059c5fa70325406a652653608e012a0cc0ed343d3a298362402a95c8213aaa5b4005c268cc63309404402cd840c6e7328ea2c2e020023737038f9741e5baac880b24ac2643297e6632e274b708ea9004c210da5c198be02cd091bb546fd4a0c2b7509a0b6e73d7c012f843a1b5990f2de6abb1f4585c0600465d0051d19020637229036a74d0e812394b278351b71aa5b4a36b80170a0331847802cc0899e78689004005020004a77038ec00d23388805971849d25258d8d810880b0d516878b8cd1a8b402082af2,
  0x15b078059c5cab08c0b24aa8c00f2fb71d19922aba5c3299af176b3270309a1298dbe0c2b84935a64a06005367c119c0164625ad20b59004d1c2da2e14052081a8ce737f9bd22402f6808a3a42678fc059c8fae172b2004d261086d349345c281344412685086a5807505fe57649b82471c79cdfd45b3801fa5a07048dec938e3cac0e2db3a5831959b43804a2d9ce6fe0f9adf8292cb2998217d96196550d99992f37cbda52f9001a422551e00b41179aad83c5e07aee6e616ec6acaeac24b865315dae5644ccaccee10815c1c982923028029d3e8348e5d6936e044b5a416b2009a384ea50158234000028e80e413262da5891060801165d270be501402005a05cc83184e06274fa292341c980a008348e009a368b850261285608ca8796f355dab62c2e2402e32e223aa4bc0f30b75d58422ab8bad26dc08012f8d4197075b28081f01089a1faf866bd4d81134ba8f4143ea74265320028556621a900134729f8ea6a280f82808804911c179e659228370094600771d745e8872a9290366b08c840aa3ca5ab2646c747e9f490612b0041c3d581ca5dda7f7357cb86e92870b24c3085e424b3086c24829d59074f81458bc156ed3dba8d0fd3fc356b346cd3c01519a4892c75280b028087e8206a8e19a29e82840055ef4042c4d8c2062d0a78349dc8de7204605d239261d128c36a4ca91f1e0052a7d22572550436164012436044986035470cd1525c8bd050800abde808589b1840f390316848c0bcf0688f8f4ed4a91c9250303e7eb0e889394d186d4bbb4fee70e1642f2149aea0e2ae212b96cce1b28aca6120103e0211343f5f0cd7aabdde6c08c36126b759053a7c0a1ee007f86b669e00a8cd244963a9a0a02c0a021fa349ec927ea74705c840a46c747e9f48a0d24181801d2b2717a21ac239ddc5ab4a0042db096200b32006139a4539d2eb49b702004d1ca75280a82808b305d1b1d48a0d24181801d1f244ac9c5e889e0d1ac239ddc5ab4a855967ea7210287ea2004d2450c70b612c7534140802c0a0401165924f32c8e0ba450630038bd10d611b564c8d8ed2eec927ec38583f51002692286429c2d83a9a0a02c0a0401165669619f2ad0be852ca10be4aec92a001f8cc3403e02cd2c33e55a17d0a594217c95d9254070082653150184e69089a1faf866bd4d81135bb9581c57cba4c3092c6d10d1790a1570e7bd01001563080539d42c59874172096743441b31c39671d758b459ec91eb21a40d91c17a5dda7f7348a0e1c2c1801e1b4b17a21ac23a3ca5ab2646c75250085c20bad26dc080134913612c7b3a9a0a02c0a022000002e540fa201e7942c129034aabf1ea5538194c9ec426f2eb489eb684d6d365b8f9902c030c97c0134729d4a0270a1a4d32b343ecb0cb2a800da68089a3192132a74b81801c1eb44d5a85cbce2ca1081441500a4a4940c041fb4bc8175a4db810fd390b8400269224b248f675341405814044032ce012cf54ce35190014918f90d4200a548a14e44b8f858fc1a4fe873b91b18408c0bb167e8f90bd050f368bdd1e3604226363548c906127972b838c388aae1c33452002a83662463e960c4f54c955010014858b10d4800a548a14e5,
  0x11a4f6488e0ba4644f6143d630880b22e39261848e58aa0e2bdde6c089a4040f288980c291a8af403f51175a4db81002753492431e4e1562310c7e3a9a8a0082b0c65a6e95b343c042c33c3a6a7d0a594217e9659a5609008225594be5f2f664bcc3666001a41c0218cb4dd2b66878085867874d4fa14b2842fd2cb34ac1201044ab297cbe5ecc97986ccc68089b5deae0e03ca2ad878980c820a8a46a2bd020628e012b9600e3ae9ade3481b2c83b47948fd3eb197aae58920c48860978fc9e38900ba282c8f90a2630f41452e8cf7a0216265d6936e047f86ad668873f23503259caf83ebd423067a9593b5846d5438b0dad9a7802a3347931cea500a02194fe61d128c36a4d75071571095caf835bacf81479c81c2a23da7118171f0298b4247c9082a69e32a972b48c7c86a14b1b4ff0d005466875280b02808368818efe00545e4c461208d42c7f044d2f036bbd601d576456730920c246fd93bd5131855c39e82840055ef4042c4d6b3460cf401517931d88c2411a858fe038bd0a31402f83e8a0b2f670878d00246c0440b1fa1540c45068b61080680863d006e8f7b0a1eb184405916801801c5e855f07d7b3843c686690910c24ef592cc1641d58bc156ed343402653155990b165acd1833d62d09e7204605d1f2448c7cd6eb3e050f69c1f02882a69e32886a14b1b4ff0d0054668e53a9405814043e050f7a03d51cc6100d010c3888cd14800aa0e1eac0e2be5c37490024ef2622a908f568bc850898dbde8124183184127973168aae0e5206cab8751e52800aa49f6858b20d98e47e48e5eb00eacde2ad771a9eaf590a382f0bb8b0e828d918fd4b3a1a1fe1ab59a2463f4b95a58db3f65002a33c9a1d4a02c0a0219575861629036a3d71572c7009644fc72c02972b85dc5c6a3200287ea521a84013b9a25cfc75351405814043d450f58c3dd1e880b0d810878d0cd2122184966127972c83aae0e2c5e0ab769a1a0ad878d5161329a082a2ab32162ce412bce7c8188a2d00e1513084030038f814e3aeb168a2f441add6414ed206cd6119f02947ba356947b84429950fb9b1e867f86ad668d9a790d434b95a58da00a8cfe6875280b02808650081f01089a1faf866bd4d811001a8d012684bd601d913ed66f156bb8d50072095c6a320029c35c49c987e9ca30d9a8233d05293756bd2cfb09860b0ff0d5acd1b34f21a86972b4b1b401519a43a1475280b0280865050fb093da72182c1f02a1f7321a9e7c349eb258f407b0a2772379c81181785e42932a47c7882a04a061266d7ac61101648a0d16801801c5e8535bc57c1f590757b3858cbd572c43c6a44fd3fc356b3460cf5b34f0054668963a9405814041b46d4bbb51e890e16308410db93168400a44f614c664850f7083ea76142c2002a1f7321a9e7c349d961cb0086d2e7b246b08d1c17a3ca5ab2646c747e9f3fc35b34f0054668aa49a40ea6a28050106d18cb4dd2b66878085867874d4fa14b2842fd2cb34ac120103ca226030a46a112a8af41297cbe5ecc97986ccc68089b5deae0e2b61e820aa0628e012a1626c61038ebac5a2d206d4bbb438590bb8b0e825d6936e0400a34ee690c722a8ea6a28020b03c,
  0x15c2e5644f5b426b65d6936e04992d3fcc11d3180268e53a9409a200abfc5503b54058f38199481b37bf1557f1e17a73185d6936e04009a48239067f1d4a04c14021f320793f9181762d091f249e0d27f739da96a037870b07cf3a7c321b0920a76174aa6d3523920052a44d5612b9047d350b1f01746c812392793f98744a30da935d41c540151a5489c6c457238d42c7b651c793210285a8749c98014a913555c401f3cd46e21290014e1ae10d4f461b4f86949bacf6e400a54ea1ae41f33e2482c8b1040c39f3c850f78ca282c898dc9061279d3003ebd4221cfc2c038c512f5908bd04d811a382ed5932363a920c2554040052464a4353cf8693db9430590fbb31e8c9795802973a91429acbe570f99b8e95be9f6f765bd03a67001ac20ca038bd0431432382ec00fa463ebd9c25831227da4e4c2d43b5046d7a72fe794e1bd36167a0a2b5dc7d4e9aa004005366987f8510d494ba343858e412b18410dbab8ebac5a2a5655512b0fd4a8d91b0e830bb8802933b9a380ea500a020da2c87dce17089f0d0f41486dd67aa63ea7690362002a972b21a8401469d25cfc3e35420f414850b0fb0c86dca9c379e0d29b3b9fc95781f4805d7e8547a0801509d439808c3f0bcb01c55cb15eef910c0d81193a48d2021b0201e5156c3c6a8b130190415148d457a040c51c02571d76903672c028f291fa7d24184bc7d201747c9278349d960d66ea5d1a7f4342c4d8c2061cf8668d791598a6a4ac9e4b396b08d7c1f6aa1d7a8446a04586d6cd3d833d5acd0ff0d2eb49b702005466875280501056962a8b1221851eb927493804a360438e2a3545a082a8165396003f529fe1a9593c3696d611b550ed9a79acdc8589b1840c39f0cd1af22b314d5259caf83ebd420b0dac19ead66800a8cee68752805010585090814960c105469394b884b462c38628ab870fd4a009dcd218e44a204ea6a28021941540c39068b55070680857cb86e92930c2472f5807566f156bb801245a210d632370c24f2e91cbd5c1c58075570e59bc55aee40054d50042c59c82571a8c800a21a852c1870d712729a30da9776870b217711fa9674349f96693459ed0907123fc356b3492ce57c1f5ea11833d4ac9e1b4b6b08daa87161b5b34f0054668c53a94028083527d24181f0292f2b20a7694363e0528f743dc22142c87dcc86a7005227f0c4a1f8b236a4d76972b710952c1870a89269f1f028829d3e050f708850b21f7321a9e7c349ec911c1748c89ec287a999cb161ba31081541958d659a3d12774140c4584203fc356b34439f91a8192ce57c1f5ea11833d4ac9e1b4b6b08daa87161b5b34f63b2801519a3c988752805010561849e3923482282c320422630354700248f5430d8cd227b0a120177ac611f244405a783445c727f73930c21c2c91cbe170858074f41459bc4faeb004ea490c792d118863f1acb28f1b021ec2819a41eb21910c11c1793bd5231f55bb52c1834341269f0994c7d00155990b1672095c2563fc350e7e46a064b395f07d7a8460cf52b2786d2dac236aa1c586d6cd3e7741610818eca1aa2d5b0f71c5401519a3c988833a9a8a01404158287b841f53b0a16100150fb990d4f3e,
  0x131864bf315d930184b5b93d6c008eb94ea50151a430979424e3ad811a302ed74423d04006a251202fd5055071242a3188201b021873e19a3400f36320069a907985545f6e12016e8cc9155d2e194cd784e06135644756175a4db8112d6931b7c185705ac80210e15c9d750e38d0b8c00f8bcd4beff5b078bad26dc0801188441174b83a99805a7153fed10130cd0661601ce6fe19328026d21810534c0f30aa8bedc2402dd19922aba5c3298dbe0c2b84d55bc246ed5e25a48f0be66bc90ae49c0c26ac88eac2eb49b70225ad20b5900471c2b93a9404da516c56f311274e06608c7cd7475382cdefd0331060061732054ba008fc49c2752809b4838abdf2ab6c8a0b6002a88dddff680054a6b128168c5f215cc74844e06008004d590147ab8d0ccee10815c1ea8dc1237eb11416c7efd13bc4d86739a481c82d211344f2653b0880a4b5a416b2db81002691070b393875280a04820d0aee6032260325f6527ace36e95d078cc105b8f0c639016840132832e13875321409428106855448c69801eb60f17f04bb59938184d5dcc0652fb2c6f285d6900265065c270ea50250a04002d0e08bc0f5dcdcc2e30046d385c280a04002ca01857a0148d4bad26dc080134709d4a0260463c1035458dd1e820abd85085883d630ae0e221faab960cd21221849e62b40eacde2ad7700248f2602c1006b1663a6326182d03b259cacde2be0f9a822bd9dac6646d765306e7e0a53e9c7d4eb584640c836512c1430c00e2fb3a5e567b843569400a852e450b340f859671849e7525983003eb20eaf676b1992d5e54c1b9b0234f861add67c0a1fd3c420510540940c24e3a8c2c2fd0a7b8425e570fbb002a14b9142cd03e17d9c3ab3982c664b579490614c1b9b023279d53e186b75b00b07c0a1fd3c42051054d3c1a4fe4a900b9ee113bb8a3d0400a848a1d0b461a07c2f2c5be0c2b9866801088236970662f809fe1e5bac577372503235015c8f4ca3a26bfccf97020009eb9039104278018fe402f6708a3f7e68d226c339cdaa042a80b1d42c129034aabf1ea55a64a4e06418014d9f046700591850f98e98dfe604c968bad2004d0ea500a821f20f2fb64c2d75306d441a52a653e961c02476731101552e6129dccd018dcdd741e5bac4940c26bfd723d328e8080001e78426f130187a95159f5381950b0536be29034aac8810aa3f7e80da66c339cdfc9eb90391240f92eb49325a7f98001343a9405015043e45d197145dce5e079882061cc00234b850198c85c1e00a022572bfdc6b57097401343a9409a200abfd704c7cc785eff30474c7078080269203a9405015043e704bbc300c7ece11344f2220289700a16b1781e61c42757e540694d8f001540ed53819cdefd1e17c8602b758928184d7f887124f5b4249ad3253904a0c00cc6dee3ad02c985d69384baff30474c6009a41cea50140541101048f52a3b398e73e9c0c88b38a160a6d7cb91e9481a040015590031fc0854ce11406d2d1a44d86739bf81c885d6936e04992d3fcc0009a4c24308691d4a04e0ac04f4d2ce0900a23398e81239cf8100003cf0f52a9c0ca85829b5f1481a55644085501b4cd86739bf81c892017cc5771f,
  0x118a185e7f6007d10165ece10f1a910c24f315a0757f3c59ccc014f922c1142cdb8550b1040a295c1c190215b2d1aa440125552086db61642ee90da5d186cd611d2e56d99425830958f2382ed543a350200a4439249016ed60b521c1d02755bd9e60912d6b7848ddaa36ea10615b984d09b83aec332194bd5c4405ba5b8776991d525e07975c3161746e6e4956ae83d315dae564616d55eda4c062a03702d313d73197429dcb2017990211d212dc78631c80b671f32404c2160192d68152ea7d2ca54c99cee240288ce0192e1557e9c0ca6cf899498148137a4343642139414971127020020b23001c2391483368ff5cea213556f091b7023a04ceed32f03cbade30b5dd82751069e3643cc1ddec450b06ac3829036ab7b6ed5ea76b28b1a242d7f0aa2b7981daa70339adf6382f909100c00004da3d1082401c29e331500802d9889a67a6792048050400446700591800d01488019b20e2b5dcaf881a822840a9b5e48345ad03a34042c65eab960cd21221849e74c00fafe78b399d386f4d859a5d400a849178803d8db621746c751f244906278344b9aa7f733fc2a7741870b1842086dd58b454aca87ea2a3d71232263d000149853ddc3b00001f4405cf8023d08501d49c3c1c80b44091d9cc739f116b8080001e7843af1ea61441a50b58bc0f30b81e02777d8ea838abdb6042a80da66c339cdfc0e44900be62bb8fae172b22eb4aa7054caf53ec076b0dfec627ada135b004d238e53a9449a28d706536944e9f47409150187272139bc00981e0a043af3e8a80c9c0c89cde9b4a0800a3a04894ee39cf99b34040036e044f5b426b6a16b00260e55c260ea5f1e0a04406016b9c0f0139801eefb197f35541c19f2f57b680c7f02153384501b4b46913619ce6ff2017cc5771f5c2e5644cd734c940c008275b13d588ce00b23175a4db8154e0aed61bfd8c4f5b426b6009a471ca75288a757378d405741e5c8f4ca3a02000cf97018fd9c2250b58bc0f30b81e02777d8ea83803912af6d900be042a8fdfa036968d226c339ceb16eb125030bad2a9c15dac37fb1846701ea5538194d9f132bd004d238d23a9449c4c14eb848dfac376a91416c18571127414960089421b409d68e4058731040cae5339dd4c1b120154a99109c870091da5d401a8db8d52da51b5cc00f2fb7ddc2778d92ac38aadb2002a90dfe076a2eb4aa7054fb01dac37fb1846701ea5538194d9f132bd004e56c752893053ac1c80b0e6208195ca673ba98362402a953221390e0123b4ba80351b71aa5b4a36badd626007928185f6f93570ee13c785ef1b2486ff561c4e06755bdcdef09f603b58623380f52a9c0ca6cf8995e802a5348e44cb851270a756246fd61bb548a0b60c2b8893a0a4b040041646140184e6f0692840056965c46731d024739f020004a7703e88cd9a50b58bc0f30b81e02777d8e2778aa0e26c33abdb6736a1ea56042a4e065fec676b0d32bd281a662bb5caca3e6480985365b260302c039adf496b70a98c06420c97c9eb684d6cbad26dc0aa70500475ca75151a45b13bc456b13619b784939a4b76a8d2094185623384449d05258a00c08b309cd309ad975a4db814d6fa9b2d8580615,
  0x186c24f8146cd3cff0da80de9b3b16a1082a30053a752271af55c7a353d9ecc5a123e493c1a4fee70e1642ee9461b526ba00a8d2a75228638d5c6a163d816495811d5932192e03d2f5d2dd624a0613d6ce412cc6dee3ad0020ee05d13089cbb7cc06506e14cd604805915505c0797f9447562e03d2f5d2dd624a0613d6ce412b8f927582d487155bdb76af1216c54a109268300357b6985c6bb9b802371081b81a44c05023923298dbe6761830add42682d4dcf506d091bf043c04dd2dc3bb4c012e84370e85fe504cf3043bb4dbc242f03db7532eaa2082b227260f5a30b8d77370046e110371b71a474047243cb9562df1a4605925612fb74cb850415c46ef0926cd0660c00cde900b24b4382060000f9107ad4e6d557b6817811d3185006193105cbc4d5a80206e3692e8c044047278511bbccd613419830024805cde900b2491d58d0112e03ccf1fadc7939b555eda008340da4ba301101003e4000063903f04c410689e4ca76004e23866118138e1f5eced833aa60de4c30a7f164b2d61081581c62ef156ed7bee4d011a8c34013a9138d8cbe57238fe6c3571846d59336512920c0c00e958f0bd048e0ba36473a66d2b272397ac03ab5792bdde97509b022420542e1069750fd384151ace66bf9e35e9c00a7b8d207b350b327294964e8c36a4d74014a9138d5c3e1664c693f53cf592420542e103f4e1e8287fe2b1e26840acee82818890546838ad26ba7d862ce6600a7b8d866ae28c2469093cc464085a0764bb61aa3962f055bb5e82834045efb936bb1e73e1ba31081540c4507150038d86b23f9ab8b2f5807645925abc95eef36044d2ea3d050fe9e2102987411fa9674349fc9482a341c54013c71ac9227c350b3880f2fb58bad850069481b4fb014ee528035529b51a60c81029af879af319d53419100153a7d129c4540600260cc602a0a04c22e183cbed32eb6cec1373098eb0575d48f30474d82a4386f0926032aadedbb5797db9b753890b6082b8a942124d0055a6510831801bc219cdefd35a3c785ece1148488d320802711c6801f820c27ae496b1900bd6c1e8f90d723d00471744c02f000e2d438bd0ad411af83ed9a7b067a00a8b597830dfc7d21b54b06058074ac785e82005221c92478c37db51601d232517a0a7c34476f27b4200522750e7b3152430de844daf234bb5681d556d96730926ee4690190206a8e1ba31e82842055e73e40c45842062ef1efba63d1a94365eced6332a3dd29837850b29f0c86c24d6eb3e05276a53da706289a8d3d1f1e4a0612f28005221cd949208fc3fdd85d232546c827c34790a27b427acfc013a7b3151dbc1031684c39f4f068f2144fe4af5332436a873f0b00e2f42af83ec19d0dd252618002913a9248a1cf6632f12430dd844daf234bb5681d556d96730920c24f3a91c69801f430597e85449fc5c0716ed5232245c646e8f005221cf75e2c12482350c3743093cea471a6007d0c165fa15127f1701c62896c08dafb86ad357b3ba60de9fb792ed85bb558bc156ed49a7cd0111f02aa30d87c28daec21a7882a341c56935d1ba3d171948c8800f7719fcd5b91b51ee94b95c2858960c436969593802910e6ba4b7007,
  0x19d391c26d34337a2400543ee643538027f3a4b1f87c2ce88d27f739ef361dd37a9998f131ba31081592cb5070f560717b3855cb10f1a40c50feec57bbc013a91b85a88c36f4f9af53331e2637462102a8387ab038ab9648a3925e953e9d3c1a358473fb9b66990eea2f508873f20628af77ad5e4009d431c2d4461b45b1c89a102ac6e9a0e1eac0e2ae59228e497a53c1a4fd4e420553e18414e9f0287b84428583f51206287f762bddeb57921cfcbd42002750e86385a88c368b7a837a8cf69b326007d601d5fce567300053a4abc5a7491634042082a3346a1626f21431b9af5330dd2526183de44900ba3e48009ec92448c432023837a8cf69b326007d601d5fce56730920c24f1c4505913187a73678349fa9c840aa7c30829d3e050f6cd91cb1541c56f4daa875ea111a81439f859d287dd98f461fa88feec57bbd6af20052e74e1369a19a37a8d3e9f3c6c08d7ccd6bd2e182ca6c2e170887dd8014b9d489a8ae3d8f99a236bd2db34f860b2a1b185c20f4143ea74800a21a9e7c349ef35ea661ba31081592cb5070f1fa890314004ea1ce16a31978ad46218fdd30b22e32893fbd8502e03bd4cc31448dd18d8c83ce7c840ac2858c2104965a8387c36e4c5a12b0393c1a2ae58878d4fd4f22e81081441e8a0628af77a5cd547ae1fdd83f5131e8d0fbb002973a709b4d02ce9225b0231801daf4b17eaa182c48c95ab2685c227c3449060f4149ea992aa03ea74013a87258fc41167469f50b3b63210a16436e53c1a4fd4e420543eec00a5cea4496341007c2ce806946c250a5ca80d1d024a2bd1ca4c009e4c94879cf1f80800ce1101f82009c471a4d0027205503e434cf501b4808002402cdb8c07e088f8f39e644c9ed1248280209e288726ff30264b445541d5a4a56c0349adfaa98554bb56802390983198ba491405409c6099e60e7781d5870dc1254ef4dbab556d91016c005515bcc0ed4009cc49fcde3a73044d33d33e8e2402cd06623e380271368e340cc200271a92d2114e38ed13c8880a25388a80ccf2409c8a008e1985020048138a1b53b95529b3204079af319d400a44c1985021c9f191f1e36bb128183f051269f3de4c7c0a16f39232521a9e7c349ed09882061f157f3c3ec329cf620a8d2f2b63d1a1f760052e752271ab8d4f644b60463003b569a2f42d306ebee323e3d51869b5d8940c1f828934f9ed383e050b79c4353cf8693db935e967d84c31ec4151a5e56c7a343eec00a752e752271ab8d4f6089b5e46976ad03aaa0e2ce60ad96c9061279d3003ebf428b80e3144b63202de7ac6654c1bd4798bd7b1ee110a16105469795c3eec00a752e75228638d5c6a7b044daf234bb5681d556d96730920c06e8c93c71081545059031144c6184207a7358b429e0d27fce46a050e7e41c558f4687dd8014b9d489c6b0350b79e9f496d47c0a48c9486a720a8e935d004fe1ce316f3850f39f3de44c2102402ec5a123e48009ebd18c8ce68a1e73e7bc8984204805d8b4247c91ea669e0d06e929f9664c304ac9d1a81439fa4b396b08c59905f07db34f60cf4ff0d20a8e935d4bcad8f466ad2a142c87dd80151a5cea450c71af3982c85e421f764bcae94f6,
  0x1771f5d66a089b59a00723858c6867a2c69a941055e58e42c424b1b5707110fd55cb163329159e9837850b18286a7d3a1b4b1801dadb017ea91c176ac991b1d490612f2b48bf27bb13ebad5aee00542970e63251006b340f859679648b24aa0e2be20840aa0e24c41030e833a1a4fe4a009e3195891400b1f81849c752aa04605c800a48c9486a79f0d27bb187dd92f2ba533e7741610811e8262c485c0741054628642c41801f570717b3855cb244fc6bd397f3ca70de9b0b85c207ea240c505a8d59bc55aee3ebacd41136b36a31c00391c2c63d9a19f2649061a8234b9a9b34c3fc2a1c2c4acaa1acfa40d87ea2a3d70014a9d429c8e16b33e98d811c3858d593436ea927e5206d4bcb0fd44818a51eb82d46acde2ad771f5d66a089b59b0b8435e9d4e1bd3617518e00244e470b18f6687e47524184605d2aa048c9481d09f0d277969eec51fb087dd92f2b0052e44d663200f87b340f85996882bba6840aa0e24c41030e828d9180276d663259007b1665a20aee9a102a838931040c3a0a36473ae810540940c25e574a7e24e4cd411b5e392397c2e10b00e9e828d9a7ad6687f868fd44818a51eb82d46acde2ad771f5d66a089b59a00a8b91c2c63447030959525df9481b002954691429c8921f0b1f91d4605d241847c912efc9e65a977648a0e1c2c1801e1b4b4ac9c5e881fa88012285391c2d716470693b8e4fee70e1642e107a0a1fe1b509d2d662af97499233d46b1fab4fa743696d611b67a8d543af5083f512062947ae001c8e1592b0f82d468de9b0ba8cd0f4145a235ef223fc286a8e4805e1db17a7351f2446a04014e9eb19647c1f0b51b719d0d2142c9eec61f0a3f050f70ba60dea3345a2346a8b410567f437bd010b130053a18c759200f83e16f565f2246ac03a00a73d968b21a0b51a2c86dd61771a40da7434a5d1a7f43632467bb193ceaa34f87d317a8400519b2b256200f83e16f50287b841fd3d0a16108150db91054c009ec38f83ed88c24b1b91a4110161902117191ba3dec287ac851c1748c967c349dd05842079ea58b121aa2d0491439f91a81004f24cc6562005a9192a402f3e1a23e433ba0bd050c2c8bde328a0b3cf52898d8d523241848e58aa0e2be20840aa1cfc8d408027926632b1048016a446f4f9e53664be0fac03ac19d2d66200a849d78b29d46514167b645131b926c6a34f6c08daa875ea110e7e1674c6e8c420550712620818f464bcae94363d05293756bd2cfb09860b21f1c85dc5874146c8e74cd5abc95eef3fbb10314a3d7000e4709b4d0cddfd4362bd9c4972322c93de443141a402e8fd80dd18840a801acc2572591882401ec59d311b564cd944a48303003a563c2f41001ac96478b360184bbf1272616a1da8236bc72472c550715b0f410550b1363081efb062d152b2aa40da97766cd307ea240c528f5c61d061771004ee1ee470ad15d1c41a419630038b51b4fa70bd10354580277227b35d68838e235e42819021ea661ba4a4c3092f497a84439f8014e913d9683416a34b10a165469f0fa636046d7440b80e3141a402e8f924f0693fe8c8fa62d8e3564c8d8ea483095954359f481b52d9a97350fd4547ae1fdd800,
  0x11801d570e79c805a8192e4500154605def4042c4d231f630812c1861d1127290051d88ae4a239042e89ca68c364906297764ba861c2c2102a17711fa9482a3a4d74013b8638d2992dda4d3e3ee88b79d3e1a4f760878d489ecc7a35286d47ba4eee30a1643e9897940c512d811c97a4d5a6af676b1995306f51c920e2b49ae9fdd8af77ad5e50d84d3e187c79801c6d6369aa65ba49c75ec2846735ea661ba31081579cf90311610818b4241c56935d004f6490e71b1978b0431a861b0050fd4a4350ce86896d84f6488e0ba35fc91418c37ebd9c489f0c3a25186d4bbb4fee70e1642e942d43b5046d9a790546838ad26baaf77c36127c79802a2e36b1b4d592a14f068c47f4ee46f390002a33e61235046a163fa328a0b3db22898dc938951a7b6046d7e4b550ebd4221cfc2cc930e833a1a4f5e73f53a5d424205536163f4e1e8284151a0e2b49ae9fdd8af77ad5e400719f0da6a798da9776a3ca61cfc490621b4b4ac9c01489f35d2c7c1f724612397c9e74b00eace674e1b802a14c922f169c4dfd406ed7442f6714f998b80f22c92cb883141a402e8fe4a0e2b49aea5d428d91b0e833a1a4fd4e42051054600a64f1c6ae3e1a87c2cc95da9436873f28f2986d2d24186b6c12b1e005227c96479f07c2ce485d1b2048a0de4fe186fea037a7ccd641d5ece1632f913cc5a876a08daf274a061874449ca68c36a5dd9b34c876c58b4247c910715a4d755eef5abca9b0b4ba84840a1fa70f4143fbb082a3004f5c67c369a9e62776d89dec4a90e0a40daac18a2c03b04d3ccf78b80f2d43003cbf963ae39bb54830ae0acdabdb4aac8810aa02610b00e135b27ad8325f00441fce55b298b83c0a02b531c977288ea900421b8b63a17c9d9616c4ef715ac55070de1254e0adb81002ad106e1d71c1e5cac976ad26030900b25ae88aae004bd6c4e2347012394c8ed2ea40da8034a96d28dae0053278c23c678693ec050a5ca00d1d024a6c41ca65dc275206de2e054b6946d73003cbfca76d88eb05a90e2ab7b6ed5e242d8a940180197db8124b0055a210882a98b8541e0299a4b820ae135b047260fcb72095c2b4250309eb9900be3e64719782c030c98a042a80a3666b02402c9ab223ab1701e5dcde342e8bb85cedb4fb548aa85b8f232e832040c6390047220fe69198ba3c15080280a0200d1a2674d81d752980c9bc2497db9b753820ae0fcb709a9bb57890b4d2028a942124d0794418011301813c5149f134194cf3dca5f4e970300329b1c2e61004ca391080b99749e33130883c15080280a022363a8c0ba48308f9225cd53c1a4ee3891b3d36167a0a366987f85439f90dbaa5655481b2082b4ba34fe868589b199e2d46acde2ad771f5d66a089b59b47ae206283f51001c8e1341a846d59335d10920c0b80e978f8c506006c251222cb3cf17c1fa70dd8286a8cd060075a0745e825ece1632f4705e44cb46c8c014c9dac9208316472e33a1a428593dd88027d0e861f07cfc9caf83f24c72f676b1995306f4fa735846d944b050c30038bf54d5a53ce7d0a16308410dbab168b481b52ece917e255413dd8900150f8510d3c7e0a1ed9f518e0fd44818a51eb82d46acde2ad,
  0x129035d026abdb4aac873d7e05a6970ca402f98aee3eb8260309eb35d07972ec99dc096b4004da391084bc1d4e15b1e0a04813051e62673d41d3606d09260326ec0e5eae3b04c880b3ae948eac6fd5667700047212ea70ae4f05024099d9a53a04ca2bd3cc1d3019ab28d3a5c0c00c2e648f0bd701e90ae576b32729e677084279dedf3bb4c8ea925ad001368e441fce15b268be260a32465315dcbe384c0600264b6271288ca713bb6c4f162d48705406d56d853639457b0015260330331274b800ab3f9dc9a0ca8c4eedb13c58b521c1501b55b614d8e515ec0054980cc0cc49d2e0600617324785f5783c8572780993b2c7547376a90615c16b27769bbdbe009b47221087f3856c9a2f8513cb8260323c2f27ace43a65d07a076d5cea2ad8e25ad1bb54830ae0b59004da3910843856c750a23ac956c73c04e74e53bdbe5e079859eed61a7d2c50c50e012ddabcbedcdba98ed291216c10569a0cc54a10926a64f60c008980c09e28a4a410651a8b32132a74b81801c1eb44d5a85cbc008e441c6d253198b83c15080280a02230590bc843612d9dd9f0287fdcbd918934f8f8142de710d4f3e1a4ed3d0fbb25e574a764f5927b751a0226d2c90546838ad26ba00719a8b290913d8640857c406e8c4205503111aa3984207a0a18bbc41c558f4679c81181747c79281849a7c7c0a21a9d2f2b48c967c349da7a1f76a53b0f6ea34044da5920a8e7ac9003d9c66a46050fb093fa7a182c2102a17711fa94013b871e8809ea643858d876436127c0a1fd3c42050fd4ad793a3e3d3a1a250313f92a5e3e9079c2ee8c3a224e53461b10546838ad26ba7b752c5e068089b4b33d6480294e3353b0287fdc9f612f6dec30590fb9cf8693b50b1040c7793d5de4151d26ba7b751a0226d2ccf5929394b0e890bba0c5e600a3b8d206a798612b1e4ba851c17210291b231fa94013b4924080a10c2563c9750a382e4205236463f52ce8693f79a45064151cf59293948028ee3350c5e71b4434649b7790a29c377bee6a30da6d34fc146a08cfb096bee2182c16f3a1f73a4d74f6ea58bc0d01136965272985dd116806ca25eaef48a0d87449eb2401479fb8cd431798612ea14ac78840a4705c7ea546c827434790a27f437bd00013c7a31d2490203c8693fa1cee46c6102302ec59fa3e42009e3d5849077ce648305f07e46fd5eced131860a1a98377a0a06007a8bf9e72016a05181748c7e4f2e4b0615d134ac9c5e886b3b29f0c3e051b34c3fc2a7f437bd021c2c63082177461d112729a30da96c986dc98b4247c910715a4d74f6ea58bc0d01136964013d719a9932e930c15cf891ce179bf18a0e4b304805d641d46bf96b34a80de9b4d16a1da823a7c30014a9f361acc258239047d353b3202d40b65128ce68c360f5332f670878d489ed25db2be2037462102a8188ceee2c210429930fbb31e8c979590546838ad26baab76ac5e068089b4b2c5a1002973d719a99283186c1201792f491b1d5ece1632f43c692418913da1f7663d192f2ba50da8f1362d091f249e0d277929f9652b2717a21ad32a7c321b093e3cd6af257bbcfeec41c56935d0038cda6a2cbf51318910c182867a0a24ef5,
  0x15617d92b80f054ba009b47220fe70ae96c9a2e1104d15562e03c4605ade6449584c9e6ddabc485b1528030020925c105707e5b9db645541711b09882ec7c4d5c4785f212201800008e441fce033094400a020091a030c9702a8d4e4aca2c04f33d4ee53261d6f328db8c92aa3003cbf151e9d1763e0b9909ab88f0be42440300213100047220fe70198b825100280802468ae0b6e83f2e5d8d22aac0108702e96e4c244cb14292936ea609258419504159a8b307ad3884ae595b4cf51b719801e5f8ac26204d5c05cc91e17c8488bb1f01800008e441fce04e198b850128801404014ad1a64c3add624a06050064f5b064be1732135711e17c84880600002391a883f9ca6628094400a0200a565f720943003719642a5a35b29301908949369414600740928b0072964f06946c24eafca91550b587a740044210fe702e8be5c260942c0a8a834a6c728b0e002a7609e076d78d92ad1577b7c0110843f9c0ba2f970a84c1e02a2bca97ab8eb8e2272dbb54830ae0acd53b64015688421c0ba2f970a84c1e02a2b5a710960c2b72ada0acd2744eaf642ab09e02751069dedf50b58bc0f2ebf8c2cf76b0d3ec028236131070974288c8cba14ee5320416e3c318e456711e9d1a67a004da39107f1984a2005010068c79c1057335841f9648059356447562e03cbb9bb76071a171d9fd1770b9db6455442620008e46220e05b298cc5d1e08014047f658eb8e6ed520c2b82b36af647809ddedf2f03c0110843b16ca630170a84e1e02a260f30b50bf963c04ceb8e6ed520c2b82b36af6d810aa02c729034aabf4e065367c144549eb672095c7132ebf8ee8d1e9d14ee58cba1325a84c41c25d0047220fe5b198ca50128802a0a022341e5fcb185c075c73c1ed57b6c085501639481a555fa722b55bdb76af1216c54a00c008278a008e44210fe5b198ca5c2813850251002809150797dac616d28300a8c180138652e1405025104541e5f6b185b4a0c02a3069d5f9501a5363c005503b6d5b1c74099e608de12376af1216c54a00c008a4a4dba9824961065410566a2cc1eb40088421fce33b194b85012880151365044a46a2c8a38ae21282002e5ad8349a008e425c0661002809102cb884a6b65396b611294205628e2c1496080083785335841f9648059356447562e03cbb9bd5e0f1a171859e7809c5dc29f6a9d5a445540023918883816ca63b198ba3c1002808fe651a8b211293884a28e3396b70815c15e7335841f9648059356447562e03cbb9bc685d1770b9db645541701e6167a7d1add8197da6992d384ba008e461fcb6531dccc501e054088d133a6c0eba94c064de124bedcdba9802650573371e6c729036002a2aafe06f64e065e2e04da50c00f1d024bad51ca58bed3aac1800fe4fa60ee501e23416455711d592e192e03d335e2ed664e06135711e17c874d037b5560c7609cc6de7547418570979945809e67bc5c0eb6e9e5a849551801e5f64a6cf8280309ca20e011a0d505ac92d68e012b8d18e5d49751ab71e29dca640818c72009b47220fe69198782a10050140401a304eedb13bd89521c1481b57b69559000aa40de0507b0e2ab06a9d88ec137609ceb8e77b11bb51,
  0x19dcd1cae0561f0ea500a020421f5fcf182865ece29c371801e44fba6d345a87a5d78015085395aaac490f85c0e18ca4d92d67068085a0707cd6fc14b3042f92bb24a81d33b2de8fb7bcadf4003583c08fb91ce15b2d5e07e49b75fcf29c3760a191680a6d3461be6a08d1c1716ed5b32848c7dafb84b061272987c292aa0a30d8fd002002a926d85dc51b231fa96752135b28225558bc2a25621a92975e004d1cae03a9a4a0140440112d8118c374d5a6af6774c1bd3f6f25db22e323747bdb5483893d5dec4100b76ac3a224e52c7a1a464b461b4f86949bacf6e4d7a5c31f90f851fa43512b52ebcab76ac5e06b65044aa009d4d1ca75349402808908de9fb7a6d364b1b6a08d10d16ca251680790a061bd16ed40150a44ea1cf67a3598ab04924355b97b9f97afc4acaa9036a3dd1ab4a850b18bb0a5d7801509d43a18e5553f1f93f928fd3e90d5248302e03a5e503144b6046d7a71f6194e1bd36762d42356950a16002a10e862f528fc9f3c9fac2100bf54c7a1a464b3e1a4f54c40912162c009d3d9cad4622f15494dca7d25181f02886a442c5800f672b5188bc5525081221642ee90fa65186cd811d2654d793a5230f73f31760d5a6af6774c1bd3e190d849053a934f9f0283e80544ac858b52ebc7b752adda6b65044aa009d4d1ca7e3a9a4a01404485e53d923d642c6102382ec39f23640f27e8bf54918fa5830007b35188bc552512484204627324182f83f237eb050c30038b5028c0ba3e42898c3d051277a801ecf2622f15490420b9fa0718a185a7e6007d0c165fce5131b920c2469017ea864084aca86a8ba40da4ef5410568f4479cf90311610818f4048c8917191ba3d0b16a5d7800f772b5188bc551f8590bba43ee7461b4f86949a2cf68400a54ea18c5d840db8243b04dbf900055a24da3c1d32561990c9d42697e65d3516e091bf9073b6cead22e03cbf9a6ddda62bb5cac8980c27ad9c82570d7613460055a24e2682e934663015094200400b2238a9deaab06880b4ec138ad60f3040055a24df3a640020d2802c991416c185711ab416a60089421b608bb668bc0f5cea0bad23a04cef063cc12a8386f092a77a6dd5a202d8a940180198dbdbb54059320c2b82d64015689421c26630020055d0d27daaa1609701ea34c1481a5fc10f012515e8e5263b39a60322202a74fa25388a80c27288380468353804a29d9396b60d2680212e2682e934602a08005461236e04ddab9d02712d19e60f53b155946ec13bbdbe77699781e617637eab088abc58aa14b975aa54068e8129ee79457a3949a60329b3e0a00c272894d8e0e014005468354cd790331394be9d2e13818180192d68152eb811a4d5c05cc91e17c8488bb1f018000346446eeffb44d06737a402c92d0e434cf43d3a0ace2240288f8e009c470cc20023b1d8b8cc3adba796a12554008e425c2a033184a03c13009d9368c0b971988db8cc00f2fcae2f355b4548aae970ca636f830ae0b59139441c02341a9ca5f2eb553dcf29b1e002a8198942971d02472934c0653a5c004da651c88421fce15d268cc3c0c80a2a133cc1ceb02ab28db59977b7dd2dc3bb4c012f843f9345f0ccad5448059801e47,
  0x12a646a838abc1cc2d40054a24ec71341749a3c998942004008d625709a9cb5b3495a11760054a24e26db4174742808010022b1cc44051d0247a9812e0073815106942c129034aac57809ddade4fb54b80f30b50f01377d8cef06aa0e2af7c8a0b623566d19cbf821494a66bc4e97020ca270303003351660f5a26ad42e5e89de001529bc81c6d25d1d0a04a100500467398880a3a048f53025c00e702a20d2858252069558af013bbec7541c55e0e78099de06dc2c3b5bce76da7daa5cc2802a537994820cda69270e850260a04067aac2056de12415e60099419ccdc6d160329d5fa679e540694d88ee138f4e8ed6f27daa24029706a9b3e08ce028030ac8e0c0082c990615c26aade12376067609bc6c87983d58aedb2b38cb227289ad940e01044aa6835416b200a94d224e470b4174743314040080115d7c9aa31481a5562bc04eed6f1701e5fc1274fa2a030a7640d26c22ba616a3bec678c95507000ab54a24e270b69a0ba3a198a0261002004575f26a8c52069558af013bb5bc5c07985a85fc11e0269d3ebbec677830a80d541c0a76557be0349b1416c22ed11ab09ca20e0138cb26b65044aa00a9449b6d05d1d0d2501002004560309ca22b3e838049c0c9a0d4e0128a764995eb96b60d26941ed08bb5560cdac91d8267518bc5c0796a18322e32f26cb61601d5eda5564064c40321054c64b5b8023b1281b41746610020a802341a81e51729a44d8f15e81c02128b0dd82777d8ea838a9c166b7d0055a3af0711d41031051054c3f4e4f0687a0a4fee67f85438590d0b224fe2e0742e942d43b50533b10ab5dc7d759a9a0698004ca62a34d2ebc858b10d48e412d44ad35be854c6008eb89c07528020423093cba4bb657072471a55c390c164005517191ba3d07127b0a1eaef62081e6d161d118f4348c968c369f0d293759edc8014a9d4355888420b02c287ba3de6d11b6d9131b920c24f2e57071eaef55c398744400568c3641b3293759edca182c91ce21f0a5e07cfc1460a1922833da7060071f0390b16a5d785a8749c9a174a5fcf29c37a6d34015072b55587c1703a86c648cf8693d922382e918fa5830934f8f8a88d408b00e31433003ebf9cc906123962061caa7e43e15279d1f828bd9d9ee174c1bd3e9c2f4435846d918c36ea95955206d4714a162d4baf1f5d6ad772cde200a84e9cad4359a0529163f567bb13ebad5aee59bc4014e9343a1880358f85a54038bcb02dea48e5881872363a3f4faa9f90a16248310fa625e503144a56550dbad206d4baf002a1469d395b2b2561f0d0311849e5d25db2b839238d2ae1c860b22e323747a002a893fbdb7a83890b80ec4100b76ac7a1a464b3e1a4f6e5499543058940c43e9897940c512d811b5e9d4e1bd34530bba30e889394802a1479d35164ac421f0523092eda471a55c390c1640055127f45c646e8f41c485c077b6f1882016ed51fbe63d0d232518a267c346c08e93759edc9af4b860b21f0a93ce8fc145ececf70b49ca5874485dd00150a6d1e74d459210f8290a1ee167f855306f0edc53e9cd611b541c2f412382ed9942463e960c24e5295505186c4005524db0bb8a36463f52d44ac435252ebc00,
  0x172b5588b0551e8d41c87a09f0ac0e2be5d264253e19239c00294d5612f560aa3e9a8581c93b5b7e94b38c507501ba410b4f861f028d9149fc3e858b5369a009f429ece56ab1178aa3d0b03fbe18a191c6d6007e74345fcf293759edca9c37860b2a30d87c292726a6d34013e85395aabc3f87dfaf3900bd0a8c0baf83e8f923067b3c1a5406f3b50d3e18414ea4e4d4da68027cf66ab1178aa48210fa85478d810f67e8cd202f42c8860be0fc97a4c19ead669501bd369ad43f2f5094f861053a91b39f028d9a61fe150e16436ea95950d517481b49dea820ad1e88f39f20622858b52ebc008539588c3582a8f42c040756b3459cc2a037920c29b3b91ce0014e932f560848c3dcfc858b24d3e3e0510d480072b5188bc55250807e955206c94dcd1e893ba0b08dcf73f31510d543af5094baf00214e5582a8f46a169b902d811a0e24d70c52ebcbd423550e0072b15607a350b5109d20284f81448c7cff0a9d6c12c18876e21b4b4ac9d2729a30da934500529aec53d060db3adea3f7cf7dd43e983144a4e53461b5268b4baf001cad962af16082352077c9394a38db461b4e86949bacf6e50c1643e983144b6046d7374fe86c61052ebcd54380214e562309547a169b8287f851f53b0e16102450da5a564ef73f2f508d54380214e56bb11547a169ba4495939053ad6119f028d9a79fe1af73f2f508d543802a2e5622a8f42d36340d62800394d01235b04a40d50404aabf1ea5538194c9ecca761301a36e311048539d3003cba6b4d96c2c030c97cbf9a5cac9b656049219c2298aec980c27ada135b0054a691272b89a4d05d1d0cc50250a84014011580a2338094e828030f39e273da60329d5f9501a53623b84ef1b255b247935bb5bc9f6ab6cac00a9449c4d05d268e8662e940942a10020046b5025030400524e523f4e5186c7a0a526ea7d84c30590fa625e50435252ebc0085395b27e148818b1263f55041540a28646e92f497a84160a16b34a80de9f4e86d2dac236a83987419d0d27aa62002a9b0b85c207e9c3d0527f736cd30ff0a870a45e6c59bc55aee3ebac86a442c5800e5359a0502879b45ef4044c6d8c20921b98b4519a2a903640055eaefa3ca506cb48d9d24fb42c5a975e56bb92aa09ea98800a21a91874191cbd601d59bc4013b85395b0b4358f858280eac65eb59a489f7500724e4c2d43d2ebc0085395aab2561f07c2e070756b3458cbea00e913eda82316ed5b32848c7d2c1849ca68c36a4dd5af4b4ac7a182c471b617711fa967429a5d78faeb56bb966f1179b0010e729acd0299a2d0dd50070cd14d411a002ad944c963683890c00e880b310402ddab0e889394b1e869192d186d3e1a526eb3db935e970c1642c52858b52ebc7d75ab5dc2f36002750e729acd0290ba464a8d40cf8682c0b4f6e50c1642c533b36c3cd88f41224fe43522162d4baf1f5d6ad77001ca6b340bcd90da80a4fc146ad28f7083ebac013a85b94d66814ca68c364906293754bc7d2aa0860b120172002a177146c8c7ea521a92975e004ee1ce5471b6468c0bce86891b3cf54c9550100142d438fd38d4119e8293fb9b66987f8523d04d7440021e7c210bcd82778b15df63,
  0x171268cc5d1001004200744c9ed1248283e540694d88ee13bc6c9561c5560c76099e608de12376a2e8133aec332194bedcdba9c1057070e4c5764c0612d6f53b5cd6d05163054c11c17bf8551f32404c2d3a4c0ed521bf93d6d09ad9d5a49f6ab9db6ed6f00272e5712e934662e8802e0210091b7566fe42202d89deea838abd91e02777b10a40d2a87dbb5405931a7498ade4ead24fb55dade28b1aa76b004e60eff4d174401cbdc4b21541c55ec8de123c04edbab3bd8910d99481a550fbb5bc9f6a9703b370b1d439179aad83cbb1f01800032154ed735b41458d1c17bf854ddaa02c98b95947cc90130a6cb70615930181601c16b24b5a054bad3a4c0ed521bfce030192f93d6d09ad801cae133080081600824900d23b38442a03344f229380880a253a0f0123b4b8e526273da8034980ca8d849d5f801a49e4d154400a0fb04a40d50404aabf1ea5538194c9ec4c061591c1801049219c22689e452701166cc41032ba2302e8db8cc00f2fb4cec133cc1eac38aadee242d88d59b41269d262b795cac801529ccd22d084d1d0cc5c2813414020eb04a40d50404aabf1ea5538194c9ec4c061591c1801049219c228db8da279329d852703003c44122fe6972b298aec013484369a49a33170a04d05008242267921a279046804412151a5b7022eb4a135b4d96c2c030a974325f98aec980c25ad09eb6004d23ae570b48ea500e1a5c81715e81c02171861b7022eb48e816a9daca2c67f0aa0654049219c2289de2036968d22424469905763e9b0cc0c009adf496b70a98c06428e3b00138330800818c28a4a49d2e0419418019a8b307ad1356a172f0026f2071b69a45c28050300207944d06a1363c013472384ea500405c4ae12bb941ce333c4ef0092433844d1a4002a5379a481a4ba3a198a04a1005004169dd306ebc3f53e18414e9f0287f85439f95104436eac5a2a5655481b51ee93bb8b56950a039ad94112aac5e0ab769edd4683584ca62a2b52ebc00a94d224e571349a0ba3a198a04a10050040e794f648c6102382ef53330e7c8d9021e2ef27a8dd24934fc9908bc3f0f815259853e18414ea46ceb20e9f0282d363669eb59a1fe1a43522162c00a8b95a8c4582a9287a046de4b2d45a01580e59ccc61be17a0a9c374705ea30d87c2923673f0512aa03ea74800a46c8c7ea59d05a9b4d6a08db20749ca68c366b8629345620205a6e21a92975e00429cab0551e8d407dbc976c8b8c8dd1ef6d55386f51869f8290fb9a464a7d84cf8690cd820e24f59fcf684d70c24e53461b5268a00a652a74c5582a8f42c0b6de4b2d45c6558167b6f69c379d9b5127fa6cee182c47ef85c075e206a34f87d30628942c59071249ca68c36a4d16975e00429cad962ac0d42c03bd5e72093211787e4605d1f249e0d276a548d9c7c0a4ac9e9f0c20a75ac233e051b34c3fc2a1c1f6a8727f4363081860821a910b16169b8010a72b1160aa3d1a811be49ca51c6d18a268c369d0d1b023a4dd67b726bd2e182ca5d78013e87429cad40fcb64830563ee4f311fa95681d9d0d167339edca9c37860b2a30d87c28fc143e87247385e07e9b4d49c9a975e7bd027f43630818608169b8010a,
  0x11494820ca35164013971b48ba50041b8123d4c0e702a20d001409e4e140747f16c46ad1327b68480a00b7eaa0d26c20570536b74d8bb33556c6ee13bc58a540694d82a0c019cee4d5ac1eb42929041946a2c9d5a4ed6f45dc315bcc86fe9d10c0ed4172f00272e32e9404a083707972ac5be348c0b24ac2645897db9b75326ad60f5a22aa1cedb00415c6dc5d174da38abc1ea76b3c04dfc233bc0c01549cb74e86c08195d0631cc605c02c346e6e00904597666261980a233c894e2d0110a80ccf2409c8a00690a040092b804164f06936242d840ae235682d4db58a26ad60f5a1494820ca35165a7498ade6437f4e886076a0b978013971970a008180aa02c77f980a40d0a00caabf0c97001024e9402c212782a211216c205711ab416a715bcce03107ad384d4692a841946a2cb941c008e38db66610010409a5333c742c004816c9e33184983c10058aa6814041946a2cb881c007299840040725c742c500696eb14fb00940c280349ab82aafe3c2f4e0663a634c968280329b1c2e61800a9fe0e51b5cc00f2f95936302e882076a90dfe70180c97c9eb600395c466100101c4f89038141d3a884124867089a2791166cc41032ba2302e8bcd56c1e5cac9763e260300c0025adc06428e0be3e640b00ea76b9ada0a2c60a981a74990dfc325f27ada135b7085a36e33003cbe564d8c270182e88000ff72b88cc20020389f12168283b11ab1d605179ab6b34b60f4c576b9592ec7c4c06018004b5b80c851c17c7cc81601d4ed735b41458c15303f86915bcc86fe192f93d6d09ad80272e54d198be5c02158715382d5ec8741a3c04eb758bb5864a061401a4d5c1557f1e17a70331d31a64b41401d56d8536385cc3001540ed521bf864be4f5b3bdbe009cbf9ca9a2f8d3049d5f9501a5161bb04ef1b25587153829d068bbc300c60ef6fa85ac5e0798458b758928184d5c556d91e17c00551d31bfcc0140194d7c3b4a0a4f8172dc0ed521bfce030192f93d6c0072a6ccc5c1001061966e88c9eb684d6c01397f3956c742f8d1865006bb04e55613c6c8a20d558709f4b54ef43804c41183d4d8900a0b24aa052233b34044640833c7e631cb4e9337b4d56d9001540ed5380c00238fe77280cc521d0800803180e4058731040ca298db8d52da004816c663093074201602472991e9d1481b120154ee5119d800a8328e8402983d5b20dee61e02713ab9de06009cbf9ba7411d49bdcc7509a275774d81b858980ca66b02402c8eac6dd4d701e820ae5eba5bac60fcb250309ab88f0be3a637f98028030b96d763e4d0800c000188dcedb3ab488aa890dfe70180c97c9eb684d6dc21600395c4662e880082081b70b07609ccd60798392017561c556d8475654ef4dbab4005507e5ae03d107f3fcc0bb9b8f4e81401c685c240293570173202c93197429dca233b4785ed011190211d2133c7eb71e18c72d3a4c0ed521bfce030192fb842c45541d5a4e76dc5dc20072998ba200200c47526f731d42689d5dd3606e162603299ac0900b23ab1b7535c07a082b97ae96eb183f2c940c26ae23c2f8e98dfe600a00c2e205d8f80c0090dfe70180c97c9eb684d6dc21622aa0ead273b6c00e5,
  0x150b5800a84f17c746815c26ab0536b7b98dd11aef0cff6344c9e031fc86fe503382802ce114e390092bb4cdcd13c8880a2140995caa60dc5dc2e76da95b07569115511d5b8a4a44d5ac1eb4e212b94506a089b4d0692ab85680d23894e20521cdefc008faa0ba4b15844224f891b814010492e082b84dc2643298abc8c0b24ab5741e5ccda302e8dba4cc189cd240e415bac65eba83d688aa88bb8400e369974962006010dd77880b668338ad62264f9cd25bc2405005a5896dd4c124b6ed46082b7409a137075d86643298abc8c0b24ab5741e5ccda302e8dba4cc10319d56eb197ae8525283d69c425728a0d411369a0d25570ad001368b398c84b22084220c408b62b588993dbc2405005b7530492e082b83d69c425728a0d25508328d4370994c1a471501852826ed45d02684dc1d761990ca62af2302c92ad4ea55741e1e02573361da6a302e5306e36e954b98cc8129b1e002a88dddff689a0ce6f7e0b9923c2f22aa14ad873b6e2ee15bac5c2b497ae84e6f1c9c8013890472045d2612c427e9dd306ebc3f53e18414e9f0287f85439f95104436eac5a2a5655481b51ee93bb8b56950a03d2ebcb1782adda7b753904a686838cb200701a824372f86006e412854b4e32ca60326b6526cf81129001c09c14859042d8a942275706005b8f30492e082b84d6dc82571964d6ca0894816461464d33cf99ac07a9b2402d501b23ab14ee583f2d701e32041766622aa13ed552b61cedb8bb856eb170ad0c6750048220662e948984b10a0448dda8b6eece813426e0ebb0cc8652f5d4c55e4a06118164f599255abae0474c6dfc80500757b6864c50240010dc172f1356a45541d5a4e76d81c8339a4c4c9e0a0083494d233801c65d2808010802c36eacdd81c405a7609c56f87983d587153b5bf85501b4ccd7936199381935be92d6f1c17c850155b1bb84ef1629501a5360a80fe9d1085cbc4d5ac1eb4756927daae76dbb5bc3b398880a253d47c86043744c9e0a008349539a481c82d23380204e32e940400840091bb516ddd9d02684dc1d7616fd6264328a0b662af88ddc8c0b9a0cc92ad9bda575c0800aa5eba8e98dfe6025030280327ae432650b9789ab522aa1cedb004e243128138cba0802a00061932854c12017bf8551fbf406d33619cd6ef03b6c405b56c8456b0de12376a2dbbb3a04d09b83aec332194bd75315792818460593d664956ae83cb99b4605d1d212dc791b7480800660c05cbc4d5a91550756939db71770802711271974400803010dc7712014cc18119e40a406819e726e10e24525208328d4590038da45d28020ce246ed45b7767409a137075d86643298abe5eba2302c940c24ab49eb95d702402f027223a636fe402803abdb43262810a9fe678fdfa277880da66c339ad1c063f670882e5e26ad48aa83ab49cedb10e24525208328d4599c9b800e369340ba500419d6e4a33c705ebbc3484ca1801d4ed6153005cbc4d5ac7efc009bbfdc6d23a1404002338b623568993db42405005bf5506936102b829b5ba6caad8ddc2778b14a80d29b05407f5de18063f67089a2791d9cc4405129b93a2190dfe2b7981da82e5e26ad60f5a3ab493ed576b784389,
  0x1139bc400511a22437f69d2670339bda6002a81db6ac38aad8ddc278db8de2e03003cbed6500694698129d09bae1e21c53ab72095c6165bac5c2b48eadcbad2a9c153ec076b0dfec6004d0ea512585a6f1a8080f3cbae02e47a651d47efc040c4d86739b54085501b65507157b23c04e673bbbdbe24029781e21d7985ae3d4aa88349c0ca852e9b4a08ce63a0b0a4a410651a8b24d5ac756e5d6954e0a995ea7d80ed61bfd8c009a38cea512585a6f1a8080f3cbae02e47a651d47efc040c4d86739b54085501b65507157b219dccf013aa0d0ef6fa85ac5e079842c21d78f512b758c756e5d6954e0a995ea7d80ed61bfd8c4d5a8a4a410651a8b2009a38cea51258e82c05129dc46883305a437f69d2670339bda6002a81db6ac38aad8ddc278db8de2e04fb01dac37fb1801529a2d8c251260f0401612376aedfaac485b0815c449d052582312200288d1121bfb4e933819cded30015456f903b6d587155b1bb84f1b71bc5c0600797cd0a94d894e85d6936e055382a7d80ed61bfd8c4d5ac1eb42929041946a2c80268e35b1d4a23d1d2247ece1100b0ed13c994ec0090469a4b62608d107911015a022129dd9e3f33058058732b96437f69d254ccf8db8e70333003e6f692fb7e002a7709e076d78d92ac38aaa1043af5bac4bad2a9c1532bd4fb01dac37fb189bae14eae3ab7004d1ca752892c78873b8900a668088ce71b9b8e812bae02e47a651d0e744040001f8203cf47efcd1a4285ad36199781f39b5185c102153c04f01b63bec65d693b586ff6313d6d09ad9375c21d78a756995e802ab348e394ea511e21108157ccd450e412b8d0ee15a00224752812c10281c80b3e62080138e67732a0d09f4b0e012653b0ece62202884de2603094f43d4a8acfa5e07b48449c141850ad1248a48ca160a6d7c0a009481a0d2855edb39b5155911416c0b4711bbb3e8f1d5b975a4db8154e0a4f5b426b6e412b8d0ee15a0026b123a9409608144063737018e575c05c8f4c4100271ccee6541a13e961c024ca761d9cc440510ebc4a7a1ea54bc0f69089381930a15a24950b0536be4c968140129034280306942af6d2ab2032628a0b605a388ddd9f479a21852520832a7230351649ab50b97a3ab72eb4aa70500449c6752812c108717c84cb1fbf060073619855f2172f4e4605d69002691c719d4a008430c1c4259c721ca840abe40a3a9ad1cc81067088c6e4699e8ce775206c480553a684673109bc7409130187a95159f538281ca593c1a50b0536be29034aa8528b0dd82777d8ea838a9c14bad23a648f2d451b5d52da78b81c2b48eaddb68175b765eba14919a2490055a24612582c1085c64d7472132c0cc418019356a172f3884ae5141a4aa10651a86e13298a80c273d854b4980c8a48d0726002a51270369389a2e140160814196418c0c00c9ab50b979c42572a102af99ae8e06c84eafc524683930bad2a9c14011270368ea552802c108529848d62ab31a600009a395c07528050108482d487074c9556c6db40bb84ef1703adba796a1801e5f343b5869f60002ad2e892a0b8511d021063298d8267707409a117673d40012e893a9b6084082472991ea61481b510694ed9,
  0x1ab82c9e7769bbdbed3a4c0ed4009cc4dbc5f1005018ec0082c9e092bc4b98293e1d60a9a51d48701801d56d81730d5ec900153c04eff633b586d3a4c0ed4009cbb9bc511005018eb278280312e6024ae7582b4e93521c4e06755b64ded3001540cc41801d5ec8172dbc04e9a0cbfd8ced61a657a50c58a4e02202a74fa253880c841531cd6faef6f8349adfaa884eabb9bc685d17739882067684cee04754c65c4008ec24c85f15b47291a170a7651773884ea620819da1197111d525e079859733b84214c0d23a74fb13bc1959cd1a400c8425388026f1d6d170a02b532cd741e2729d6f355c8f62c2e0200236e9038ec064225adc01328ec60ce46680899e78699044005030004676028e800d03289004ce1c55ef955834505a7609c46ac7581002a5126d9e1998790ae56f8d270309abb980ca5f8483d51b82499dc1bf5584298064225adc92aa75b7636e30047624da32184b85015b2c4ae502386b30415b8d6b07261332a0a008275a0d2384ca64b5bcd6fa008ec4a10da2e14056a64fb6eacdd81c405a7609c56f87983d587155b1bb84ef1629501a5360a80fe3b50bb5bce76da95b09f6a9d5a40d23894e29d3e802a51272340ba50250ac04a50001c82051d34844640819dcccf3c18ceaa80d8800aa74d08ce600682907624012856ae21293018e1ac93d790415cc8b107260280209d6c26aade1200224e672371b44a0627d6ae21293380e5022ee6ee12ec6a0214d300c732017988211f21ae47a653b01030220299dcc21d7aa0d03d4c0ed28293e288349a0ca7d80995e9401a5562bc04f37b494d8eedb14005552d1c0d24ef6fa85ac5e07975b6e6133a6a2dc1237eb11416c76fb11bbbfed01329894e29d3e8027135893a9b46015859382e8bb9e37373104175c0328e8081810ebccee61ea615068510693ec026ad4a00d71094a6be1da50528272811341970975325a0a00caac80c98826534e9f542d68cb8801388e40cbe2b0b2482c74c91401b57b695590535f408549a0cbfcc0992d050061932c805f1fbf44ef101b4cd867354836d1f3944badba796a4756f2f5d0348e9d3e85cbc4d5ac1eb4e212b94081329b8568003092c56910082c9e0925c485b0415c56b109aab7848dd45c46ee009ac19b49c308581890194cee131b042056e813416a6e7a80025d067536d1ebe29035341928b0d325a7609c280377d8caac80c98aa8388168eaf7ca9c16282d3a04e27573bc0cf2d478b822377004d5ba9c30859162674d81cf50980c9b4246ed5e67706fd56242d840ae224e8292e0f5a04625c42514a084005728113a7d129c42653152242e6411a223c2f90dfe2b7969d256eb170ad23ab797ae9d6dd8db8c01393093096893b998582402885143b4ba80349f6014112e15a28dae234434e931b71add6217324785f21bfc756e009c984984b152252a9c410f01228030e4e42737801c03a150842c8a378980c20c40a5049d10add62e15a34e9303b505cc91e17c86ff1d5b802726128130962a449dccc2c12014426f1301876975006853ac4fb0146d711a22437f69d2636e3004e56c7530944982a438081e04341acd43700395c012020081e04341acd4370994c5406,
  0x1308654700153fed703b5548713819d56f737bc55e0f12bb1e026da7f9d5df05ac80c841531cd6fa7769bbdbe9b3e425dcb91e82490ce1134480d33d2ee6f1a1745dce620819474047899cee240288ce02868c65c4008eb84be207a00c2e610ca8e002a7fdaea438aadee242d88d59b599abc1e5dca3c04ceaef6ed520c2b82d662b7981da9c0255d8fa7018728380c00019082a633bb4dd2dc77b7e32e24d9f1c65935b282252339dc4805119c050d184bb8011d2f88008f1d42e34f05ac802310870ae8ea66013bc5b1376456f3380c4449c051d02002642a37eaa0d26854c60b2319cee240288ce028688023b092f881dc06159c44e51120141c02119d8d0f232151cb5b843b9c65e0b344011d2f8a040d1048e5323b39a903622cbaa5ccd32519b340c7736eed13bdd50703d4ad5e0e9c0c9e026993d8248a75348980c2b77cc576b959130184f5b391ea032112d6e7769a9db2517a26cb753b5bf8550130859a303788023b082f8a040ee0082c98092bc1856d3a4c16b33819b8009377784ca60d23cd6fb0378b91ea008ec20be2b14081df496915e7033040066eef0691c5406059304e51830ac1c0282d64d0f2700966b7d81bc5c65e0b344011d84390be28103d743112733c9074e502002ddaa02c980d23c18562a034bd5d092a09ca24405994ec0e011255a22029a0d505acaeb0425c0394bee068a7442180180c841531cd6fa4754a85ad0378945e8008e97c50200b345e4690138eb40f28c185626034249a2b23c16a60c75b6848df82374d878099d60ae52fd487138198600755b64ded21730d5ec900153c04eff633b5861531cd6fa7769bbdbf03788023a5f288a040f45e941e2980ca75e89b2d858061931054c6008ec0cbe28103c412394c8ece6a40d8880aa973094ee66cd4c576b95936eec4c06426b64f5b391e4690103ca209228980c3d4a8acfa032112d6ea76cb8cbc1601864c41531c4ef13619ce6d535be8023b034e97c50207a1a9c02500391c46879099d76173d4264a76d2996eab2eaa054062202c4e7b27acc92ad4c06575820190896b723aa5d2dc9b0ce736a9adf5365b0b00c32620a98c011d81a70be5014081e20b22ab892ad9772975826ed513a7d3ac0a0c2b15019b5ad8292c4e45043b8a2c67f0a8064223aa6036989de053b268d2001378ec22045f10031de091ca6476731ea55481b11015381954b984a774c9eccd9a1301a62bb5cac8565326030240427ad9c82571979365b0b345c359820ae0e4c6ddd814010190896b753b64011d89422045f280a0400c043b96a4cc33884abac1484cae52fa7442180180c8415318023b027017ca02810059a2210b979398b71094a2c6709a9fc2a3480a06540794412451301853b289de2036968d226c339cbb856d15dcde342e8bb9c427531040ced099dc1cb5b0693406429adf48ea98cb88011d84990be54a338cbc9b2d85842555fa7316d1248a48c0a008249d1016c4dd85175c56f303b500c841531bbdbe0d26b7eaa213a985b4a80da95c8a76caee6f1a1745dce620819da133b811d531971002731d84990beee0185cc21951c0054ffb5d487157839e0269b3e1d604282bb68480800d56f6dd,
  0x1248a48c0a008349a097a396b6dfaa97ca8009747612667f5adfcfaa9330eb02004d225026f36cf0fd40389e421379a4040f288980c2b7b9458cfe7d40df075694d6fa008ec49c8de6817450087d8ce6f699cf32002a004d225027f378e8fa609481aa03f9457a980c8ed429d3e894e22a0309ca20e011a1e4e32f26cb6160195590193100c841531a7daaa56c0023b0372340ba287c304a40d501fca2bd4c065365b0b00caac80c98a042a7fbdd3ed52e2993a7d1501876a114ec94ae4109d4c41089de2036968900ca3a9b0cc08009cd244a7a03905a4f4889399e481391406420a98e6b7d06935cb5b00476126604bd14b53b59458c032112d6e008ec49fee46817456f7663694d53b59458cfe1540dea796a1801e5f2a406d313bc274fa009bc7620e4671705628120814c133bc18eba1aa3d8a2bd70095301971979365b0b00c32620a98e6b7d3cb51e2e00047621037233938611409040f512b8768e32c8e0126b650ed343d3a044a4a60d8900a282ba95c8213a9882065744605d179aad83cb956119a11b71aa5b46007975e2e7a83684955bdb76af1216c56f303b52ec7d38198180137a408cf20520340440321054c735be97ca80d26b7eaae5adccee0cf244449c008ec25a46604bd0ae21c98a4f89a68a679e3d7794ddced6f295b09f6a88cf2d01133c9000aa409a4662e85012f12b0800a9d4a894e80052278cc521e889debf4e064a8d14cf3c01024f268a43c0a3447153b5d5ec8fe153c04f0163bbd8800aa409d853771842c03800a8325c7fb1938192803533cf004093c9a2a1487814688ca636097ab9d0262202dd6dd24aa80132731848cd00ca6d2899e78e8123d4daa036a77299020633a8e4e40052279386629084ac38a9bbaaf073c04ceb026d092ab7b6ed5e242d8ade6076a8893a7033040066f4805925a022699040c00119d80a3a33b40c85499dc1bf55069361056679e04e6f1034632e277b7ceed323aa406420a98e6b7d00474be5412b9408e1ac84ca704158a80d07260a48c0a008275b13bc4d86739a483494dba838d6ad2113984c4c0634480ebb093d7804004c9a0071d998ac032112d6f35be91d52e96e465c42737b3cf020688023b082f95b122929024961065410566a2cc1eb4e212b85de74099e5e2e52b34c82bb1f01800051d1902003211dda7197118cea20688023b083317cac5935b29c42508949c35d14624124e880b6277baa0e2a6eeabc1cc2d40a98ddedf139bc467681daa2b799c0ce6f4868089a641030000a3a32040c675019099e78103466b7d72958011d841e4cc5f78f0c527c4caf534a328034300329b1c2e612ab16002a7809dff6b76d88c2d4abc1c0153813b8f2661308828ee1c556f75783c485a7809c46ad53b59d5a4dacd3f8685c2b4c576b95926cb64c06058064f5b064be153192d6e7769c56f33819cde90d01134c82060001474640818cea032133cf02068cd6fa008ec21ca662f95ad6fe1a548713819d56f737bc44aecdacd55e0f315d9e0264c061d4d24f5b3904ae17a02490ce1134480b91e811e3097734cf4673b8ace2e32c8900a6b6526cf82338044a4286880c844b5bcd6fa77698023a5f103440617,
  0x10492d76b381989ca5f820ac9c0c0c00e0f5a26ad42e5e019082a6325ade6b7d84bd0ead22e03cc2082f950011d719985014194cd792fc21381907ad1356ae20e8a429315791816451b36c10eb6e925544b5b8023a6630823247582c4ef1521c4d86757b6ce6d50268d56c65360bb84ea00d0f4e8ed61a7d802402943369b3e08ce01531cd6fa796a28daef17036c10213a9882065052e4291b7180c84008e998c2290a5e224839b0ceaf6d9cdaa04d129b041248500699c221e9d13ec06992848052866c19b24d9f0467014075c6b568900980c020009eb3038f9741e97ab96eab2eaa02a6325ade6b7d51b5c42751da694c1b52b90c4103282972148db8c064254b68011d331848a3619cdef139a4c4b5ad2038202ae50e80c8535bec25e91b71b6c10b90a0023ae233184501dbc44b253619d5edb39b5409a29f4b14d823804a83303d4aa7032993d9d4d2260326cb62b29858061202064be1531cd6fa796a36c103b4d29836a5721882065052e4291b7180c84a96d0023ae533184501d23830022a0302c982728c18560e01416b268793804a0084391c42804054329b4a2657a3a161431421c48a4a49d2e0419418019a8b2172f3884ae1ac824970415c1edf30194cd78e55b4bd5cb75597551212234c824e061101606001356447560147a0321054c64b5bc25e8495536c10008eae4cc610a2f09c0c993409ab223ab1700873d4096b700475b6663082054ff0e404c29b2d85806192fb91e4690140ed40f28ce06626034def02b23c4aec0c008242a5c040a428213a98820650500c841531cd6fb1b71c46ac0b2638eb50615c16a7097a0023adb5c198c208153fdef037ac4ef101b4b4480e5024d8660400274fa1329ce692253d01c822a033480ecf2409c8b35be884ea6208194151b7180c84008ec4170663097450090a92011766708a277868d226c339cdaa04d129b05401a699e87a744fb0048052866d367c119c02a639adf612f451b5c427531040ca0a8db8c064200475b6b83318452140f2de6abb1f4585c0600465d0051d00234b83280814753104040a6328ea6c3302002734903905a407728119e48040044a710994c1a471501806429adf62356059320c2b82d4e12f413874011d8d36d70662e0a011358b0b96c1e8cba1763e320400c00319d40a401015da02267920011a692e0cc28048080f0a873f2a2083f05277716ad2a1b7562c492aa03ea761407a40d9041520028d6caa3d7103141fa88225558bc156ed3dba9c004341ae975e42c5886a40039424040ed4ed6516345dcefe15188210130a6cb6651d130181601c0ed4040713d6c192fce066e4794def0690144aec213783ca2092280c84153192d6f35be9d6040b2638eb50615c16a7097a0023adb331704e1d288980c0e010acfa687927032995eb8cbc9b2d941ec1601d560c19311d827027e9d604dac24b9fcf1703adba796a1801e5d7dc4c9f072634492292302802097a396b6dfaa8349a1531cd6fa5f2a0023b09333d1e4e3181a405380c145800f28887129e678980cd33d0f4e82b388919ca7728147a64c3ae03d215caed66b7c6938184d5dcc064032112d6f33b8125551b719801e5d7dc4c9ed1,
  0x1beb4480040001c76660400c8400ab4753414adb91f708bb0248a26030acfa9c3fa858252069558af0138ed42ed6f295b09f6abbec65c07d5070616a54ed651631e1fafe7d37f2075813683b35be97ca8253bb4480040001c76660400c8400ab4762502140770eb7c6c84cb2fc20600707ad1356a172f3883aeb6e925546007974d2153197ca91b7499474040001c76660400c8400ab47625026d0a03abb98154980c84d6c9eb6723ec124513018567d4e1fd42c129034aac57809ddf63aa0e2a76b28b19d3517f3e9b8241da85bf9076b79cedb52b613ed53ab4896b79adf44a77689000800038eccc080190801568ec4a04da2e8a0d25598aedd35126031b82484d6c9eb66fe41c8f873b6cead22e03cc21d6d9a627787197a6c330b00e736a0c9882a6325ade6b7d2f951a240020000e3b3302006421485001568ec0d3431188243a74c93c5c0eb6e9e5a84955002ad1d89389b4610ebc9cb5b3480a1176079441245130185669719782c030c9882a6389de26c339cdaa6b7d0047606db4d0a0d3627609ea4cc77b11e2e03cb50a40d3003ca2bd2ebe13019728113a7d0994cbe54689000800038eccc0801908aac889de26c339cdaa6b7d0047606db4d0ac5069048ed2e3d4aa80349c0ca7d80995e941ed55831d827027e9d604da0ebc5c0eb6ea8dae796a12554600797428dfac4505b13bc4449d36198200239394e6920d250800ad2cb88ce00b2300c8535be97ca8253b9981000ab47534290a07976b35be349c0c26aee603297e120f5499dc1b824846b496b75c8f40800038eccc0801909bf588a0b6224e0047624ea6d120121d1c54ed755b1bf854ee13c0d90f1629501a53609457aa00d26032a34c2752a3c048ed42ed6f295b09f6ab4480040001c7639390800a253bc06d33619ce692d2cb80c8466044d6fa00ab475345d1105177302a93018e9a893d6cdc123904adfc8386bb572b8275adb0ec4c6c3d0e38cb26b6526cf82338044a4280a3b5bce76da95b09f6a9d5a45c0798411097a00c84153192d6e5f2a0023a6604310a4d17709e076d78d90015776279343c0a15d9c6408094f4633ab484420d9346913619ce6f20d2833c911416822ed11ab00c8535bec25e9131b0f4382338295b09f6aa6cf8280a1701e610417ca8008eb6ccc1d60a80345277a8d300052278cc3d1107054ff0e404c29b2d85806192f88712e40a825e303b534e933819d56f737bc448af0615c16a6da0eb8c281531cd6fb097a1701e610417ca8008e9985014153fdef037c3940901b4b46901329cd8662a034e6f22722c505a08bb4d6fb097a1701e610417ca911ab3683a008ec48cc282bbb8a4d1aac1a076d3b04ead903cc11bc246ed45d055898d87a954e065327b1301a62bb4d96c5653260302c03090109eb60c97dc815048742a6325ade12f43ab493ed573b6ddade2e03cc2082f951c61400475b466140746533b0cbf32ea13002610874399b4556894ddd03b54e06755bdcdef01531cd6fa9f6abb5bc008ec4d345d1e0d9e303b534e933819d56f737bc44b5a1531cd6fb097a1701e610417ca8008eb68cc090e905a46703000a2c602901fcfa683edbf043c04e27573bc0db86d,
  0x19b699dc2781b21e2c5809842c030c9940121883b0aa140e840ce363185046541e8c4aac88169a6f78896b4101d3cc11bc244fb554ad83290a2ee184dc1bb5174099d76173b6c4e5107008d0f24d96c2c030a975c02571ad43265900be3eb88e820013372368ba4d0a06532934e9f47009150187673149c0009a1e09846540f2ee6eb71e4685c0200465d0051d2e56407224805f1f5c47410008b1949a42048ed343939298362002aa5cc253b80148671e0886c7a12015a414109d4063900485b4783197444140a034a6c128af5401a4c06546984ea54009e4d1507a310694d82515ea8034980ca8d309d4a8f0123b4d0e4e4a60d8800aa973094ee660815590657440b4d18174de911b9bb4044ba0f33c7eb71e18c72020a08ce0d3250a02a0c00a7daaa56c45dc2b95926cb61601854ba1932c805f1f5c02c990615c16b2e012b8d6b1d0400210e46d1e0ba4d04076f13619c4b2535a3d5caece110f438d12019f2e04001d5a49f6aa95b0ed6f01c8939bfa6cb61601864ca0090b69a4782e88828020a40db89f3b04dcedb3ab48b80f30821b756880b62b7c3cc1eac1d898d81a47150184e3181989ca5f0c00c527c0b96d34142f95096b70a98c011d045c264328405662bb71ad4980897e11d6dd7297db7568393014010493a202d8adf2ac1d8198830030b96c2a63898d81a47150184e31149f1341400474c208c6adb0f1b7499474040001c76660400c852132925552fc23adbadbab41c980a008249d1016c56f9560ec0cc4180185cb61531c4c6c0d238a80c27188a4f89a0a0023a612602044d3a4b3c9138198200337bc02c9f35beb4480040001c76660400c840d238a80c27188a4f89a0a0023b131b03cc2aa2e9b49132820ae124d06005bb570593e24315b61d778683d689ab5709a9c4f2348081e5104914be548dba4ca3a020000e3b3302006427297e42650c00c2e5b4d0502a63004744e31c6cbeca49551d02660079de065d7db7048dfaac2062dbab4405b15be1e60f560e97ca8b91eb4480293e40cc40922c1eb4b6c39356ae2791a4040f28b94bf1b7499474040001c76660400c85213286006172da682815318023b12138c6a4ea13379f6e76dba6c05c07cc06461554bedc4899410565f2a34480293e0248ae13541eb4bbc32db0f1b7499474040001c76660400c852132ccd784e061356ae2791a4040f28b94be180185cb69a0a054c64b5b8023b128409c624a6965c1801119c01646140185669138d8124e880b626318adf2ac1401908cc08004753414659801e5d529457a980cb94089d3e84ca64b5b97ca8651d34480040001c76660400c84dbab54ef51016c4c6315be55828008ea6856696b9801ea20d175bca160bb0ae5268a7d2c38048f52a3b39a70322202a64f62137854c65f2a094ee660440edb560a0023a9a138d982a00d149a2a36ba7d2c60078e0125d1b0f52a9c0ca64f626030ac8e0c00824903b398a4e0ce1108b2ed3a4ce06737bc02c9e1531cd6fa5f2a34480040001c76660400c8503b6d5828008ec4d34313da60322603274b82b23860060c0085cc2092440054ce113fed6d3a4d48713819d56f737bc02c9f120ec0c62290a054c735,
  0x15c38d6a9f6aa95b0ed6f45dc31d04000ba4d0a168281d4c064a8314ea54783633040c6694d9f046700591850064fb554ad876b780e44900be3eb83290a2ee11398d9e488893810148e820005d268a9345a0a07530192a0c53a951e0d8cc10319a5367c119c0164614018569a88ddd9f479a0ce6e144fb554ad876b780e449cdfe402f8fae0ca428bb844e638e820005d268202854110d87a314d96ccc102a8742c03318e42a5d01285c0258993da2497281014010994c1a474fb554ad876b79c6b50c994ca428bb844e6388dde68339b852737f900be3eb88e820005d268ac109a099e60e7781d5870dc2c556c753bd36eacee13c403af162950623c048ed34a60daa5cc660818c7202508e526980ca6cb61601854bae012ccee0e5ada74fb08158a80d07260a48c0a008354513bc34690756927daaa56c39db6ed6f38d6a1932c805f1f5c194851770c16dd2e0a09cc71d040026e5d2682028312a874780988de876a1a92953ed552b61dade25aea5c14129c4729328af530194d96c2c030a975c02571ad43265900be3eb84e9f63a0800449c8d02e9345602509ac7a743cc1048056f091bb54109e1367c119c1b776830ad9c221401a2a5084935a64a1591e737f900be3eb882dba5c141398da34889de23a08004dcba4d06821441f4d96ca80d0b00ca2c60a981fc2a29bbaab0681db4ec13ab640f3046f091b77689de203699b0ce6b47699299ca006005bb54059305653830ac240484d6dc8f234808426f0794412453ab493ed576b79c6b50391032659cdfe402f8fae0ca428bb860b6e970523a08001749a2731d61bc248a0b5b68f8993e0e4c05282237767d1e68339ba74426f04915fe60130182803149f02e5b4d18c565309011c8146ed45d02675d8664323ab49cedb98aec0e440c996737f900be3eb83290a2ee18e820012e2e9342805129dc467933041a022319a5a64a0600400ce320a8400a0401941906f092af6d6da06042a89de20369004de5cfe75370e8084e8899e7869928400506004467005918124e68d205006880766da6139ec2a5a81b2130192a0c53a95129d078634fb55dade900be3eb81594c240472052643298aee3a08004b9345d2698c20671b18cd2233fb3e8f3419cdef00b27c48d715ac1e608de1236cc6a56c01c8939bfc805f1f5c194851770b76a2e8133aec2e76d8aca612023902932194c5771d040025c9a2e93478631134c940c008248a262a344f200672687823051fc5501b4bfcc13619850af03b6cd6ef56c94405a756927daaed6f00271148936934782e8f0d601069281245690884c54689e4443633040c66967d1e68339b98c164c8323c0138973a9b6a44d190782a0318c0c27228a764080083494d211344800400084ea031c8019c63150280c690818cea671b08364232a0a00c0d2809c8b14168210313bc3469111ab0026f2e7536d489a320f05463bc4d86712bb4d68e092433844d33d34480240281000213a80c72620819c6c232a0f462550ec46acda0a26cb6160189ca2152e83804e0129a1e49f6aa95b0ed6f38d6a0722064cb39bfc805f1f5c194851770c26e11d0400266e42e934297cab0e2282da9dae2778aad8dfc2a,
  0x11f4249a0c00824dc3d0e1d5a49f6aa95b0ed6f02c8c233826cf8e32c9ad941129000cc5d150a438246ed45bf0474154f06b98abe737f2302e406624ab5749a9adddb776880b6263e250309eb622aa1cedb8bb849a146992a124d8a94018010039534662e8f0540a040f8c81601c785e1530486fefe11ce066dc2c4de913358340444805b3cf047560801cb80f41f9605e011550756939db6192fadd62e15a128184f5b134291d0400268e56d34974662ea69604805cc9e6475641056b80f41f96bb1f4def0ddab91550e76d93428b758b85680089c20cc5d258a8143e34b3e8e62084d06665744e6ff1817480cd1b9b81c7d177093428009b2eccc5d150287ce832042302e319a63737038f975cb70ad20c2b25032135b27ad9c8568893a0a4b679208aa88bb849a14059187a1c119c13ed552b6000662e8a85209375e670338a0b66b6889dedfca3aa3b9dec42934606620c00e6f7e0b9923c2fab95e42630a975c0254fb55dade26851367c71964d6ca0894a3a0800441c85d1e0a4ac586e88e66b07fb18900b2819c8eac6d882701804f15a66e5c0780bc05da704256338460f5a710965eba70ad16eb1250309e6c29af8527c0b96d349a728113a7d0994c1a4722aa0ead24fb554ad873b6c9a148e82000602e8ac4c114e44c9f341982803374e82496dda8c1056db47ba04d09b83aec332193fcc13157850c739bf9181720331255a45541d5a4e76dc5dc24d0a0348ee50204ca6009741976663017456164e272264f9a0cc14019ba74124b6ed46082b6da3dd02684dc1d761990ca62af2302c92ad7f981741e0a18e737f5ccda402f8c0ba3e118dba552e622aa0ead273b6e2ee1268501a475bac65eba83d69c42570ad1ca040994e3a080019cc05d258ac2c11729906ea60d80800a97301c76663601780bb59a95b11770934291d04001385d2913c500c36315e0272a035df6328b1aa86c7f08db8586dd5a202d8993e0e4c8ade414019c06013c510958ead24fb554ad873b6ddade99af00bc05dacc9a148e820009c33174a44f14030d8f169904ce3b0300006375dacc9c0c2584410a188a7eab637709ccae578b154c1b2a0c5529b0290c789a8198830039bdf82e648f0be426328af42a5a4c0653ed552b61dade8bb849a144e9f5ca040994e3a0800268ba2b132685d199b46dd2b80f19820b71e18c72008b2e8c8031bb28d43708845c2b40994c011f54174962b08a01c425109f9c2b4250309eb35d07973368c0ba36e9330416e3c318e4040003f0673798a0b6264f6892414018bb849a140691dca040994c0a438f0be3a0800482210232174a02b0428568e0129293ee333b74d8d3a4c4c9f38198280335bbb6eac09271d5a4e76d8348ee50204ca600aa4da225d280ad3e01049381649880b5a0228ade5a7499c0ce277b9ada2a8ee7f28d9e7810015dec411952ae572973d3ed576b781a47129c66f7e8198830030b9923c2f9098dca040994c9a140a96930194e9f63a0800268ba3c15899342570ad1c65e250302c0327ae4326500485c84c0a18c20633a99c6c200288ca83d18a6cb6550e85806152eb804ae502094e213298a9351127020282731994841932c805f1f,
  0x189388ea5026020da00038ec063f330399c2272055a27971d684405836284b8010e24527c4d0653a21289ae076d6992aac3806006ab7b0593e246d84d55bc24a9c15b7023a15542d677b7cbc0f2e8440a430b9923c2f8e82001206e260c04c041542a293e3956c9a0c938189d1092c50e318144d703b54e06735bbc405aef6f9781e5d0885cc937bf54e0b09aac56b0de1236e04742a8023f126e260c04c041b47155b655ec900153c04eff633b58600a9409dc5135834a2c029af93c1a4d06546984ea5478662a961c4555b8f04a7a01001a5c803f05a2491491a683305006737972d6c1a4d8a0b61176898fa23566d091bf043c04ceed350b594ed977b7cbc0f2e8440a430b9926f7e8e820011f6e260e86026020aa991c025481b1d9cd52e611014cc2010ebe3a080038db6a64c0f050240219ac552d1bb04f03643c58a009ac49dc552c06043af33b987a98541a1441a50b5801384f260be3a14010ae1810ebccee61ea615068510693ec028034aac57809ddb6229af87694a968d34a38198942d677b7dff680055a713589260be280c810ac1810ebccee61ea615068510693ec028034aac57809ddb62a968ca6be1da5206624d3243003139442a5d07009c025343c942d677b7c0a430b991ff689a0ce73798a0b66f7e8e820011f89441c8e25b260be282acac30034d9f02a5d14055c1cb72ad976ad27030900b25ae88aae71d6a5dca7fdae0dc284936a43806006ab7b0593c8ea9abc1e235699d85d42673d41b4246fc10f0133bb4dd2dc2f03cba110044db874301302c081f0ae1370829b664586e88dfec66d880a08083d69c4f29c061ca0e0290d76668f0be423733870d2024c9ec426f079441245130449a148bb85dade73b6cead222aa23a0800180ba111b8880a0a00894f40d2534844cfa3cd067371f376a2e8133aec332194c55e4605c6e6e4956aeb80d1204bd74b758810304a064e6fe4f5cc74100090bb1cc983a1989844100206f479a0cd9c229b8fa737f90221a64a0600416376ed45d02675d86643297ae96eb198abc940c2302c9eb324ab5741c689e4ca761101636e9129dc0e3b22aa0ead273b6ddade2685000983397440080e074a6eeaac1a076d3b04ead903cc11bc240a981b6817f2762778004de5d21763a9b8983a0207c9d7f9826c330a076737f900dca6ee9addeab0681db6202d3b04ead908ad60f3046f091b68f8993e0e4c004ba34ec753716c983a130460b040dc6739a4cdefcd2444785f1d0400269208d2d898231bafca80d4e064a2c64d96dfc9d0b00e6da60c994012e90c09d4dc4c1d0a4140407400031b817811770934291d0400174642e81838375dacc0400270300a43259fa3c2f90876224e04006734906929a43e0a96a06c84c064cae52a0c53a955306c40051e0d952e6129dc0e3b33071367c119c016461401856114fb554ad876b7a2ee1268523a0800180ba2608a082e6470ad23c2f2503243a627ace6f485d0dda0220165e2ee1268519e78100144a7732b954c1b54b9a06c82a0c53ed50a96930194ea547836119c14ad84d9f23a0800348ce5d148fb20de1244ef6ddaa550710615d5caf53bd36ead05ac854bb102b3804ae5,
  0x111b94dc53639d60b0015548d7032acd06739bcb7eb11416814862722c149711272657aff630f530a20d27d80a16b55ec8f013bb586501f0206937bf05cc91e17bbdbe5e07974231d04002411230130aa66129c5b42415019ba231494820ca351654ed94caf47a98510693ec050b5800e36f17ca2260208f2cddaa2dd6306159281909ad93d6c0082394e85f261b962b6899281909ad93d6ce412b8cb26b65044a40b23384ba2803050062b49064c4a76c89c8b11273b5863d4c15584a20d27d80501f0206937bf05cc91e17a85ac5e07974231d040027120819809855cb1d604ddaa2dd62dad6c18564a06426b64f5b3904ae32c9ad9411290a00ce12e8ad241401c08541951c058e9b5f55ef85206c505a552c44c7cffb44d067392abbdbe2722c1497112747410009b17ca04c0b0247cba97728940c84d6c9eb672095c65935b2822527097450063ae38280315a4aaf6d0c98a043e6ed5e72558e820011388410be50260982c3e298a80c12020a504e412b85684a0613d7932194c6dee3ad418572fccc26aade1236e0474099e60f561c54ec4ec1f274427769ba5b8ef6fb76af55bd80227048117ca04c130587c5315018240414a09c82570ad0940c27af2643298dbdc75a830ae5f9984d55bc246dc08e8133cc1eac38a9d89d83eaadedbb57890b53a218ade6076a3bb4dd2dc77b7c013988410be50260982c55069558a53773c04e00aa409dcec280f86a28c636ead1016c4eaf07aa3707c750bb804ae318456f33819cd4aae52fa74b818019457a273d854b4981a1742217324defd1e17c7410009018098081a55a202d6d092263e6fc10f0133bb4cbc0f2e84401146e1d0c04c0b0207d9c98dbc063c830ad73a85b27a0b5970209367c119c0500684935a64a1591db70206004e83e6ed5c164f89160a80d29b1e002a88dddff6877b7cbc0f2e8466f7e4e97206620c00c2e648e82001358f980a04c130501055048e5323b39a90362202aa5cc253b9983021d78f52b3918270dc51118a4a410651a8b2e21a370aaa76c9781e5d08814871e17c74100090260c04c040d00a253b88ce6660c0e8af39118875e3d4c288349f60285acef6f801ba982f944500411c16a46b3a08e076a7fb18013977374a2231a4e066e412cd6eee12ec405a1401c54a01951830029b3e02c8c284055ec8f013bfd8ced61940fcef6f9781e5d0885cc937bf4785f13abb70ab1d0400240e24c18098081a0ce6a569cbac30036fd541a4d0a976101570095ca8010ebc0a430b9926f7e1ea61441a4fb0142d6abd91e02776b0ddedf2f03cba110047e24e24c180a24c1402100731d20c440597ae952e6129dc940c330389eb60055a24e52e14498200401100091ca6476735206c440554b984a7a33061a5c810ebda2491491814cd820ae135b88dddc8259a0cdc25d9cda8280381084aabf1ea54325c4e1baaf073c04cea6d3bb4d4ed92f03cba110290c2e649bdfa3c2f83d5227576e1563a0800481c4983014098083f0b623568ade5b58c9c0ce6a582a034a6be149f1341977b7cbc0f2e8466f7e8f0be0f5489d5db8558e82001204e260c05026020dc51070084da4343c9c02572ad89c0c258a0011f,
  0x10a97496b482d65c02572955c6b52608e3a08002d8c00a1365ccd9a119c1a64a018fc5015060059c580493972b271ad662bb9cdfe402f8fae098237295613706dd41cc2675d85d2dc2f03cba118e82001338898014560185cb6153026832fe1f2752a993d8f01226030e5323b398a4e0a40d88b2ea97319b34d325084f0031f83002ce2c0249d102ab6ea0e6133aec332194be38b72b0aca61202426b64754a9db2e96e1781e5d08ae565315d864ca4f5cce6ff2017c7d704c11c7410007298014552ab748509adadcac0088394c00a2ade26c33895da6b4704921b59a671a4cee9310d2342e8bcd4063c8cb88bc0f2e84572b298aec0e449cdfe402f8fae0982384d6c5653090123a08003956e60051587c3c04884de09228ed2826030e7029a0c8a5049d1085cc30015384ba992d3fed014d34d06737bc144d71216c0edb15ac55b1d5382b784874cb36ea0e6133aec332194be384754a85ace96e3bdbe5e0797423315d93d7339bfc805f1f5c1304709ad8aca61202474100088395b8b630154020d28024971416c105713abc1ea80088421ba0a21040cee93290a342e8cb88bc0f2e844982300458c4601a658eb8e6ed5e2468abdb6042a809842c824ea5478577fda268339b99a2258679e04055119c01646140184e561594c240484d6dc83470ad16eb125032737f27ae640238cb88bc0f2e84400602608e04743736b5b0525820020d284505b09ad80225107297c980a3431e002a29036076d28b0eac577644caabf4e065325a0a6a54ed95bac4940c27ae6135b4d9f222587fda268339b9999e781015446708cb881646140184e561594c2404720d0bc0f2e846737f9008c0060260f0af023a1b9b5ad8292c100106929a42289de1a34884d6c013772b38be4c0519844d1a434c9536198300335bb8249c009c4459c0a2c639bb543a1ba0c2b82b354ed984d6c1646140184e561594c2404720d240232f03cba110055a20602a13078573b8900a662a80271182608840550185cb6153026832fe1f2752a3c048e5323b39a90362202aa5cc253b998aa993d884de0922a9db31971064cb39bf8aca6120239068009097c98272b02472991d9cd481b1101552e6129dccc551e8f8426f049144c06158d0525208328d4590b979fe604c969c4250a18d4ed98cb8a737f70ad0940c27ae401217217c98341745dcf1b9b98820bae019474040c47410009c460cc4c101549e0a50448b0cfa3cd06737b4c005503641501a516014d7c653b278349a0c8880aa34c2752a253a285acef6f81c8939bf80242fe4c17c7a2a100207c4f8916014012a034123e28b013c1a51a6078349a0ce6f6929afa002a4d06606924e9f41a4750b59dedf8e82001387f260be4c158a02c3473c585c620846e6e67732eb80a834010ae653b27d2c22028e01221d7c65c425388ed289a0ca74fb1d0400270982f930782b140d1d80d23ce0ae21d78a80c3b4a0a4f89a5186006152eb804ae311b7e08e5371e02675c7376af122ad5ec83d4c3c04ea20d3fd8ced61a7d80995e9407d11274149627228206937bf05cc80521c785e7769a85acef6f9781e5d08c7410009018098233e0a0ac9a6886006152eb804ae3,
  0x1060059ca0059320c2b82dba5c560b998a6c1500693e961c026135b1d9ccca76038edfe600a15cba1c4c9ec12451301852701594c24048e820f21b5188c01387299c782310199065006d5eda55644085513bc406d33619cd68ece5002cac3b39994ecd13c8248a26030a4e0a913002712e7f170a42a118802c062b20ca00dabdb4aac8810aa03699b0ce6a568993d5226004e25cfe68170a43a0b02c10565c131111e17c86fed3a4c6cab1d0400272b6119a01a555f945069c4855ef80d254505ad211446eecfa3c4c9edb47c1c98a9131801eeb1a0026b2e68170a43a0b02c105619cd6ef37b4c405b0015456f903b6d590739a4c4c9ed211028fecf1fcbcd050069557e9c0cb44f20922a64f626030a4e02b2984808ff30050ae5360a80349f4b0e0123b39aa44ca311801ca9a2e0f046061f8aa036981db66c33ab15a737f900be3e43020026b47018fe3a08004b9fccf4d170a23c118200c3fc955edadbbb4085513bc406d275d74d86735a3ce6fece3fc805e0b2647d7106159301905b712d744f5b426b609229401a555fa7032993d8980c29380aca6120214d82a00d27d2c38048ece6790dc7410a3118025efe72a687823345e2242d9b0ce2a509ad1e237a060059c7fa90e0164caad8e0c2b7709e0b6e76b0e5c5628036af6d9cda8aabf810a9381980985365b29b05401a4fa5870091d9cde23e5188c01087f260b83c1185c1066bc4485b3619c54a135a383002ce3f82c990615c16dd2e2b446f5521c556c6ee13bb58757b69401b026894d82a00d27d2c3804ce6fe555f8f52b2017a70331f3226cb61601864bf09ad8ece60922a64f626030a4e02b2984808f11f28c471d04001ca5c11850af47671fe68330593e6e9d8920c76737fb19bb033b04ceb05a90e2ab637709ddac3758d152263c86de23e0055a712e4d170a23c11820ace33003c011b2ab80c00f003c47cdd3003c00eb1a368c00f002a44cd73003c00a311b50c00f001e436aa3003c00490883cba11001801e030b96c2a604d065fc3e4ea5478091ca6476735206c440554b984a7733155327b109bc4c061594c24047205413ad6da3e137075d86643297c716e348993e0e4c14918142627ae43265900be62bb8fae1c6b52608d4ed923aa4bc0f8e82000602e03c7464080101c6373c585d1b9bae83cb959465c421378980c2b2984808e40a8275adb47baec3072644c9ee35ac26e132194be38b71a11d525e07974224f5cc805f1f5c4c5764c118a48c0a13474100033180aa05129c4465415019365b139442c03070082a5d343c9c02572d6e102b1ea6e0b6e5406e5c3252b90427599ac0c4342402e2f3522aac8ea953b64bc0f2e845c6b598aec3265900be3eb82608c52468393014268e82000b7300d2ed13bc369ff3619c249b35a3824900cd9338d228030ace2240288ca83d4daa036a572084ea6774b4480621a4685c040045e6a031e2d84c9b2d89ca216018380505ac854ba68793804ae52aa9db319711781e5d08ae564e35a81c881932ce6ff2017c7d704c11c741000300284d78890b66c8e8895a2b586f090e9966ed51b750830adcc2684dc1d7619929c8ea974b70bc0f2e8449eb9900be3eb8,
  0x12eb49b7020593e25a3a9c1552263003dca04004e26b023a9401c3b03280564733060cb8306004426f049144c1d0290e3c2f90e999f479bda4164f84d55bc246ed5e25a3a9c15b7024e8842e61800a9ff68149f1340e5489a3a08004e26b023a940281d03b4c82671d81800080080c780d23ad91cb9d28a80ce00b446ee1730cded2db8146cab1d040026b0880a70ea5014098280a02077820600344f2031e0881cb6473802c0521c785f21d309cf6152d2603311bbcded309aab7848ddabc4b475382b6e049d1085cc300153fed11d04002713581268ea500711c18901501a0f5a14a09c4253003dca04004d5c0da4e0982c1620b4b3806004c6de031e41856b6472e74b05ac975a4db8147410009b44210e14d1d4a02611050080ebe55b1d14169d02713bd9de0cdd215502d112c4e4240b230a00ccf3c09cde20070aca61202426b64f5b1e4360072810349f602852e50108e9149c0cb84ba992d050061730c0054ffb44d067370e40c2c192fa6cf9112c4e4244f5b33cf00b230a00c27378801c2b2984808a311802a8e50b0e2af7ca9dae282d7f0aa277880da401549bc42041c048ed2e3d18a80349f60141ec55640e4e49b3e0a00c27378801c2b2984808a311bc47c00aa40dca1644928184d5c4785f21bf9801f1d04002724e0916c2c034d048a2c60a980164c7f0aa0d8481db65c1dab648ea282603096162e8dd32936ddd8700989de2036929b0476979b0cd41989cdfe6b47049200639900bd9c22310423e4368901723d328e8080e699e8ce771e9d0480511870325f27ada135b758d0f21b3003e3a0800394400e1f944502b298480809244d68ece1134480040719ceed33d0900a230e001ca75100a1f214b300268e53a94054081feb853ab2603096164ca4c70091da5db77689de26c339cdfe135b29b054198018e4c410328e9723d1e9d26b47049219c2268901a67a900be3e4302038ce7712014461c27ada3a083003c00e53a94440280b14050740ecbd7513bc4d86739bf80269216d260a44b04058c0140ebf93b03b6b760756c91d82713bc3ac68790d8026f2e90b693074290203a3726851dade73b6cead222aa001214c198ba20040dc6eed6f39db67569115505c1f934cd2017c7c86040719c38993d8248a26030a4e02b29848091d04001ca2310070ac535f05cb6ff302687e142b8aca6120201c8939bfc805f1f218101c670e4bd744a06134cc4f5b47410007297046201feb8e99228036af6d2ab21b776810aa277880da66c339ad1d9ca0059320c2b82dba5c5629af82e5b4d0fdfe600a15cba1484d6cca76049144c06149c05653090100e449cdfe402f8f90c080e338723a083c86c00e52688c40664a8f07e9c0ca64f626030a4e02b29848080072a68b823030fc00052180c791e17ad8d121bfce038071dc7410007299c46200e6b8e99228036af6d2ab21b776810aa277880da66c339ad1d9ca0059320c2b260320b6e25aea5c5629af82e5b4d0653a951e1989eb684d6cca76038edfe600a15cba1c4c9ec12451301852701594c24048e820f21b004e1ca67118803884aa0e0e99228036a77aabdb4aac8880b5b776810aa277880da66c338a9426b47,
  0x1028875e3d4a8acfa9c484bebedba8175b6e66811d58b80f2dc78020001781335e2ed66992d1381814019356a172f3884ae10c12d0b1327c1c98292302802253d034940720b482cffb4064c539b555edb020728c466007c7410e5020026a080b418ec13aa3d8eb6528af65c324c06662bb5cac93a7d2618c5406900bc4e5199dc23e644d96c1c02840ac2c03341aa0b590a97432621491a0e4c3c86de23e8d955ca048e82001037082c30a0109c8cae51c0254ccf1da5c7a31500680e444fb02402f283da3e644d96eab7b0b00e242d0a9762a501591dc018060066f4805925a02267d1e23770c988aac881038c00f5188e3a08788f80135690202c7c4d4545006849347a74159c418011201446790592442750481da02231040ce3b69904ca0a03000063c5b07972ac23341ce0b99af176b3270309ab80290c4e518f0bd3a5c0700a43a60c00cd06a82d6496b40a975c0166ec0cec133a83a6f690b986002a67d1dff6888dde3a088d954c00f72810f21b004d6040e0388cf2d01100c7800693396e9c0481c5707b7c26ab3019378492fafb6ea00099411cedc05af4a19b4c065367c31040500732ba172ac8c0b88c0b8bcd48aab33e5cc00f8d9549211003496e9c11024040703b4c82671d81800031e2d83cb9560178046682ed66e7a813818da0b4cee04b48a74fb08158a80d052589c8a080e8a4a410651a8b307ad1356ae21285cc300153fed11b2ac74106007b9408009ac09c0161e2d83c02002e55805e011816bb599155c4e064b9024b42b684957be37eb11416c4c9e0a00834940720b483111bbcded300153fed0dd819d82675071356ae212c74104908bac686007b9408790d8026b02700203a8c01234ce77120144679059240a4010e25a02267d1dff6888ddc525208328d459710963a087281001369ab81a4080c21c5647280c018010492e082b83d696f3271095c25d0a0609ab85dace3c2f2704a437f9c03a13556f091bb570593e25a3a9c15b7022eb4a002a7fda0c00f24845ca048e8200135811d41c3c5b238059770058cc1813914101d4e970300388ddc2e619bda5b702119e5a02269d259f478e82001399ac2202750a0283087280c16f3271095c21d1591c18012eb49a7495dacc9c1226ae23c2f90dfcc00f24845ca048e82001399b442109c3a888280a040757a50ce260329b3e0a02b31b7b8eb4031e41856b6472e75105ac975a4db81394091d040026d1084385a49c3a88828080eaf4a19c4c065367c1401c063c98dbd6c8e5cea20c2b7005a0a4b1391623779bda4bad26dc084679680899f474e97030030b98636558e820013584405a47533050121803b4c82671d8202a06000a4f80521a6832e3ad4785e9d2e00c790615c874c1801ad91cb9d4416b2152eb80303b4ba80349f602657a500733e8f11bb85cc337b4c0054ffb402c9f09aab7848ddabc4b475382b6e051b2ab94091d0428c46009c4d60475070eccc18032800a40328a5a02210a29a64a1591c18010492e082b83d69c42554899ca04004e210e0670e82c0a0c112418a03281a64a1591ccb8306240426f049160f5a26ad44c1671095c25d0a074527c4d0393a2167d1c2e61800a9ff68,
  0x18e82000e32501440671db6b0806004bb1a031e2d80a21c4b4e933819cdefd1e1781780292948572bb59841944e061a8b307ad1356ae2018ed2ea00d27d811d043ac6849088240f350728c460028928067712014cc2c119a270339bdfa3c2f3003e6a0e8e82001205b130742002a5478d14e065367c1401a076a1591e7033060066f780593e2403139441c020a974d0f27009532bd29b05401a4fb026a0e0481dca045188c00e22880c9b08bb03002dac902c3157b6c08550130858061932c805f1f0bbfd8c152eb804a09039d412790dc7410e50200224e22880c2a293e426aa9a0cb7b989d2e4e0661801cdefc17322657aff63054bae0128240ee5021d41335070023f12711442f063b04c015509c0cec13003742c133c86cea09001d8276d810aaac3880da6ab639b0cddc279c825fec676b0ca016a9c166a0e788f8007504895c6867085e3a089a838120772810007528058f89a0c8a02a9d2e38eb41801c1b08152ecbb1ae0992d82c995eaed664e0905cc84d5c4785f21bfc26aade1237412db810240ee5023ac684908c7410009c9d4a20902894e221c48a90e29d608cd0d3a4935711e17c86fe09039801f1d0400272b63a9442c05129c443891521c53ac2802446685be365f8489d5e0f546dc09a74926ae23c2f90dfc12073003c9211758d23a08004e5ba75049b5c68626ae012079a83a3a080047e2475280245b15bcc4eaf3819b701737bf399a11e17ccd79215c938184d5911d58b80392c3b1127414962722cd41c6007c7410000481c6533b84becb08159d02707aa1de06dc04c4ef1315dcd8664c064e4244f03c14964b0e89c8b1b2a9e4373507001700903c1aa8093b04e04fd3ae39b424258744e456fd62af7c8a0b6224e3c86e6a0e00449b8090481d3a5c699043003030002e640290c063c8f0bd6c1e90ae576b3679202a5d70095c6168e821ca04002e09e0903e356c1e97e1176b36d8589c0c83d689ab5258744e4524845d6340038d70090b328225235164500671094569170ad1ca043003c004b1307620e12e884ea140198820192e19f2e65052700e031e2d83c173208cf205202ed671e17b40444e09486fed3a4ce0660b27cdc39127ec0c13558312d747609cb91e758133c91112737eab0815c14971d0446cab35071e436eb1a0020cdb5c0242c72100147009119507a314d96c2c030a975c02571ad4980c27ae44a7a1da5e402f69089401a8fdf9a3484fb026c33283da736a2ab203262139159e48728123a085188e6a0e788f801548192812091b19820a54c995ca380498cd2a66788ca83b4b8acfa3d18a80349c0ca7d80995e941ed551301c892017c7cc89b2d858060b0c054bae012b8c3a27228202c5564064c5020733e8e6007a8c46f11f47410e5020026a0e194becb33b841ea908d6b731cdb811d02713bd9de0d11bbd5eda080b2e565315d930c72017c7cc81601864c50207054bae012b8c3b1b2a9e436e5024741000aacd44c4103001a407018f16c1e5cab00bc02334176b37382c9c0c6ea2c96914e9f454061494a67700832a102b351660f5a26ad42e5e67d1c4e458292c10168e820c00f004d5c61d0d27d2ca1608e012522b0ece622,
  0x131b94084d0085401200100000607f0000015000be3a088f80c01200127412076e859d6343a8265e029b00000fe005fa6c000047c06339a83a7200004d8008925000c00f268040139002d5c40100134022572811c2010038802ba25000012f012d09400003840215148d613552e851bc242618db756900be201c8fdfa6c339c8002a5d70095c60581bd8a2030481dca049a839ba168e822aa13788f8004a0013e24fd05005b5956fd541a4d1501a101514828ba0c338ec0c00018f16c1e5cab08cd07382c9ab80290e66bc5dace3c2f2704a437f81bd8a20382d65c025139441c02343c9c6053c86e6a0e0481dca043003dba168e821e23eaa84c013925003369b3e08ce06208194146007c6caa005c198a029010283e9b3e02c8c28061501a53773b5bc9f6ab4e929d1085cc9037b14406213a98820671d818000521c785f21bf99414031e2d83cbb59ae558466839c1705acb804ae302ccd784e09554271b2a9801ee5023742d1d043c47c009c974940c26830d9080a8240ee502001c49c2e9489e280619cb83069d2670339bdfa3c2f90ae49c0c26ad4a2030481e6a0e]

theorem accepted : checkW (cnfC 3 57 E0) fk 9 words = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_27670

open PEqualNP.Outside.L_lib_27670 PEqualNP.Outside.L_lib_27670.Chk in
theorem PEqualNP.Outside.L_lib_27670 :
    ∀ (E : List (ℕ × ℕ)),
  E = [(0, 16), (0, 30), (0, 34), (0, 47), (1, 6), (1, 34), (1, 43), (1, 45), (2, 6), (2, 33), (2, 41), (3, 25), (3, 37), (3, 42), (3, 47), (4, 17), (4, 33), (4, 49), (5, 6), (5, 9), (5, 16), (5, 34), (6, 25), (7, 22), (7, 23), (7, 31), (7, 35), (8, 21), (8, 40), (8, 48), (9, 25), (9, 26), (9, 27), (10, 20), (10, 24), (10, 37), (10, 52), (11, 15), (11, 30), (11, 50), (12, 30), (12, 37), (12, 47), (12, 50), (13, 25), (13, 26), (13, 39), (13, 42), (14, 18), (14, 49), (14, 53), (15, 19), (15, 26), (15, 27), (15, 38), (15, 39), (15, 46), (16, 27), (16, 46), (17, 20), (17, 28), (17, 29), (17, 33), (17, 41), (17, 49), (18, 41), (18, 53), (19, 36), (19, 56), (20, 44), (20, 55), (21, 28), (21, 32), (21, 37), (22, 40), (22, 48), (23, 24), (23, 40), (23, 52), (24, 35), (24, 54), (28, 48), (29, 48), (29, 55), (30, 46), (31, 48), (31, 55), (32, 40), (32, 52), (32, 54), (34, 51), (35, 44), (35, 55), (36, 38), (36, 43), (36, 45), (37, 43), (37, 54), (38, 50), (39, 56), (41, 53), (42, 51), (42, 56), (43, 50), (44, 52), (44, 54), (45, 51), (45, 56), (47, 51)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE
  subst hE
  rintro ⟨col, hcol⟩
  exact checkW_sound _ fk 9 words accepted (col_sat 3 57 (by decide) E0 col hcol)
