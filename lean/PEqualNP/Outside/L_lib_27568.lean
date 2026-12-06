import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27568.Chk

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

end PEqualNP.Outside.L_lib_27568.Chk

namespace PEqualNP.Outside.L_lib_27568
open PEqualNP.Outside.L_lib_27568.Chk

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

def E0 : List (ℕ × ℕ) := [(0, 35), (0, 40), (0, 41), (1, 3), (1, 9), (1, 10), (1, 23), (2, 4), (2, 19), (2, 30), (2, 46), (3, 4), (3, 30), (3, 36), (4, 14), (4, 21), (5, 31), (5, 35), (5, 39), (6, 7), (6, 33), (6, 35), (7, 8), (7, 13), (7, 42), (8, 35), (8, 39), (9, 31), (9, 35), (10, 30), (10, 31), (10, 44), (11, 17), (11, 35), (11, 37), (12, 15), (12, 24), (12, 40), (12, 43), (13, 20), (13, 32), (13, 33), (13, 34), (14, 24), (14, 27), (14, 46), (15, 21), (15, 25), (15, 38), (16, 17), (16, 22), (16, 28), (16, 42), (17, 29), (17, 44), (18, 28), (18, 35), (18, 41), (19, 35), (19, 37), (20, 28), (20, 41), (20, 42), (21, 24), (21, 36), (22, 31), (22, 39), (22, 44), (23, 35), (23, 36), (24, 26), (25, 35), (25, 40), (26, 27), (26, 43), (26, 45), (27, 35), (28, 29), (28, 34), (29, 35), (30, 37), (32, 40), (32, 41), (32, 43), (33, 43), (33, 45), (34, 36), (35, 38), (35, 45), (35, 46), (36, 38), (37, 44), (39, 42)]

def fk : List ℕ := [1,  2,  3,  4,  5,  6,  7,  8,  9,  10,  11,  12,  13,  14,  15,  16,  17,  18,  19,  20,  21,  22,  23,  24,  25,  26,  27,  28,  29,  30,  31,  32,  33,  34,  35,  36,  37,  38,  39,  40,  41,  42,  43,  44,  45,  46,  47,  48,  49,  50,  51,  52,  53,  54,  55,  56,  57,  58,  59,  60,  61,  62,  63,  64,  65,  66,  67,  68,  69,  70,  71,  72,  73,  74,  75,  76,  77,  78,  79,  80,  81,  82,  83,  84,  85,  86,  87,  88,  89,  90,  91,  92,  93,  94,  95,  96,  97,  98,  99,  100,  101,  102,  103,  104,  105,  106,  107,  108,  109,  110,  111,  112,  113,  114,  115,  116,  117,  118,  119,  120,  121,  122,  123,  124,  125,  126,  127,  128,  129,  130,  131,  132,  133,  134,  135,  136,  137,  138,  139,  140,  141,  142,  143,  144,  145,  146,  147,  148,  149,  150,  151,  152,  153,  154,  155,  156,  157,  158,  159,  160,  161,  162,  163,  164,  165,  166,  167,  168,  169,  170,  171,  172,  173,  174,  175,  176,  177,  178,  179,  180,  181,  182,  183,  184,  185,  186,  187,  188,  189,  190,  191,  192,  193,  194,  195,  196,  197,  198,  199,  200,  201,  202,  203,  204,  205,  206,  207,  208,  209,  210,  211,  212,  213,  214,  215,  216,  217,  218,  219,  220,  221,  222,  223,  224,  225,  226,  227,  228,  229,  230,  231,  232,  233,  234,  235,  236,  237,  238,  239,  240,  241,  242,  243,  244,  245,  246,  247,  248,  249,  250,  251,  252,  253,  254,  255,  256,  257,  258,  259,  260,  261,  262,  263,  264,  265,  266,  267,  268,  269,  270,  271,  272,  273,  274,  275,  276,  277,  278,  279,  280,  281,  282,  283,  284,  285,  286,  287,  288,  289,  290,  291,  292,  293,  294,  295,  296,  297,  298,  299,  300,  301,  302,  303,  304,  305,  306,  307,  308,  309,  310,  311,  312,  313,  314,  315,  316,  317,  318,  319,  320,  321,  322,  323,  324,  325,  326]

def words : List ℕ := [
  0x10400aa00f2fb00c29a740989c0c75cfc969e6f091e54a6dbbcbab900409f0ec73371789846204dc62281307032100681002a800c2a560b945b4240e011bef10f97800dc42868314f143ce44f71a3084006003164c051b3e852fd6e1c824716aab2927a0a1f5d500153fcee2c039fd4c313b1501a53a73e6982f390d01103a28dcfef013bbccc2202894c2c00fafd023a048f47a0c0082e96192907808dd78074ba820aa15dc960c3d53e954e13018815c92d305ca431e544f5180c5e21310ccf439419bdae8d7da6608e79a00212ec6aaf12462280681148a4ab5aa7a0a1c0247f741cdb8fc14bec6c040001c68f6143ce44c210315507d5280c5e6f6b80204f87a3558c6229d38287d751ee9300152b634ff3bb40442c03b4d5e7f530c4ec0081338c455175345501753fcee7c0a0b00e7f530c4ec540694d50c41030e4a7b7300204f9631405d4c1237e00db2b2402e1401a3c84171c801b88c0c02e962062c8d87257a0a1f1487bc25e69e4e064940c4daf49a992f03cc3466fc012017479082e39050041a3d1e02476815f07d82611201446667709de3458152c9ea363ca80109763997898461b8c45c280e064200d0200548143de12f34f270324a0626d7a4d4c9781e61a337e00900ba3c84171c828020d1e8f0123b40af83ec1308900a23333b84ef13f8d81035390b80e2d3bbf85501751f0287f530c4ec5406bd646535431040c3929edccf8a593d46c7950021302763997898461b8c45c280e064200d020054b802402edea323c84171c828020d1e8f0123b40af83ec1308900a23333b84ef13f8d81035390b80e2d3bbf85501751f0287ba4ab5aa70091cdb87f530c4ecfc149501a6007bee4c535417d32c41013018c39112d3cf2a513d46c79500213027c3b1ccbc4c230dc622e1407032100681002a581c5a77189d9fc2a2a03602ea29a94f8143dd255ad5179c8e0121a020fee839b706e7f7e0a5e0277d8d9de66020004405038d04a617b0a1801f7ac217e814d06474094eaf87a3d3003c18012fb001642740991c1775cfd23006f52001027c3c9d8e65e261186e31170a038190803408015280e2d3b8c4ecfe151501b017514d4a7c0a1ee92ad6a9c0247f741cdb8fc14bec6c040001c68f6143d6109a0ca757c600797d742f392082a3404214bc373f87808f013874a2ef33058062202a05de152b094c2da123003edd7fafd028e0b8e81291218f47a191d030020ba440e8e007c3c9d8e66f2f1308c37188b8501c0c8401a0400a901032b30ceca800a95c1c7fba556e300409587b315241a555314cea7e0a0b80e7d739edd22d3b8c4e6fa14bf85436043f46f01a20d4fc06003b84e0519bc4cef4140900af78488cc09c0caf83e9b5eb05045e078f01261a30ec78171c80204f8793b1ccde5e260b8501c0c8401a0580a901c55b8d5ed63d050e4123eb9ce2db7d0a5fa37030000a337a0a1ef094e06536bd2f03cc3466fc012017479082e39050041a3d1e02476815f07d826112014466656b25dc2732041e3453fbaccecd0040df0f2763997898461b8c45c1c08034080151c081d2e87ca4820a860068177854acda123767ce8133ad82855d801ccde308682d46,
  0x110988ded758c70868e36b4d16fa0043e08d5622d924500d570ee2c03bf854313b405d454069f0282f3914e9c7ba48d01103a28dcfe333d001f0f478b558cac3f188a15b0ead630b367ab8386a08aad90696100160ac3618eb5257c0a5f63661080080063c900e347b565fadc39048e2d5560715f1805d59681d5fbcd66cf44058d41155b210ec534b08c555018bc728337b5d1afb4cc11631c73cd0868e36b4d16fa0043daac45b248a04c0d556a685a7b75fe8e0ba4486191d0300209ac001ece65b261248c26108340aacd4d0b4f6e95c2c030c955741e5ca1c800a1f8f82a38003d9ccb64c24898420d026b0777f0a8580780ba862763e050a80d179c8f74929d38680881d146e7f7809dde66110144a616007ddaf55ebc90c1644d5d5ad538048fee839b71f8297cc95f6367a8cd8420020018f24038d1ed5342d3dba570b00c32555d0797e8a5ca1c800a1f8f82a3804554062f10988667a37b5d330473cd0868e45be8010f6ab116c9231140981aaa89ddb43789fdfc2a1b02202781a9c85d5481b355eca33041def632b18667a003e9e8d563224c450abd51ea337d8d8080063c900e347b54d0b4f6ebfd1c174890c323a060041756179e2002a81b355eca330417ef332b1910167fd0d0ef576554062f1ca0d1afb4cc11cf3421a3916fa0043daac449188a04c0d022aa1f5ea2582821f0287809208fc763c002f8843805d5aa8fb1b3d466040031e48071a3daa685a78bce4dd7f8d0108e0b8dcff0366abd94912186474f013998200c00bbdec656302c7e880b1001487790fd12bca380c5e21310ccf439419bdae8d7da6608e79a10d1c8b7d0021eec6ab112462281303408aad31f15400409f4f46ab195c62280baa81c56b555719380499d4d39b70a80d7e0a4a74e37b5c01027d3e1e8d5632b8c4501755180e8131781eeb9f9857cde1227032db77a6e10800abd05083a897530f34f128184fa5001ece66e26124842654c4ceb9fba580de121781edb7797572800aa0ea2f75018534007337130924213c994a913ca8ec21031e4efc14be6a4fba82b59264081fdd66766c0a94007639988bc4c249186e3114098381908034080151c50f750138184b4c1728ef51981000071bbf052fba82b592640819d9a7f7580206f8793b1ccbc4c230dc62260e0401a0400a8e0d2aaa4a6a563080f81461c94f6e6003e5887e2854838ab71abdac7a0a1c8247d739c5b6007dab0fc6ea80a1eea07a8cc9c0c020009698038dcb94a7e0a5f32579c89f6e761080f81463aa4fea62a034a6751701cf6e9169dc62737f0a86c0880d106a7e7709de35000409d8e6622f13092461b8c450260e064200d020054a143d610f34f268324a062757c4f4d1801e5f603a04ceb9fb7848db7797572800aa0ea2f79231a98f8a82169edd7fa382e9121864740c0082c783a048f504c00f8bce4bf300d01022028dcfe253380204f176399789849230dc62281307032100681002a806537084eaf9e8283003de69e2ea60940c27a752c184abb4beba003d9309241932a34a79a78ba98250309e9d4b0612aed41055035042d3dbaff4705d22430c8e801027c3b1ccbc4c249186e31140983819080340d,
  0x117884c4333d0e5066f6ba35f6998239e6800873f1aac45e248d462281305c1a0451e8ec594935450615c2690091f3b5eabd790f81486b190c800cb8106e463b380c5e21310ccf43941915246f6ba35f699822c638e79a43eb800823558cb64914035481a3dab206001353e0519bd2aefbb8a202c8b639982065619a8226d4892016877c1a5a2434411d2d0a162e83ce2b0c351ab94382c7e0317915248d7da6608e79a0021cd5632d92462281043572acbdc684d4f81800f4af0146c0b1f90d10ba0f2e50e007db998cb64c24918410d00ae28821029741e1fa317320850b1c56b86b48d56c43dbddf6e7d0a5f3257e8dd8420030018b23028cde8287bd99e76526d904262199e8c76787d71cf3458c71330446becded722a487283018bc01046ab196c9228100340cb81817c1f11015828b1299c85587809c114776bd57af2003d9dce6622d930924621cdc6228130703210068056f66c085466083fdd265649e828aca81feda31398d81101a20d4fc333d1bdae7d73801f6ef6a988a16e038b4ee2f3abf8545206c0dd65553002007f280c2da1033da4cb6a00439f6d5431a8c450b6095c34072a5e142c2402e1ad223a40010e711ac896b3a8bad05206c0dd655531faa0ad648ccf46f6b801f6d543194a16a16435f30b68a202c6808a2d8e6d620021c863519ed2081a9f86e737709c600776d0c5a7778bddfc2a4505a02cc44b18010243194642eb40a5fa377cd480c0062c8c0a337a0a1ef6679d949b6406d8c836171a59f7502302cfee524a455c1c365695b6055b210ec534b08010e823998cb658261248c3718ca0441c06805672c37a8c180185ca8b80f2ed1042050fc7c151c020020bb121576600797d7a5d4c268324a06276124f50001eee65b261184c20068196615c1e530951b10404e0630e444b4f00208f363132cab940054b80f41974c3460e011be580f94830030b951701e5da20840a1f8f82a3804004176242bb92c184aa70be99003996c9246134801a065902c897ca2de90c163003f0b462f512bf408f8143a0490c803d1e8021c86200e01b6329062961e02375e01d2ea082a815c9701e61a337e00900ba3c84171c801cc8c42178340bb1095c34072c86142c5d07a1a8d5ca1c010e712d88361acbdc684d4f81800f4af0146cfa14be6be0b1f9001443442e83cb9903884ae1a00fd18e54bc28584805c35a447481a8226d683f5b8b40e9c824b38b9f5c8716a8021ce6632d960ad4c249186e34140881a015801a53541554cc4101f828c3929edcc007cb18f850af8a1e7227b8d18420030018b26028d800fb7a318055e14be5ccfd6e1e82872091f5c8716aab2b462aeb1d527f53420565406c1e52fb933d6465354312b88b7d1b5a643471bdaeb18e0021f046aad924500d5722eb20eab2b6b58c3e698aeaa0bce4340440e8a373fbc04eef330880a2530b003ebf45100143f1f02290ed7aaf5e4860b226ae21310ccf4b18e00212fa7a3558c92451f8c4502106aba051298446666007ddc275fa29e35b200287e3e04521daf55ebc90c1644d5cc75a56b54e0123fba0e6dc7e0a5f636020000e347b0a1f32579c89842063caa102b83a89ea9f26554062f,
  0x14a06209654bbb9e4284254def666ecc81b6368088836069c6e1ed357070d95a56dccfeeb810a9fecb55b210ec500401f4f4733398cb6582893092461b8c64c220e03402b0314c570435c842621ca0c8a9246bedcf34809e1e27f1b0206a721701c5a74285dc626a15018526c65085937663d719b30139b8667a00455aab6491343572390ba9834043e2b703a28dcfef0b8406ea6362a1ae44c0613d3aadb9a5830fb933d646958131040a00d1fd4cc39427e1a4b509501b04a4084c4333d0e50645491bdae8d7db9e68a38914d56ca10b26ecc7ae33660008ab556c922806aef4882caca2aa0035592c65b2483576030a4d82b35328423003b25542d3b942ae2f393f854880b0d01103a2a2dee373fbc2e101ba98ee4213109cdc333d0e50645491bdae8d7da6608b18e39e68cd983eebcf54fb1eb803178022ad55b2490c4d0d5c80c29360acd4ca108c00ec9550b4e850aa40d9aaf651982065660bcf027373eebc031780202f46ab318c62ba818526c159a994211801d92aa169d05e782857cfae4800a9f0295607206eb7eba15ee53f5c9fecb55b21f75e7aa7c00e6663196cb04c24918863718c9a441c0983402b9580817287b4cd95a56dcdf75e7aa7c00e6632d96098492310c7e3718c9a441c068057214be5ccfd6e1e82872091f5c8716a801f4ad3f1bae6a43d050a1603eb91595a36a44900b23a59c56134b08010e733196cb04c249187e3718c88410d00ac16171a5881722302e1ed324a44d95a56b90f8143fbae042a7fb2d0ec5315c0980c27a75e27f4b0606c084ac0a02781a9c9401a1701d3f0d25a84626a820ac540683cb0526c6508592aa3da905a7428572132a109884e6e199e8728322a491afb58c71cf3451c499b3000455aac75b248355c61990206ab999ee8bfb800200f0732d9248c3113488381006ae01f5ebc9826143058480544bd846667709ddb437f0aa06cd45b1c0100782f8ce20ba244d8112402cd2d123a5a142c715861a8d205ca1efa4505912c632040cecd810a9ff4343bd5d82777dcc0100783996c92461a8c44d220e0401ab9a44d8112402cd2d123a5a142c715861a8d205ca1efa450590ef25e07d82611201512f6119997f70003bdccb649230d44d220e0401ab9d901b6300439ccb6492310c4d200e035721e832c83c04905143b40801ccbf5b249184d1c06ae16f435b1df6e7d0a5f3523fd9cc75835dadc7205c07976882151c9aa287d720c2b82cad902165aad8aa8179d4a40d018bc4262199e8728322a48ded746bed330473cd0aaa97bc91fb2784ca800d56631d6c922806ab873185b46c0880d106a7e775bd0d6933040cb6700439ece6622d93092461fcdc6a311409838190b8401a0159c10353f0dce6eeb78c2da86b4405990375801ece6622d93092461fcdc65311409838190b8401a0159c52f9a93eea07f72ab838ad8bac83ab5681b022ab641a5846f6bac638007e355886a31942b0297cd49f7503fb955c1c56c5d641d5ab40d81155b20d2c23151cd6d2860b2168c5ea247c0a208fc135805564ded746bed330458c71cf3400439f8f66ab116c9228130842e0d51dd702b41faa464083e05267b4beed8877abb28e03,
  0x123a5a142c715861a8d205821efa4505912c635b0c728322a4800d55b218ca180558c3cbb442e4a84205058063f1f054700800836c600872d90c401c06015600f2ed10b92a1081416018fc7c151c020020db1906c2e34b118170f69925226cad2b5c87c0a1fdd702153fd9687628e50645492c63800803556c7a3186015590d27e1aa381c1056960c2862307512553912169328f15ae4466e00843556c920d51e54c6b9420570586a7834a381a58310751255384ca3a86231216c56b9119ba4d60b72506c88d4119581c0e0135e76595b8449c132796d70d99e0023719aade4d57b43b14c577779f86808819e46e731801c5a742851d7d5917df0aaa9635e9ef60109884e6e199e8728322a48ded746bed330458c71cf3465cbe242d8ad722337003556c922606a8f6f435b1df6e7d0a5f3523fd9cc77b35dadc7205c07976882151e1f5562aa0a40d018bc4262199e8728322a48ded746bed330458c71cf347bd81fb2717df0aaa9635e9972f890b62b5c88cdc4e6e003556c9228130354754312a45206be052513a3eea02c039fdd6313cc0ad0ad649902063bd99ed26bb5a1de4e3902f03eb80f43d1cc145aed1042acbf64e2fbe15552007b39994c75f2d9609849230dc4c220e064260d56442c955334da50068a80c533a8a4d200651505e26be0185269159b45c0766084627964aa85a74810a8a00d80ba8a6a53e050f6e67c0a5f7503fb955c1c56c5d641d5ab40d8117fb2d56c834b08aaa97ec9c00ca63ac0dc6a3189af720715ad701e87a397688215657f7935044dad05a0756717560715ee53f050faea800a9fecb55b210ec534b08c577779f86808819e46e731801cf6a4169d0a00d29aa1882061ca20972179a450062aab0566d660859376109884e6e199e8728322a491afb4cc11631c73cd1972f890b62b5c88cddef60003558cb649130357a4410814ba0f0fd18b99042858e2b5c3df48a0b225e64145435a4005fad90c6b225e58e66082282c65b421deaec13bc4ce2402a25e623302faee00813d9dce65b261248c311308838190b8401abb840cf6932da0d76b43bc9c7205e07d701e87a39828b5da20855900409ece65f2d930924618898441c0c85c1abbd581559003d9ccbe5b261248c26108701aac8818b2961a9e0c2b28522132d66085937665cbe242d8ad72233700411aac65b248357294b10410615b0d4f099694290cc10c1542c9bb12818c79213d40cb97c485b15ae4466e007bb556c922606ac1797b0a1e76582de0c76026dc9e27f1b021f7267ac8e02781a9c988201701d9ead61a9c5a74285dc626a15018526c65085937663d719b3051c48062f109884e6e199e8728322a48ded746bed330458c71cf3400455aab64906ab83d06598780920a2876815f07d82611201446667709ddaf55ebc90d7900401eef0732d9308c3113088381006af2f3440597d7445b1ccc1032de401007bbc1ccb64c2310c622611070200d5e5226c0892016696891d2d0a1638ac30d46902f30f7d2282c89631ad86007bb996c9846218ca4c220e03579b3036c600873ddccb64c2310c4c200e035790c25604974ea80344e0627e1a4b508020aa249132f01a50c093f0d,
  0x181a88349fc28748a1001054a60f2504c9e5b5c00c5e998229626e79a31ef4008dc21c6d55ba80a94a0716562572ca50301aa7a5ddc84a9bdc680600016fedd2b82c721601866fcd1571f54a5206be64a5153b0840c594935450615c161a938080c5e998239e68008438daac64f968a81c0a6140a2333094c2ee13b003eed7aaf5e4860b2feee8b7d10d1d0e1642da268089ad86640819d9a89abbc6b702a498eb4adb99e8287f743f052fb1b3d46621310e5066f6bac6390da09b522480591d2c4549001f0e36ab18f85005016fe1c55b8d5b733d050fee87e0a55f1b7d8d9a422020019f31038d1b4247b545baf0410550aee4b0612ab12c039025c2b96434046f9603e52018bcded74cc1000f86ab41247c2d1303819bf0550aee41bc12c186e5f927014f069438365e11470c5406d4eb44aac4b00e40970ae590d0103e520c00c2f7a71095cae23c04cee480e914200270c7c7e860a94c1e4a5b5fe132a2aaa4264f2dae0eadd52c4e23370046daac7bd040cec732b0d1416350450ef834b4512f3850b17d8087a39e27f21028c7811b020f6a4208fe02781a9c8a00d056085d7d29aac4e6e199e9631c86d04da912402c8e9622a4800e36ab2ca83ec254c9a9c4297928180f01126b00d964ac0e2cad14c1b54c312f035106943834fde997826e95c16394cc114b1373cd223372aaa5ef2484ca800e36ab1cb41c0bde842cd98326571416c10571388c1e1c008842194a1c1964ac0e0d010b2b10f979297e425e800dc6ab1d3e5a0e5e8206763995868a0b1a822877c1a5a30a1643d1c42bba25e6bec018f02f13f8d8107b52404f035391401a2ebe94d5627370ccf43941ac6390da09b522480591d2c4549001c6d56595015821643df50b68a282c6808a258c6b619902087792f03ec1c019ee821314368263c09b522480591d2c45492c63800803c1c6d55f1eb00143fbacfae4810a9595a7fb2c0100581e8d863c0b91595a3e050c4103fbaccac6810a910167fd0d0ef57609dde661101516f412984426258c70010078355827a3619b0005119984a617709d801f76bd57af24359de27f31d646c083da9202781a9c8a00d175f4a6ab650859b3064cae282d820ae271183c39401a4fdf97f776e95c16390b00d470c21a2032555406d741e53ad12ab15c92cb00e08008ae590a9401e440d5bc264f2dae04262139b8667a1ca0d4b1388cdcaaa984ca8011b6ab1d6d7f772583084bd24e02006e3558e9f4a5f80e2d3a0c4d450068a80c53558a4d800659505c26bea8a0c2b2654e0b0d49c05330473cd1ef2484ca800dc6ab1d3e84bd004123e068f47c0a1e024828a1da0400bf210e015770f2ed10b92a1081416018fc7c151c020020d1e8f01241450ed02be0fb04c2240288cccee13bb5eabd7921ace63acbc4fe3604404f035390b80e7b520b4e831351401a2a0314d56293632842cd98326571416c10560bb144e23078717d74a00d2082aa386214bc19292a0361e0229d681d2d1601c9f80a05d8575824a8e213109cdc333d0e5068d7da9626e79a4466e5554c2654006ab1d6c5a0d5bde6880b2fae88b639982065b1884c400803c1aab643188300ab3a44d8112402cd2d1,
  0x1018bd8f7a64dd95b8d49e2d4b132dae0011b8238daaa03f14290592b038355d2ce2116fa21a3a1c2c85e25135763de9278b52c4cb6b886d04c75a36a44900b23a588a9258c71f75037b5c011b84bd1c6d556280fc50a85c836595ba18ac0e1f028b38821a3a1c2c208fe1789055fd12c602000c810038dccecd7e0a605497cd7cf414018bd8f7a86d04c75a36a44900b23a588a9258c71f75056e35278b52c4cb6b837b5c011b8238daaa03f1f0a17fa430840060014548c5930146c7a0a3eae67d7200c5e6f6bb1ef4008dc11c6d556a48fd8d2e06ae4800aadd0c83780f814dcc51047e0ac410d1c8d7db1ef4b990215dd0586a7834a381a58309558a4f16a58996d70008dc3dc6d550220fc59c4621e7653eba9078c26a7e002a7a56dfe7728ab458076753462762a6345e721a02207451b9fde17e199e98f7a82c353c1a51c0d2c184aac5278b52c4cb6b831b150c1645be8011b87b8daaa0441f8b20ac460995870046dc6d550150158d1a3daa206001353e051980c5e9982001ead54920f19735656df75e018bcded77cd320745179c868081b9fc667a003d1e2d5631f8c450ad86d530c53ad1441a2c0393f012bac000a45024cb58b390ba9834043e2b703a28dcfef0bf02f14dd782082a85772583095589601c812e15cb21aaea2df44347438590bc4a26ae63ad42056adb9c1e52fb933d646c41030eec5b5c0ccf46f6ba35f6b18e31ef4b990436826d4892016474b11524515541656008db8daac9491faec1e5ba1976551f028314b208fc00dc5c230840bc514028030d5d832555d0796e861f028823f0b8e4157e21a3a1c2c85e25135778d6cc75a56dcdf6367a8cc080003d21f325018bcded758c718f7a5cc821b4136a44900b23a588a9228aaa0b2b0046dc6d564b0d247ebb040cec732b0d1416350450ef834b44010b441b0c5890288ccc2530bb84ec00fbb5eabd792182cbfbba2df44347084c439418021ef06aa20157e2bb72a61601a14bc19bf078081d2284004152983c94b6a406cb256073463459c42b2a07d739353efa14a0f0af4143f46ef71a04c9e5b5c1bdae998239e68c7bd3ce44f992802370471b5586923f1400f484f932a6f4143dc680600016fedd2b82c721601a14bc1929078081d2284004152983c94b6a406cb256071671083c3bce44c2103e6bed157315507d529481a51554161a9380b20429e0d3365aa387c2294132796d700317a6608e79a31ef4008db8daaca501530e9f2654de8287b8d00c0002dfdba57058e42c030a94c32525b5203c040d971001542bb92c184aac43a5a018bd330473cd1f35f00411e4e36ab1924823e164a1888db4844ae0e33e62ab71b6848adb99e828df2c1fdd018a5bf0520abfbec6c040001c68f6c2b75e003179bdae8d7da6608f9af801e4e36ab418c92419f0a1874f932a2f414001ecf24c2490785c2874b4152806a8e9380a7834a3862a036a75a1601c57c32de945b5c29626c7bd002370871b554054a551d26b00d96401086aad8af86529f2fe5206be64a5153b0840c594c1856040041542071a12818f6a993e94dd2b82c72160193538852f064a4940c07808935806cb2560716568a60daa61897,
  0x1820ad2c1883a892a9c260309e9a3003cbabf73098bebd74cf934196e091330725a79bf33790a1a42284ca9ef2468ab98d5f290353b0654c55d7368dcf036506d95800f97a3659c923e150a0150863c1239400ec78bc0f82acec1458017cb6218f0318e059152a47483804a6a08b96846d699a5850e16188210d7c9958c880b22de8c00fc2d18bd44801c4be43198903fc40a1e7077ba8130192703136bd26a64bd7f42055065d0e0103f8240bb0aeb025a6c224b0d94028030b9513b0675cda373c003d1b2b9498630e2e8cade2e4d2c0381c022d96c264600468ac1f086084ce75fba67c5c07b729e615d801d4852f068317f14bf64ef91ab18400200316460519801f4f56101aec030b9502a385c07810015da201a40002d886180559d54c8109401acbbe954ec300394d4a2d3b9f0282f393f8547ba48d01103a28dcff01a5001e2cc561f8c432135380a2333094c2ee13b003eed7aaf5e486b3884c400803c1aabe5b188300aa6d2606cd3d050cc103eba8cacc00405587e315282067669959902a7402945206bc6b6f9929454ec210316530615c265a55563329a63b02b6e67fbb3eebd0586bd7180b1ca7834820a85806a381a15dc192aa5830ba0f25562b9259601c1001204b8572c854a00f2206abab7a838e9093c584c9e5b5c00c5e6f6b9d5baa589b1ef4008db554148b0106c30f699b2b487628e506b18e001c4d55b2b0c61805582fa55a6b28422f3933d5ac9550d01050adc0e8a373fbc29501ba89cdc333d3d718820aa15dc960c25562580715cb2812e06abab7a838e90756e84c9ec7bd24f16a58996d707fbb00236d566280c54d333b84e2202bb5ea2530a1acec0a5084c40b1c85806192aae83cb925840040f22054a01aaeadea0e3a41d5ba1327a4f16a58996d70c7bd0023700783554062a5014466612985dc2760529db43789fcc7597f0a86c08809e06a72175f5942166cb592aa840aca00d83ca4a6a86208187253db99f02981badfae82aa984262139b8667a058e42c030c955741e5c92c2002079102a5082c353c1a51c0df75e7ae31041542bb92c184aac4b00e2b965025c0d5756f5071d20eadd0993d278b52c4cb6b863de8062f0046daaa03fdd834a387a7e1b08a3c12e4006ab196ca04906aba133cb88ee4872094200270c7c1e4a003896e7409541e4bc0fa1acebfbb82e964344064aaba0f375e0b78fa082ae012a15dce571258307809a5562b9259dc90580704004812e15cb20f2204c9e39419d5ba8d7da4f16a58996d70e3a400237007835580a03106e94030a94032550d571741e8a0b56e860b8e6272f1f61015826561caaa63f521732088cdd278b52c4cb6b80046dc6d55052042cb97b355912169529515894261ea20d27e1b04a4326ed119ba4f16a58996d70008db8daaa03f522e41b2cadd0c56070f81459c410d1d0e1642f12897990514bec03c4fe36040d4e42e038c4d42a030a4d8ca10b365b0815c1e530175310407c0a30d4e7b520b4e850a418eb4adc689cdc333d2c638c7bd436826d4892016474b11524c9bb24f16a58996d70008dc11c6d5501fa9148610800c0062c8c0a337a542102b83cb1942166ab0a80d29a94f97f,
  0x19eb984ce9601781f0550975304a0631e484f50094c8373e0f50a494a245faeb9b456724d4e28604152818576df78a102a812e20dda007bb6594950de7e40b80f38b10b7430f8144345b003ebf300880a877a884caeccc99d9b02153fcee2c038c4ec5406c05d453529f33c2f348a00c515509cd625320ace0373e12528006cb258cbc5d1033c605f620440543bd4426576664cecd810a9ff9d80e70d69071c81701e85a316e861f028879b7cd7c4a641b9f0929428aa85e69140184e6b159c000d964b1978ba3e1033c1134b38dac458074cc1059c5ccac95607156d437048e2db7d0a5fae857b94fc143dba4c6cb39b656b1e003fdf0d93e1ab3a657609c400578bdc4660450597d8844be50ec5860b0c41087b4ccec436044d34a77d10cacc12990d69085a30929400405f0e26c8ff391759075594a58b38c6c239b656b1e00405f0d934d284ae5a13852b0e16110170d6911d200085388d6484836df42938049fae837b50fd4a550715eca33040cacc00405f0ac3918a94db7d0a4e0127eba0ded43f529541c56c5d641d58b38d01135b495eca36b12182c3304216f831b150c1645bdde02777d10cacc800a9ff9a81e65da651001512f3119817c1f87a39828b129906e7c39b656b1e003e1b2bc3e10c5d9b69430586a08c2f1269671b588b00e99820b38b99592ac0e2ada86e091c5b6fa14bf5d0af729f8287b7498d96736cad63c00873fdf0d9441f334081a9f866717709c580778d1462790040dd8361766450f5843dd409a0c93818995e12d305c0797d80e81339e7ada1237de2615db74ae840a85806812e054a01a0207cb65a073ceca8376965624d4e2532ca188c485b119741656c810b3558c754a760ceb9b45672006cb28ac550e06330246dcf5bef173099081574b0106ba2f03cbabc4c06537087a0a1eea030a689c0c79d949aa2830ae130f510693f0125a6d24186e95c2c03409702a500d0103f964ec19d7364be5d531500411b2c650250ac1c0c65836a58529d689e0d1601ca38196d6400542812e56cb86537084caf1e8282e03deea030a68beba79d949c0c410549aa240bb0969b830ad241884c3d2f03510693f0a5206d4eb42c0390a5e2d96d3b0654c5401046cb1940942b07f2c1c55c595eca58074cc1059b3ccac335044db9531b2c4a645ac78010c7fb655868216540a2333084beee13af03ef17bb05e8bf452282c400521df03f462258d0a16190210f6999d886365bb68600863fcda42126540a2333084beee13af03ef17bb05e8bf453b6868a0b10014fe1521df03f4640598896342858640843da667621b0226b67ac83ab18b18d90aa0e40dd6af72894c8b58f00218d9561fcd042ca491ec2863081e79162ca49aa2830ae0b0d4f06a139050c2d4c1b52accac0e51c0cb6b24b0612b9241974b25a54c562b39003d1b2c8612483a1a0c64c570794c1542c41012818c79213d40f6143cf2309c8286044d4e45672007a36590c24aa083418c905502b942dfcb80f2faf4c29a4d0649c0c4cc1c969e4ec19d736003cdb28226068319116c4e5f1188328429e0d3365aa387802290964283205a0e010b00e0fe08aeb35206d4f0b500693f0d51c0cb6b2,
  0x10d83b652071241701e85a316e86002e8d6481fec33642051f54a3fd81481a2fd70ace101d695762007c36594bc5d140819b10b273ccd5631d52006cb2978ba2a903638876664cecd810a9ffaf35a41c7205c07a168c5ba186e7c24a5001007c36574501f8bb600d2a9d8a6a51801cf99d169dc00ff7c364d450176bc42cd56324d654068980c533a8a4d200651405e2ad71817d88110150ef5109944a6424a5000ed71364cc3fc4481701e716716e861f028879b3eba85e7800405f0d95e2e881ad479a3284405c3682474b38b4a43d5ab5ab00d31c0247ea91bdb4f814bf64ec6103155052069575851d502c848e0bb3e628d7f36848dd9f3a04ce75f9701e5f5ebec6c9a0c81000c3912660e031901c62494a1cdb2917ea760ceb9b001e6de6cb28c04c0a03b4bab43bc9781f5fa0474091c8ec100187a39828b069007a855ac795ad538048deda7c0a5fb27630818aa829034abac61c89f636020000632038c4e6d900405e6d967328a04c2182b572b64086096566ab18ea9003cd9455266b19e6ab4ac83a66082c62c63642a838afd59f5d465660021d017d3cd9cca5a2b10c50266ae56c810c12cacd5631e4e5406bf05253573e5ccd0111e828d38d9fdca007d3cd9cca579f0a04cd5bd50d69766921e8e21695c6962302c8a8f34044d6cf36b11641d33041631631b21541c56b54e01237b69f0297eba15ee53f050faea32b3201aa3da90929439b656b1e003e9b2510a03815aa8b2c03aaa0e2cd9eaf651ab48660818d96fe1540e8af013bbdec656322344bc0fafd023a048e4760800b05160d20109a2edcaab5c87c0a1ff4c25320dcf83d42ad63c2d3a1ed4800803e9b2510a03815aa68c3e850d46b904a40053863e3f432d83cbbd02e752e3d41e5beedca8dcf800803655842160501c0a6881c6279179ca042a1a021ff43199f40100768d85995d3af744897b3b84ef1a2c0854ffca9a5a30a16094c8008743200ec6cab084d1008247c0d1d0f81418019050e172a00172420a02b521031b14cac343058d41145be8dad3870b217a75ee8912f67709dda7d190206a721701de34533b346279810a9ff9534a3c880b86d048e96129906e7c24a50010071b655842166a03ec17a2fd148a0b10014877c0fd180085af11042d3a3cd1942202e1b4123a59c5a521e90d6cf590756316550715ad538049db4331b2cdeda7f0a9f02981badfae857b94929439b656b1e00401f4d93f8501c0ad368d77a03cb7c00e26cab0fe420a03815a5081958c67b4a234487792f03ebf408e812391d820030f47305160d20094c83d42801d8d935188860ad2004123e068e87c0a0c00c82870b951701e5be8400e26cae9587f2105015a3a13904b0ed0b863e3f43001c4d95bab0fe42d089de2f7779991416110150ef21097c00ec5ea2049a2689a3290a164351a40050021cd9561fc843ed084ceae03b921c02508009cb210993000e25d9e01da0302fb102202a1dea2132bb3326766c0854ffcec07386b4838e40b80f42d18b7430f81443cd9f54a2f3a9481af9929454ec2103165306159555909c833042c9cf2f50038049047e3b1e028020920aecaa0d1d2302e1801a3dfe172bb7048db,
  0x1cf840cac631b0910163404516fa36b4cd69087586174020029c0251fe21c6e13b04cea4707009cb2109931741e5bef173bb08ee833b921edd7e60110150ef510995d99933b34379f81531966c179a4a80d14018a2aa139acba9864640940c846d98f2427a81ec2879eaca6a53e649ea33020018725018d40e311299056701b9f092943cb7e2b3926a714302003e5b295c90103a510f9182c03090082a530792800b70d06021bcc40f814e3901050e0076b657266216ed6d161715b3119270748b1b9e001b2ca2a86023ba402f36238ab1047e0adc2ecaa006cb297c55261083419dc8796e4a5cea41db30a8e01001068e976556f9602e510e0103e5200365944c21068320adc03cbec030d19d02673cf42e516d09038046f9603e520c6ddbaff4705d1a4104004163c1d02472805e07d828b069007a8548bf5d7360036594be2e154861adb93a302e0800a2eb609918ad980f0101e4a0e9456d8e0b00e373c0a8e01001058f074091ca01781f60a2c7a850690000d9652f8aa430d0636fac659b0a80d14018a274139a059ab159c09a9c29a94f992003e5e6d94aeac12391d8ed020800afb460d20109a20f2206b2219d2bb72a373e0f50aad6a9c0246f6d1cdb301751f324152b02c848e0ba35fcda123767ce81339d7eeb9b37de2840aa05725cda935389d8320dda917e801f2f36ca5459ab252d83c0e68ae75243d1afd023a048e4760800aecaa0d1d0f50a152b02c848e0ba35fc917ebb72a373e00200db6cab05819d2c59541c580755eca59b3ccc1035690c6cb7f0aa07457809ddef632b1911a25e07d828b129916b1e00401d8d95f2b0860ad18a9ff4380eadd9a42168dc6e15d954ec130c64416423a91c36444705c1da546bf82a566d091bb3e74098c29a73afc9c0c2e6d4969e6fccde42869089ef2468ab996ab6357ca40d28e48d6cf590759f1958c58c6c85507206eb57b94aaa63f050f2df48bf53b065ac79d73626a7106ed3db99ea33020000635038c55ad538048deda39b6400f96ca54f992081959867b4c032a877abb3490f4710b46e370aecaa760986324752386c880ed502c848e0ba35fc152b36848dd9f37de2e8132102ae75fa05725cdabc850f7db42720c9550b4e8373e1e5be917ea760ceb9b456724d4e20ddaa18130e4af519bec6c040000c6a071898d906b67ac83ab18b2a838af72ab5aa70091bdb4736cad63c007cb652a7f28e48570794c1542c41012818c79213d4000843dd844cdb03cbebd30a69341927031330725a7800f34e17099b50ca660e9b5ebc8505e07bdd40614d138184b50c10570794b1040c793bf052f5bb01c629d8300210fa7c365845c266d050f5843dd409a0c93818995e12d305c07bcf4a5f601868ce81339e7ada12375fe8e0ba3482151c245fa9d833ae6c006f365944c0d0581c09d9bcd119a5f07e1e8e60a2c840a1fec0d59d7f0aa06eb3f050fae77d5d986a73da90a19b80eb57a801c024823f1d8f01401049057655068e918170c00d1eff0b95db8246dcf5cc2674b00bc0f2eaf1f2354c06404004dc200a337a0a1e7a57be7dbef130aed0815409702a50038c47a8524a5122fd4ec19d73626a7106ed003659495,
  0x1091c5b6736cb3d5a500695552c6103164cfad930e510415c2720c9358980c29360ace0a18145673079614d56caa5245fa006ca5487b7048e4763b4082002bed183480426883c881ac88674aedca82c84ad8d404f08e0bb40442e03b3e628d7f054acd3578c4ecda121501add9f37de251523a04c840a9e828f21439d7e815c9fdd0f5bb17368fc1481c62373e0f50a917ebae6c8376be72453558b4d0f7db30e510415c1e5909c8324d626030a4d8caa50ace0a181456724d4e1f756007d3652bb2048e4763b4082002bed183480426883c881ac882e9619d2a35fc152b36848dd9f37de2e8132102af21439d7e815cbb72af5bb1736901753edcead7201c62373e0f50aeb9b20ddaf9c90b4d0f7db30e510415c1e5909c8324d626030a4d8caa50ace0a181456724d4e001b2953eeaf6e5cda3df6d09c830d4ec9551401afb7394d4a7ca515757159c93538a1813e724006cb292b4adfb8b38b7430f81441a540f76796fbe72443de8477c1bd9165631b9e001b2ca4a9f2954a800a8d0117fe74d69085d01c02536b4dcb2187585741e71efd6fbc0cee17287058fc92943cb7c9a9c7ce4887bd08ef837b22cac6373c81eec00d965254f841a5079779f5bef033b8058fc800a1ff0173bb766645fae7fba4a2a43d050feeb33b3456701b9f09a9c7ce4887bd08ef837b22cac6373c0040db2ca4a9f377bf716216e863cb7c00ed6c9987e10e0008264c0791d741e3a04d73203bb8400e35b1e021bfcebf8546b4840738494a42d1800813e1c4d93e0ff380e2bad8b65b8b0b83c048c9383a4500468b01a08ef8550375bff347e0a1f5cefada1776ef7db42720c95530d4e7b524075a50cdaf4be2002a25e6414508cc0bedec3d1cbb44094c9159c93538a1813e724006cb292a43decf9d0266e6ddcebf75cd800f66cb292a5ddba809c0c7b6dc96982e6e431bd6ebfd1c17469041001058f074091ca01781f1ea1522fd75cd89a9c2cac437b206901828b0036594be4a90f7a0e2bad8b65b8b0b83c048c9383a51086f02c035b63a373c0a8e01001058f074091ca01781f60a2c7a850690000d95f160861a0c6f5805e07ba04c61a339e7a1728b68481c0237cb01f29001d4dc2e06833b9d2c05d4ad721f0287b520b4e8500694d50c41031e4e7f743f052fb1b01000c39100c64f21436848f5840629edf78a6832840aa6578815c81c629d8320ddaf9c906f6455d5801ecdc6cb292a5ddb8a1eb087ba8134192703132bc25a60b9b75fee57688216ade7ac4ec189a9c0dec800d965254abab2faf3622002905142330094c8006cb297eba2aee77410cf864aabad8add0cbd2f8f81420029051423302fb5625323e7241bd93fcee2c038bf5c515532042cd560ace0313b001b2ca4a95485abd903c88006cb292a1bd922579b11f02882875c079779f5bef023ba0cee49a9c7ce49fe771601c5fae28aa9902166ab05670189d800d9652f92a552106b578876664cecd810aa039c1f028836187e7cd69085d01c02571b84ec133a91c1c0272c84264c1b9f092943cb7c00fe7c36576b6210b8219f0b2258c877a99020eccc99d9b02154069463611a0228b7d1b5a6373e0021efe7c364d42e,
  0x1380dcf8434443682e2d003c8e74099dc90796f801fad9612ecf81808f0a1ca0cbc1856960c41542934daa62a95a500210d92b12f821540bb106ba49060bc0f4ba74c29a00251085c27f021d0615a832c95a50748a575b4585d192746e780084411b2c60c0477b2c656ba0c2b176de0b287cc94a2a7616e212a327031e79125a6d065d4906038044bac83f822d038afbb26eadf6db56c5d641d58b38d0112cadcd6908c0ba174036b4e2e4d700961d6107009c7bf038c4567024a50f2df5ac7a373c4ad28264c0c955cb210036576b63e108821a0836f3effce8bf5cf9929454ec2dc42764cb97c485b11883cd3c9e0d12818a185a8e064f4ea9836960c29566935801c622b382a62b159ca56946b4842e80e012b9642e3df9e5be494a001f4d95dad8f8572610821bb143d6ecf7db00210fa793089806dc67dff9d35a42174070095cb2171efcf2df24a5000f86caed6c7c210b821b7cfbff3a2fd73e6be515532320c7950ace06b4842e80e012b9642e3df9e5be494a32e5f1216c46209e0d28616a60da9566a98aa8e06960c24d6095a5456720084b6576b63e15c8410d96bdfd9f7cd7c5fae28aa9972f646418f2a890b6102b88c420b0d4f069430b51c0d4c1b4b0614ab349ac0ad9242dfe0ea22fa64567054c55d7368ace52b4a0c954d69085d01c02572c85c7bf3cb7c92942cade302e8b9341c0209932373c0036576b63e134841a086ac2a817620cba920c07008975907f045a0746e7895a5001b2842c1583410c95fcbe9942054980c40bb0969b4197524180e0112eb20fe08b40e2bacd481b53c2d419027a8e102b82ca1842083cb18ea9656b8a80d649aca2a413018f414299d452693fb945d9f57071ff9d55b51f23537048040062c98e2db028d80e31159c0e6d954c55d7368ace52b4a0c954d69085d01c02572c85c7bf3cb7c92942cade302e8b9341c0209932373c003edb2bb5b2b0f8420d041b69035046174036b4dc02587585cb2171efd741e08ef96e530d94028030c8e818015ca1c163f200287f9221edc12414605d1eff0b95db8246fcccd2ce6dcf5a42258075cc2668c69671774b01581c2f03d5ee52eaf0fc144c0659ead3da91370828035e8282aaa556d4798c98c2037048040062c98e2db028d9f5b23eeacc29a7bed89c0c61ca096a1820ae1390649ac4c0683cb0a6ab149b1954a50c08b2b126a700e31159c0929439b64f2df48bf53b065ac79d7368ace6373c003652b4a01854a0192a86b7cba0f0437eb99038b38b7431e5bf1b9e16562f9c940dd6172bb7048db9eb984ce9601781e5d5e260329b843d050f31900800051b01c62f7db2760c614d138184b5093538eb9b37e66d21134634ac0e2bdca7e0a1ed487dd5aada86e091c5b6736cb3d5a500695552c6103164cfad930e510415c2720c9358980c29360ace0a18145673079614d56caa5001b2951fe4b34fe15225e701d6af83ebd400e012411f8ec780a00c3d1cc145aed100d200f50af9c940dd60920a302e8f7fb7048db9eb984ce9601781e5d5e260329b843d050f31900800051b01c62f7db2760c614d138184b5093538eb9b37e66d21134634ac0e2bdca7e0a1ed487dd5aada86e,
  0x1241656f181745c9b1b9e10d106b4842e80e012b9642e3709d82675239e5be494a00210fa7c3c9b2bb07e475efecf8bf5ccb964185705941454ec2dc3edce7c6dbe46a020001466f4143dd404e063cf224d4ca0cba5ebf8700884c907f04575812d3607188ace0eb9b06c88b72504490595bc605d1726c6e78192a90d106b4842e80e012b9642e3709d82675239e5be494a00210d95da4c1f7fce40dd63e051fb56416d86c88b72504490e3709d82675239e5be4344001f0d95d9f01edb0612d364d4ca48305ebfa5d6484c91681c5759a9036a785a83204f51aa62aeb9b4567295a506c8811241d82675239e5be595bc605d1726c6e780084b65901807ec830975924d365a071281857d913d470815c1650c2103164cfada31d5307961501acad714cea2edbbe5cc51521e8284dd58ace095a506c8811241d82675239e5be595bc605d1726c6e784344001b2bb5b1f8f80fd5ca2082b616d212a32eaf09c0c4c064969b4daf524182f5fd2eb242648b40e2beed3b0675cd92b4a2cade302e8b936373c0c9549bab0d91022483b04cea473cb7c868800419f4f86caed6c7c07ed0246f6d1c5aaf814ab328fde11f828fb9331040c3539ed48736c80218d9632ecf868289083011ca6a202ea56b9000e36c9f4842cd405912f643b15dc2731041e34533b36042a7fba4f4143eb9159a876e5602781701cfea6189d86e7c45be8cac335044dad334a3c880b23a5892940043dc6d92a90859c707985765f4ca102a4c06205d84b4d80126822e13b481b53c2d4ab350068ad9251c0cb25a089152c180e01126ec0d9713f0d40056082b42aee0ea23003c99b52eafdcc2674cf906f06e091b6fe4605d1e420533cbebd6fccd341969089330767c65a2ae790a1541c29036132a7bc915ad557b94aaa663081eb7638048fd5261c94deda038c4e6d948bf53b0654c55d7364ad2800fa7cb6588b7280781da17aa1b8aecd243d1c42d0b8d2c46059151e68089b58866081959900d312528152998d906b67ac83ab18b2a838af72ad63c007d3656eac3f83814cf9eb984cda123a580df789781e84e017578614d260324e0626e104d4fa760ceb9b25694007ab71b24a602f0b9c04c0649c0c4dc209a9f7a0a1e632010000a367d0a5fb277bc918dbd25f04aeb68b0ba324e080090a5e0c9482646038c53b068dcf12b4a00421f0d96207c1dc6944137ac21000210d9633103011deb3cd56959074cc1058c58c6c80043968ab431938b957668c6e7c5fa0474091c8ec1001069007a8500401b2ac218b015a3cabb347013c0b80e313b0b4d054068980c53558a4d82b380dcf8bf408e812391d820020d200f50a006cb2d58502182b89ba659b0a80d14018a274139a059a880ba95ae429a94f9c3716808688159c01e473a04cee483cb7c00f36caec3011e1e515ad53f050e0123db98deda7c0a5fbc239b6587227d8d80800018c80e3121a221b4134a3c880b23a59c5a00791ce8133b920f2df24a5000f36caecf81808f0df50e162282d0bd3a1d8abdd118820897b19592ee13bc68a6766ab350edcac0855013c0b80e2d340980c293632b74313b1501a53543fdd25152310407a0a31e4e7f74094c82b,
  0x17716d64a98ac56731b9e05cae83781757ee6133a67ceb9b001bad9642e92e0bd2bcd119a5f07e1e8e60a2c840a1fec0d59d7f0aa06eb3f050f6a42866e03ad7c8d404003eb9c0a367d6e1e7b565cb09aa2830ad8791038c492944ec18823f5ea0070091d8f07a850042208d95d170179f0f2dca6b9258500610c1064a41e02074b4580700234ba2d1583416cccb20c2b6566e0b287cc94a2a7208fd7a801c024763c1ea1401086cb0d740bc885d1eff46905b9b904004318e06900163c5f980840a1d02444051fa2472801097d799b7cc94a2a72ea61842025031972c62ca49aa2830ae0b0d4f069430b5306d4ab32b03947032dac89e9d4b0612791129907a8548bf5531575cd92b4a0d910b2b78c0ba2e4d8dcf082875c07976db5b92801086cb218c0fc71051817040051eff06900163c6e300840a1d025e8281fa2472807ba81799b27031972c26a8a0c2b82ca1f32579c88a2a7610818b7f41975bef130aec3804426483f822bac0969b1ea1522fd0d91022483b04cea473cb7cb2b78c0ba2e4d8dcf082875c07976db5b92801086cb218c9307e476af21413532f7501781e4ed21757ee6133a67cdc1236efe0d1d0630efb933d64653542760ceb9b001bcd964315729341182fe297eba1f2da3f050dc123eb90e2d556620f6a4169d0a17f43bc9781f5fa04740960a2c723b216a41001059091c1767cc51afe0a9587a8539b6522fd003e9b6d9642e4a40cbfb955c1c3f05157c53eba8cacc8068d6b1e87a3800d956218f4431602b111a56711a02265085a6af66ab0a80d003659cc829140860abfc69a022566959f316d091bb3e74099cebf2e6912418809e12eb21701cb40e69abc6276169a0aeb32a0344c065206ca6ab149b14f0b65085419064d85065d0e011be580f948314c28a9d842066cb58f2a27a8c567054c55d7368ace52b4a0d910b2b78c0ba2e4d8dcf001096cb101f611236ddedd7fa002a8e0ba15dc8d20a58300800a4e020b1e278343a04a862239404485abccf4465c3d42a45fb159ca56944143ae03cbb6dadc94a387b1e540d1d37cb0832e870081f29062981b2200212d96483ec367058f0840a1d0247e891ca01799e646c87a8520a1d701e5db6d6e4a63ca801096c8601f4c6dbe698006caec1edb73beb227c6d801f0d95d83db61032b18c6c244058d01145be8dad387584800a1fe210ef576664cecd815305e6914018a2aa139ad91b263caa117f159c06e7c5b928325521a20d69085d01c02572c85c6e13b04cea473cb7c9294003e5b2bb07d313cf2dc128184d51418570586a7834a185a9836a5599581ca38196d644f4ea583093bfaa62a95a51656f181745c9b1b9e30e4afb1b01000031a81c6200843e5b2bb07dfc34a185a7e1aa60dc1056a559c1d44560713018a38196d644f4e92d3c960c3cb2293bfc2764c9cfaa62a95a51656f181745c9b1b9e064aa007d3e1b2bb07e475efecf8bcd228031455427358ace0b7250449043441ad210ba03804ae590b8dc276099d48e796f92528007c36592bb07e7f5efecf8bf5c5153b0b70cb96135450615c161a9e0d28616a60da9566560728e065b592583093bf81c622b382a62a95a52dc9411,
  0x1340b310ad6a9c0247b731bdb4f814bec6c040000c64f2143d5804b4c21de45cdcaf03edd7fafd028e0b8e8128d208e4760800c3d1cc14583480180190b52172a2e03cbb6d86c880ecc01c622b380f50a736ca45fab58f3ae6c5554bde48fd93801b2c75b05014692c86b7256e0975304a603d050f31900800051b3eb5450d1a1de4bc0fb75febf40c3d1cc145a382e3a0490b52172a23482391dae03c0800b7cb0bb2a8347418cc01c623d42a45faeb9b3de490995001b2c75b0501c0acc164adc10d6cc94c026a7de828798c80400028d9f5a357c6da42268ab996ab62aa0a40d038c4aaa97bc91fb2784ca99f316d091baff4705d1a4148bf4010e6f3658e8628058280e0502747c555070cacc56b5601a638048fd5237b69f02939b656b1e00439f8fa6cb115c86280501c0ad1f0494c02bad9e8288b0b9e7c38c938200209931741e6e95d73a90b00c87678dcf1ef2484ca800d963ad830140702b30cf56b54fc1438048faa53db98deda29035f02928ea9f636020000632790a1eac025f06132a7ec9def242aaa58d986e95c16390b00caf9a0a94c1e4a038c4e6d98dcf000d95b8619f0e5065a0c2b82ca1842062aa0a40d84cb4ab986608596d128e7593a54ad281e4a1fa18af9a8dcf016390e9442c030a94c00d9632dc31987b3b84e88d13c68abc0fc0854bf40bfdd23a049e828391d9f5c80800ab346c145834804268bb72b013c0b80e7f530c4ec2d341501a260314d562936094c82b380dcf83d42801b2cb280f8280e0534514be6890014006cb2ca0421f0501c0a68c46242d5065a232e82cae2b394ad283a510b00c2a532be6a373c0036592c65b8634a2777999db951101602781097c5c075e07c6276169a1e2f760bd0a80d1301914d129aac526c1299056701b9f000d965af8a0420a03814d1274605c10de45d6c1b2c80234b72b863344e8c0b821bc8bad836592b6594311890b6232e82cad902165b44a39d0e9442c0345bd02a536007d6c1e5fa297287206422b398dcf12b4a219018f2a66cb41f4c0c8e801096caf1740d05641a254068b4d0260314d5629360ace0006cb2d1450210501c0a68b4602ea56b90f99a003651455210b0280e053464cc4103eb54c353801b2c6288501c0ace85912f643b15dc2731041e34533b34cac9810a958d176e55fee9809e0f4141701cfea6189d86e7c00365147c2a90858140702b349f26031e98725a6d24184bac8b5992bacc36505206c29a90b9514f0b5c07941905ba19939e1f02953158ace6373c4ad28323a219009ea363ca801096caf174400682b21a54b061939e49e918f2a27a8e11915ea007009208fc763c1ea152b4a41bc0babf73099d33e75cd800dd6cae8179155b2b365206945487a0a1fdd702153ff3501d695552f91ab184002003164c7d738146cfadc3cf6a4d4c9781e614d13b48920c25f4ac995c133ec3c881c629d832569483781757ee6133a67ceb9b1047ebd400e0123b1e0f50a0084375b2ba05e45e688cd2f83f0f473051642050ff606ace92528411faf50038048ec783d429f5cef91a80800051b01c62007fbedb2ba05e6b2108cfc161a9e0d28616a60da956656cc86cb8800aa8e0685,
  0x179d949c0c26a8a0c2b84c3d441a50c46242d88cba0b2b641913f01490612eee42055eac04197496980e010b9b975cda2b394ad298e310f94902ef6d091bb1e6f9603048003643464bfb12c2b80f4231cb725038c8c718aecaa61a305ca2e79ea483097772102a832e870081f29205deda123763cdf2c0609095a5001b2c80d19040c3943155104159481b0996955590751330424cd9b2da251ceb1c62152b0fc7c080082c848e0ba35fcda123763cdf2c245fa0d1d05ca21c0207ca41824001b2c80d038c82b82ca2139061080180162dfc179149061b94f6fbc4c2bb4bac909922d038ae7c41974b25a0e0103e46090081e704fc42202d89cbe0f2c656c4a8d564e797a69289903650048e0280320a1c2e540892d701e5d9216ecf1ea162b394ad298e310036430480d28616a381a9836960c2956693582a62a95a5001b29e2b9f29908c73273cbd348f50ac7189050eb80f2ec90b767801b218079c2ce0b1e108143a048fd1239400017ab6200f03069a64231c0e0104c8c1e020772693c3bd646c41032554c353b1c62112586ca0140185ca8b80f2ec90b767801b2510c193507cca0b4e8500694cc855241a51e4405c3682474b38b40100103db6434404c98494a1e5bec718801b2bb0c1205b119744e22c810a832ccd96c165108deb0840cb55b1551159ca5694c7188748a575b4585d192746e78006c94c30113269d7ba244bd9dc2778d15db95810a9fee9809e2142c3d0505c0787f1cfba8169a04c06149b195ba3fa9862761299056701b9f0868808008264c86d05c5a007b6cf2df0036576550c123400f6dae83cb918b8f7e11c42dd9e19349e5be006cb1c62b32b609481b0f010365053ad03a5a0a00cb0d90b95153158dcf1ea330200006480c9a40e3108e2000d963ae4621e5df0d724b5bb3de4287a8cc0800019203269038c5ef24003658e11c41a42a565be21f0297d8d808000590806324705de42846bf9eb066d091bb1e6f9603e52038c522fd2aaa5ef247ec9e132a003658e1934aa189a129034a3aa0a94c1e4a003e9f2d95b9503c0ac410410014605c179147bfd22fd068e9765500375b2198f704ae592530035b975cd8babc4c06537084ec1801087ab71b219830e42c03051a42a500d0103a45080083fc607b6c264c5d079724821c796ecf84ca9f23562c8de828798c9ef24003658e1801921424a604133eddc882acebb4417578980ca6e109d832dd9e00843d5b2430c478287b521fdd6506ac0b38bd44aef403e0503c90796f955527d73be852fd93844964143b8e40140185ca8007c3658eb92106090eb81670fc147c8d4fae701001f576028cde8d961a9cf6a4283557a891f02882872caddc6e108921701e8c0b8ec135db6e2e4d3a91c0e313cb7e373c2aaa56e53003658e420c0541e480d286169f86a98370415a956707511581c4c0628e065b5913d3a4b4f25830f21424f0ea98aa5694f79242654007a3658eb92c061b3196763d2787550715ad57a8cd5ee53804808003f548deda018d5f19b65aad8aa83ea94a40d038c4e6d920a1d701e5b94c00d95e2e8a8500c05420d5e2996d0aa0e40dd6af729f8287d528bcd252068a00c513a0cce227,
  0x10b0800a8b7b894cef013bb4fa32040dce63003bbe882f3c4005503759fae6ac0e3fd96ab6421d8a007d37170ae3718c74341608832d945b003e42602fde6bd2fa202c2002a2dee2533bc04eed3e8c81037398c00eefa20bcf1001540dd67eb9ab038ff65aad908762989a30da0b8aa0b60f2e496100104c927809aecaa23318d4f63b421ddbcaf6b1c824716c001f4dc6b9d0dc2c0c839aa1c55c595ac958074c8105ab40cec436345671d00431b8d75c2b8c42c0cb47128979c2858be0fc3d1cc14590980bd2f8800a2533bc04eed3e8c81037398c00eefa20bcf1004a08cc6353d8ed084749b863eb60f2ecaa0086371aeb8361885819688247a821c8ed801f040057e8a05e28800a068e91afe6d091be581fa196c1e5d95400dc5e2e0843a0cb0244f21430840f784b15809c2435846d52139e7ada1237cb0d918801e8dc63298bc5628064858a055f8868e870b2178944d5de35b31d68da912402e1b4123a59c5505b079724b08008264f079115b738d0b834043fba232b70e969f8292c039f3252dad584205406df75e6290a2f3a58c714b133ab74ded722a48062f0f949765546bf9b4246f96000f46e3558ca62b14032420c24e029759278345a0728616595a0014ea24a1599e0e2dae0b25a8d0b838048b934364407008224b09925701e3c04d6f1f3ab81c09436b41681d58c58c6c8550715ed680ba8e4123e57cdeda7c0a5fa37030000632790a1ef094e122333b59c74eede38b608e931da104663028c03e525d955cf3d7dc995b1a68089a6af2a034a6a867cc5b4246f96000f46e35d8cc52f158a019603ea1c2c4505a178944b18c81033dd1e267120150ef21097d781f60a0878091c8ec100186a357e8a05e28800a21a147e865b0797264068e9765546bf9b4246f960010070370d862230e844194a19de17412014425f5e07ccc105fbcccac644626142c86d05c47c87a39828b00401c06c3111886224299c48057809c425f76d0d781f7f0a9def65fbce06cd44624cc1085240cac335044d28f2202c929772094010071381806c31118447c338900af013884beeda1af03efe153bdecbf79b05170366a23124205198210a480ff6065619a822694791016494bb904ae3901050e008038174b9361888c2232168b00e0e010b6b50d911501b071094b130f94800f46e3558cc553158a0192103cc2c12eaf1d4264c065d3354dc1400e66ba70bc48c502afc4347438590bc4a26aef1ad98eb46d48920170da091d2ce2a82d83cb925840041327c685d195b9601c5b5aaa037179d2c638a5899d5ba45492ecaa8d7f3ee4c7f532b634d01134d5e540694d50cf98b6848df2c001e8dc6ab198aa62b140320e2140524184f0692f9750c46242d88cb9902166cb5470f841f196d128e74ae590791034641f8f81001059091c1746bf82a566d091bb1e6f9601a3a0c1218e314ad2a2b3954c5522fd0036462707ac1897c1638c5bb1e0c120ae590d1920a7c00421b27c0695558535433042c41032656c39432da251ce83c881a3231c62152b0fc7c080082c848e0ba35fcda123763cdf2c245fa0d1d060900082b64f8287ba81e765270309aa2830ac0108823d18c4a380a1eea0,
  0x10d040117f94308410415b155109969481acc9c954ec307a1466ce5713e46a780980800752381c680e013d8501327bce0f1a1726033199da6e0a776f0a4de051835846d57ea4d61175b3646200833d1a4c65b270ae1a08022c20b24a448a9536045c02534b09c74135b48c410860b21efa33b1e168c450587c0a44bcc828a5f454875d60c190ef57609de27f1b02066711601ddf4432b305e78803d046631a9ec768423a4c00f87235d6c5018021e8c231040d01133da4da9135dac900b22a55c02571c81701e87a397688003916c8632118875d089b5226bb592016454ab804ae37a19d9b0f4740854429e3fd96696118ab87fb691d2600803e1c8d75b14060087a254880b70094929171bd0d81134b38d6c358074c8105ac60ceca575308e9338b61671d00401f0e46bad8fc620457024736e1bda8fc14aa838fb73ab5c87c0a1ee9400803e15c7e3818a981033b34cac9810a9581c7fba556e3004015c7b3152816454a92522e0129b022e3a09ada50c8f1a584474980200e46b98c84089e08596ab649aca40d13018aa76159a800cc280c451398f10d1c620843ad70d69195866a089b52248059152ae012b8de869672c03ab58c19d94ae0e405d4ab6a1f0286e091fdd0736e3f052ad8d3ee4cd01131040cf56b0d4e7b5211d26716c2ce3a007c391aed2632d8a2089b45582f45fa291416200290ef81fa32142c87b4cd81144b18d6c332040c71e21a21741e86d0573201da10010071b5d6c6833021e82c87bea168c450587c0a44bcc828a5f455830678d16042a7fb2d0ec51198c76840043200d731908111e008347a0bab0f01239402f03e00602f8843a044544eef7b3b4ca880b0800a8b7a094c200783050c2283446242d505762b5c88cdc00d5632d9241a7e8550aee419752c180e01126b00d964acdf40bbdb4246f9603e524aa7001097a3718c4d0cb7f02624a1b5223b4088cc04805afb00474b38aa0e18fad83cb92584004132783c88f13fc685c1a020d811195b874b5013c0d4e458070b80e5b5a8c4d4a80d8a80d179d2c638a5899d5ba45490ccf4273735046d76a8a4d8fb9332842c41032554c3539ed482d3a14084a767a8e1ecd9697d32954e07ca4bb2ab64620084bd1b8c62b13432df0716d70592d4685c1c0245c9a1b22039aa7570381b26f6d3e052fd1b8180003193c850f784a7091199d814601f2939e7ada1237cb0007d3d1b8d72f15858196a8287e8c21a2e142c6007e1af95fbcd7a5f44058400545bdc4a677809dda7d190206e731801ddf44179e2002a81bacfd7356071fecb55b210ec53136e1f4272095c72020a1d70d91198c6a7b57b58e41238b6000fa70371ae6e16065b21c55c595ac958074c8105ab40cec43636d671d00389c0dc6bab8c44016065b66712015e0271097dda7d5e07c64085fbcd828b1b9cd1189210286007852407fb077d105e783504600945d95446631a9ec768434a3c880b24a5dc82523a4c00e270371ae6c3110058196d871571656b25601d320416ad033b10d81134a3c880b24a5dc82571d04d6d286344c6d91198c6a7b1da108e9359c755ed639048e2d8003e9c0dc6bae0dc2c0cb6516c00f90980bf79af4be88,
  0x1ca0a4de0080381aec83e198a843cac59541c580755ac95ab40c81036214c6cb7f0aa06eb57b94466323a4d671d00401c0d73f99887946198e3cae0e405d4ab6a1f0286e091fdd0736e3f052ad8d3ee4cd01131040cf56b0d4e7b52142fe55c93e46a020031e48071a3d850f383bb4ca980c8800a9d5f094c26007b022a5d5fc351abf452f500e613100143804bae7ed39990c803d1eb78480c00b6dfc0b1ca32e216018146023318ed08716c23df89b82ba66a5f4cbd53f0751054a63f43001b8d75b9343008bf834a77f004320cf86bb198254285fc40c59330d4efa14942dafd741fa99019e0d4f6716c001f0ec6bb195c621864d8664081fdca676500218f86baf15e622130c20676519586aea618e3d019e1fd4c313b0d4f6716c00218f87635d78552102324081b9fc66717809c580777d105e7800405d834184f03ab58c2c59caea61a18701661c5b0b38e80218f86baf0fc653110986711902058071b9fc5e787841a013c43b1446631a9ec00e46bb04c64218021a62c87b4e17a73604512c635b0c010c5e1a0ca4261844d2ce35b0d601d320416b1833b355d4c36b4e042a3fdb61c2c80d1216f831b15dc2743419e27f1b021fe77199c4580718ce59b2d840ae0b28610818aa8179d4526f1a9ece2d859c75da65100144a611198c010c833e1aec66094ca17f94308410415b155109969481acc9c954ec307a1466cf91a80800c79201c68f6143ce0e980ca757c60079757ee6133ae7ed399b7848db7f232e2e590ae83cb925842fe09b824d605f4cc1d4405180a4de8f7e26e0ae99a801e8dc6bad8ae4d0d062e04306005201705d2c00dc472303008b8d70c73c80ba9f2da3e050dc123fb94e6d638b6000e46bad95e7a21022b81c55e215b90169d0a15f3edc15ed639048deda7c0a5f77163e39fa370300006324caf1e4282e03def0930b05e2674e121d42612015cf3d67cc50ef21097e1a8d6d091781f20029bf005fddc876760a09201705d2c7809469047e3e1c8ecbe9983a880a301198c6a7b1da10e2d847bf1671d74cd400f46e35d6c92268683009b8044dad034a3cd6c35a074897032041631631b20cf745507202ea56b9000f0732f96cb257249187d268e0401ab808596ab669b4a40d15018a274139a05988550715b9157c6da42268e39932b820ae132a2aaa4526f004320cfc6bb398ebe430831ccb7f0a8c410819e4cf741801e038f169a04c06159b5982165aac5e7529034a39032b24526f1a9ede2671201446630035d90be5695041910818d9667ba3f85501c7c0dd67e0a1ed482d3a195927d72001e0be569446820c8020667d1b9cdd8271801ddf44179e00101780d0598f14bedcef96d1f0286e091fdca736b2b838abc41ed482d3a1401aad8d14d5c716c00218fc6bb457c862a0831c731801c6c08179e0667d805d1d82733041def632b19118736b41681d58c58c6c81a9ed671d7899c48051198c010c6baf9568616083102c87bea178945058010c44218d862c390c18014805c174b46bf9b4246fdfd1efc003d1b8d75b15c9a1a0c040117f143ce0ef79226032c6b0a757c60079757ee6133ae7ed39997d33075126e0ae99a801e8df6bad8ae4d,
  0x1d09354506cb3de48c6d88773c5bd7b34da2a03144e827340b31ef17b8a4de353dc4e71199d83c941529b863e0d201f5d40080b5d6e8b21e5b56f9af801aecc632dcf85a2810f63ad266b9f35f63e5a0fa14fc29481b54ad52eb253c52273870c7ca274669b45406139a0526f0035d6e8b3e16c862dd7cae082b6465a132a2aaa401067035d8e8b3e10f2c00038dc06327e0a5e4287dc99eb237bed9882061ca2082b84c3d441a50c09281849e89f35f028c0a2744baca0fa14fc29481b54ad54f14669b45406139a0526f89ce000d7631f0b64c16eb800071b80c64fc14bc850fb933d646f7db31040c394410570987a8834a1812503093d11375b07d0a7e14a40daa56a975916b56f9afb1f2ecd368a80c513a09cd02cc7bc4ce2402884bebc0fafde6051808cc629378d4f6a78a44e70c1459f5d40080b5d6e8921e5f541d2ea157682d21801e5d5e260329d8493d40f6143cc64920c00b50f54fa55385f4ca6e0ae18f801f0d75ba589a43d6aed09aa3003cbabc4c0653b097b0a1e632016a1ea9f2fa6499a60ee7937058ccec1e4a70c7c1a40003e1aecc632dcb443d585d230046905bc24045fc33a56ee8d1efc0a94db73d73120be990035d6e9c4213439aa14bf46efbcc018000518001f0e06b9348602d42e8bc4841055cf3d40bbdb4246fc012017469041001058e42c030ce95bba34ec25ed9d42e7127a247bf02a530ee781e4a8ccec00f86bb318cb72d13019a65d17890820ab9e7a812e368481a0237cb01f29001b8d74e2103819d2810365c0f94900150c00d06f00b95c00dd4207029a30aa0de0812e3733a1a0237cb01f290600617cfba66a007b35d248426070280cce8000e37018c9f829790a1f7267ac8d882061ca2082b83e8612a37ba809c0c4fc04969b028c22738003e1aecc6324c99a216c465d158932042a20d32e58a18700225076627b421541bc1025c6e67434046f9603e520c00c2f9f0ee790b9c2dad5501b52c2927014f06947128a0b6232e50c389aa2640860d9765df5fb277bc90aaa953c51d33589ce2333b079282a5370c7c1a40179e0faea86be59a6d150184e681663de26712014425f5e07d7ef360a2c46631a9ec526f00405aec75ba2487970ba46008d20b7b3a0800b74ae0b1ca3df8e99a801ecd74921098170667c5d175b46c9e560704804592d0448a008c1683a0ecf304c19b75099cf3d40bbdb424003d9d0de6e249084cce808264f08916342e0e0122eb60d964ac0e2cac528184bbb83e5e0046124852d03b380f2eaf0beba4c54d0415003d9ccdc4921100602666d9864084032a67621b022694791016494b98d8ae412a182ce3a0a25f26b694332e8bcb326570415c26545554b1abc7d7391d26f54fc1d44fd1b818000518001f6e06b9348602cc1a04c061663c566d80655982133b2996ab57070a40d55c64a2ad7899d9d8e56e4448051097d781f5fbcd101643be2142c1198c526f1a9ed828b87a39179664cae082b84ca8aaa9004320cfc7035d8e7c21e5c42cd36b2efa2a0309cd02cc78bcf100cabc5ee67638a4de353d801c0d76422cf85421e580c27340acda2c03b3042313cb2d562f3ac08545206bfdd251521e8287f,
  0x13d91d26776f18d906d682d03ab18b2ce3a008135d7ab6558b01c7cc421de4212faf03ec1410f012391d820020dd42a838adcac351abf4502c7e400510da43f43054a63b4223df8006bb3990b757208a82c0f6ac2a8578a04b8de1206808db7f374ae1d28a302e1601a4486191d0011c820f0501ba81236dfcdd2ba302e1601a4486191d03002091d8e0123d413003edf99af4bed21108322d18d0ed088f7e054a60b1fafd14400510da43f43001aece642dd5a54cac3d441a840ad430282ca128186108127a24baca0fa14fc29481b54ad54f1489ce000f86bb318cc42d9332928820ad85b884c3d441a50c09281849e898f27038ddf8294baca0fa14fc29481b54ad54f1489ce000fa7c3c9aecc2d932ed0a5206d3d9754ad52eb22d6ad9b9626e51e632010018f27038ddf8297cb68dc1239b595c1c7db9d5ae429a94f8d255b20c576028c0e2d853c5000d75b90da5aa0ee793b0942bb8b6b27b0a12dad7aa7e333b07929e632010000e377e0a5f2da37048e6d6570715ae455b20c57638b61f6e73e3480a300035d6e4d21e50d6c8ca8980c55560acdaccca0a4dee18f99d9b02153fd9662bb405a4006badcf84369491ec28636c5e6322dac805a84b6b5ea9f26651c31f28a91f2e63d050feeb810a9fecb315da02d20035d98b73e10f28184bac92b0249e88b5ab500698f2a51c3e11af83e853f9489ce1c31f33b35f2e63d050feeb810a9fecb315da02d20035d98b73e13087940001c6e03193f052f2143ee4cf591b1040c7549532af7db32656c3944105605180021106803e1c0d73e1989843d7e75ef2442e718db10ee78b6b55406d4b0a49c054f148ccec1e4a0a94c1a4028a90f4143fbae042a7fb2cc57680b4800d7662dd3e7c2610f29a1669b60c2b1501a0b2b139ad91953eb9df42984ca9fb272aaa58daf4fc29481b26eb552b54bac8b5767cb68dc1239b595c1c55c595ac958074ff94320416ad033b10d8851198c526f23a4ce2d853c51671d89ce1c31f80b4800d75b98887760001c6e03193f052f2143ee4cf591bdf6cc41030e510415c261ea20d28604940c24f4507d0b3558540694cea2e038c4f302a4945482dd71e8287dcb81461139c25d649f8529036a95aa9e28007c35d8cac3f188b64cd7ca2082b616e2130f5106943024a06127a283e859b96798c80400038ddf8297db9ca6a5028c22738003e1aec64f258fa4ccba9d85b828036132d2aab000fa79334a44c03659dc84d525b5a9d8493370f6143cc64f5bb00800071bb0d4efc149401afb7394d4a7ccab24d626034265a55560acdaccd5b1f2c1dcf014602937c66760f253e5b46e091cdacae0e2ae2cb00ead5a0b38eab592640819d886c42b863f016911d2623319c5b0006badcc45a21ddb3a85ce24e029ed093544cd36c18562a03416562735b232a7d73be85309953f64ef792155522937c4e70152983480f96d1b824736b2b838ab8b2c03ab5682ce3aad649902067621b10ae18fc05a4474988cc6716c0773c0f2546676006bb1d6e622d10f2c0b24a5c8a8f72094d01171d04d6d236b12182c3304216f831b150c1645e59139732b308e9370c7e1e8e00405aeb721b4b3a85ce24e029e,
  0x183a60329d5f1801e5d5fb984ceb9fb4e66de1236dfc8cb897d32f54f814608f7e26e0ae99a801c8dc6bad8a24d0c022662164cad96ab820aca40d84ca8aaa90041998c72870c06172a0674ab80f37746b7d521576600797578980ca6e0a5f4c801aeba4e1343814d2e4cc71e57ed2033c76994400512985811586a357e8a200287e86219016c1e060057254058e42c030ce95bba30a94034045d9303e46096ec633966f0413bd6decd470342bb8a3b54b0620aa149a6c940c1198c526f1a9ec768447bf2273827a813b0963c91f235010000e34028c000f76ba50b44c0e708349f882861d1016c185715984265a00894119aa2e0c01bc244805dbba3469042a38003691c840e0277b9331c795fb480cf1da65100144a61604561a8d5fa28800a21b487e865b6e846631a9ec768463c91f235010000e34028c06339149bc00f76bb30b4502604811bb01044960f23ae03c7409aee427971391e8776f001f0d75b1406012046eb385bbb24f48cdcb21366835d13532da12179aadf2c06006152806b6f1b2787c8c120105ca8112583c8eb80f1d026bb909e5c4776f466764f503cc645d5e260329d84a6e0a2d3a14d50f591b7664d01134e36ae0e2ada86e091cdb8716c2b5c87c0a1fdd0fc14bee4cc41030d4ec7923e46a020001c6805181ed48cf56801eee56bad8ac51dc27099974a0613f0a49e91481b4197552b54bac838042d6654f1427a818f247c8d40400038d00a302eaf130194ec25370500469eed75d1f4ac1e0d05b6e040d9403e460a00c24020b950224b0791d701e3a04c3a5a5dc84f2e22c039c9362bd856fb404905181748c0032586f091b7b36ecc9a02269c6d5c1c80ba95ae455b50f81437048fee839b71f8297c8d4040042bb93b09038d12c187b0a1269b79d94940c028c0e2d83bb791efc3da919ead7ac8df72627a8d9b2d840ae0f296208186a700411aec64a168a24cdab0d7a8031c78700986a347a3d2002819a621b487e861da1001007c35d98c65babcb44c046d1745e242082ae79ea05de006db5d3884d987977215c92dc93608585eb2383ca53b0969c6d5c1c55b50dc1239b70e2d856b90f8143fba1f8297c8d40400038d00a307dc99882061a9cf6a40d96400f76bb196c5728822c200018d40e347c0a5ec287dc99eb2379d95882063caa102b83cb1942166cc2282d88c413c1a82de1430226a700a3089ce126b051c31501b52acd4f14003f1aec861254afb2089a51e6b48110170b461252e3e053904a4143b85c0b80f38f7e7409aec98792491d26776f001aeb6361082610d8e210ef21097d781f86a358282200297f771e0247e3e1c8ec1001058e42c0306ea032550a941741e0d011724b0e914768447bf000d75b2ad04421607823af099e492757004804e03204496b80f2ecaa180185c720a008247c3e0510e86233191d26776f18d906d682d03ab18b2ce3a008035d6cab200501c0cd692424023c04c224b3ab81701e7021576881198c8e933bb78c6c836b41681d58c59671d00401aeb65590c1d430104c9211259e026b80f1d5c0bb44380f8420538e824146c330e897b3b84eeda1bf85501c7bc4cec1308900a87790fd12212f88cc635,
  0x1553226c50aa0b4ee2f392bdcafe151ee9234041fa9d03a28dcfef0a6c06ea63b02b59acd96afeef081590ecf07872dea0a0a404c9e27370ccf439419d5bafbaf00c5e0ba5a35f6008dc11e8e26e3558c189f4d992aa169d0a15f3db99f0297eba0fd733eb90ded7003e9b8d5632d95a1866cd992aa169dca1577f0a8f74a4405a06cd57b2916c73304203757dd78062f32d8c174b46bec00f46e35598c65b218c4186513e342e0900a32b70892cb1c55c07904155bf19025c0791035b95d9543e5252c4e2f3a63c910abb6ecf9d02675b04c00f2faf534194ec25330473cd001047bbd1c4d52e06582df841c0980c27a818f2400411eef46e12832df0daa56aa7679681c57cd065bea387a55390838130184b4c1701e615da102a83e29656f181746c9e1f2304aa0756ea9627179d13d40c79217d7a9a0ca761299823771600823dde8e26aadd01c687c20e0a26792d36a60da4830a95aa5d645a0715cb21a02255da1d2e80208f46329106580f715226cc3920170da091d2c0071a210c62227103cb925aecaab7a804004180184c9e152803c891a1706809195b874b4580716d6aa80da9d9e575824830977707cbca387a5538840ac20e04c06205724b4c1701e6160ba84ce99f20de0172b9d5baa589b9e69179d13d40c79217d7a9a0ca7612998200208f77a389bad5c5d650b4f0ddc0224e8c0ba374850e0e132d66085977d2a9d8600717cd88767139ba23378bce8174b46bec00dc6ab216c7a160626c1e5d93173a9090082a500791000b62106c200ab80103a5d0f96d04152d62d02ec4951d4b1300421aab6502103559a6bc4fe63ac8d811013c0d4e4333d2feee43b38e506006aad8f42f0c02a6c1849e912eb241974b5992bdc0380427f0036508d93c3e462eafc280309009cc260b950224b0791dd73f42bc5701e3a04dbc245dc84f2e26dbf9c933465c413c45bcd9d33547bf0eede4aa71ea9f00371ae512686266297cb69f75e370498f8e39b59fa37570700c0056e4006327899de42855e2048057bc250ef21097d38485e07e1a8d73cf57f7720029b42421d9dbf0060a08174b4805c7809469047e3e1c8ecbe997aa7e0ea2169d19ead028c046631a9ec768438b611efc5bcd800dc6b9449a1804f1052fb73be5b47c0a1b824fd1b9fdca736b01800ae0e00c64adc83c850f133bde12abc40900a9c0ca1de4212fa6578bc0f9701ec141185763c04c351abf452126c391d900141601822fe43690fd0c152997d32f54f8b4e87b520146023318d4f63b421c5b09b82801b8d75b9449a189b358e41257070deda56e41f0297899df75e55e20480563e390ef21097dfa375e07c0c0060a0806321e025e42886a357e8a1c8edef0920028117f4e6a886d21fa196d367aa7e0ea2169d19ead028c046631a9ec768438b603a5100371ae842893430179b368dc127c0a4e6d67dd795c1c63e395b907e8dde26703001578812014063243bc8425f790a1781f7bc261a8d60a0939b3200297f771e025b5bd1f8f8723b044cdcb215d07887677aa7e0ea2169d19ead028c046631a9ec768438b611efc058e43a515c95000dc6bad90851268602f361abe26c020031e48071a3d850f3,
  0x18d93c3e4609540eadd4cc114b138bcea0f2c51c4a282d89cbe23374ab0400e26ab2d84b75ead5501b2d0394f0b2bac1401a495e13f0d0041548a22c1321ac17b0a1eb2379d95882063caa102b82c353c1a50c089a9c83cb147128a0b6272f88cdc00e26ab2d84956086d52b553b3cb40e2bb7d4b1373cd0b2b78c0ba2f3a00469aab751250bc1e6f8144a6711981e0275f07ddaf55ebc90d46779f86808819e46e731801c4262199e8010e6ab00d462170b2ae1033da4cb680043a048635188642ea32e4b80f40054c34642bb9065d0b945be584b06038040c66926b00d964011a732dd285e2b879be010690c12384805c2803058fd1eff0b95c800a6e4d886880c955741e46bec5a743da9000d5642e16c511f2065f1216b2af915890b80ea2678c4e6a60d8d810a95a8d4fc5a073b84e592d3b5eaf1338700886c38900a1f2f225e62330212c4beab15d600a00a49fa5557834861b2834844900b85006d19923dfe172bb726c4344064aaba0f2dd0c091f084c427370ccf43941a35f6a589b9e69119b8b4e87b5233d5ab990436820071b5590c64a1b0c45e288fcd8b52d039501b2c9694ecf0e0112a9c2bac03e5e2659925724258836500a00d6e860b8e47c0a055f8868e870b01a3d85e24780944bcc828a1da057d80789fcc7811b02202781a9c85c07189a85406149b1942166cb5470f840ae0f296208192aa61a9cf6a4169d0a03c0cb7cda912402e1b4123a59c4c1139b8667a1ca0c8a9246bed4b1358c71cf3463c90bebd4d0653b094cc1001047bbd1aa3c0daa56aa7679681ca387964b5083807008954e15d604b4d87cbc4cb324ae484b10347a1b280f01214019047e3b1e05c720abf3c6b67faa438590b462dd0c89ab8fb1663ad2b71a39419bdae8d7da9626b18e39e68fbaf31e48031797d7a9a0ca76129982436826d4892016474b389824549065be00823dde8d5280f0ea2eaa1481b0375abdca55533eebc0317801e8d5631fcc450aa0a5fae87cd7cfd733eb9000fa632b4dc50c68a5fae87cd7cfd733eb91595a3162ca36368cc9b8df66cb6102b83c3941488d0ba324e080087e86079296c1e5d954ded758c722f3a7dd798f24018bd732036a44900b23a588a9209924f0133bb85c4c13ab7401047bbd1aa196fd505e7257b9468083f56e07451b9fde17e058fc800a21a3a1c2c85e251357199e9f75e018be1b4136a44900b23a588a92003d1c6d563188a03ec5abca98469089942167ab592aa0038daad0661447d634a0ed0223302fb00f1a718eb5013c2b71a2e039fd4c313b15308ca10b25547b520b4e8934d940844a6f89cdc333d2c638c79217d7a9a0ca761299821b522480591d2c45490fd0ce18f95cb21a020748a1f2929e16cd96c20570787282911a174649c100103c94b60f2ecaab99004c9278099ddc2e2609d5bb179d00208f77a371aa196fa60b8c12537c31636ee2c01047bbd1c4d560f1504150fe090b4f40bb0aeb00ddc1256321d9d6fb92cadc224e8c0ba373e05d2d1afb52c4e2f3a63c91bb8b00411eef47135431632e06b7880e30449d181746e7cddc5b1e49179d00208f77a389aab70c6e6e01a7e90ece006ab196c920c0401563,
  0x181282911ac4a9627119b82eac3941801aac65f2d88436a9a1738934dbdc684a06018004d4f81466f49f13d46c810c2306cbbe9554c7ea72b46c2f390d010373fbc04eef330880a2530b003edd2bbb5eabd79058068665054a00f2200c5e213109cdc333d26608e79a16d7119aab36611416c4e23119b98dfe19a6874b458b928e18a80da9e16a589c1e1c9581282911ac482eac3941801aac65f2d8841b1b28e102b270320b2826a7d842025a6de95e62c99259c7d3350836018bc1e446e95c2c030a9400118833558cb656968381b0c0286c4b085c1701e0d01176550f94800b621070320aa6a8e102b270320b2826a7d84207a5798b267d335ba570b00c969b0ae6924186fbc52eee420d9594d018bd1afb00419aac65b250c61c0c029ff006f66920170a68d1eff6e0d91afb00419aac65b2b5081c0c0286c0c27a8c969b840ad255382ca1ee3426a7d842003001e95e62c980a367d334062f4cc11cf3400419b8d5632d95a840c0d816474b12522e2b01b2b445492c638006aad958630c02a9a0b23a58929171580d95a314d9933e56b35f75e6ebc1ea9f41054980c42978325240bb0969b0f01124fd018bc8a9258c719b308a0b6271188cdc3a5a2c5c9470c5406d4f0b52c4d2b0250520011b6ab197cb62706815493b8b26cfe151ee9303a2bc29b01baab59afbaf00c5e007a371aacc643197cb6310601536adbc29a7faa406ea63ad1b522480591d2ce29f41656515511524b18e336611416c4e22a0a44466ead66beebc031780236f46e35592c65f2d8300a9f43d441a84565430b5306d52b52d0393f012bac124fd0ddc0b2b70893a302e52c4e2f3a00469aac65b1081589ac82eac43aeadc940e0104c92e54b9e02648059ddc2474b38ad2bf79a202c8b639982065c4a8706112732d5718171481b1bbd4265455548e50645491d5bb119bc5e74006ab1d0c622860a3eb6acb804a0bab39684434743ad2394191524bf79a202c8b63802350871355408633da4aaba0f06006b9d485734df7885ca284ac870081bb807f0457c3235f611274605d179d00235086aad94042055642e8f7fa4486dc1203002db2b02470006f2302a0acd5a4d76b00439c48633912d3523fbadf029815a1f76a199e9fb27179d58aa829034aaa9003558e8632943120d2aab0a6a866085882065cbd932b61ca2242d821c22b1284c3c969b515c925664ae062337003d1c4d5632d8b050b3284940c820f09ea07b0a1e78126a7000f4713558c95286041a535415758c41032d82c391135380079b89aac64a94302297e8ddf352030018b23028cc00fa7a9f8a0028466d0b9c49a6c940c27a8e102b82ca0c2be7b8d184204e0640c0062c8d370826a7c0a337a3299b308a0b5ba5789c460f0e0b00d414863de8b6b80c956342e5d07a324e5cea42170018bd330473cd223378bce81e440a941025c003556c8631108360a6555815a921a2d801f5f98044051299de02776bd57af2109887283003b9aab943852fc1b54ad54ecf2d038aeb0495994b13003558cb651250b1720716d64572ca58301a7e801aac65b2512458b30a1eb2379d95882063caa102b82c35ef094e06536bd26a64bcdf2cade302e,
  0x11a0201559819e46e7321a586007169d0a11110988667a1ca0d430b5306d52b52d038af8684ca8b2b78c0ba377a8bce94b1300389aac75b1885c96b69faa43139be05236043eedd01a20d4fcee13bc4ce240288cc0be66b1550ed7aaf5e45206a1b0421310ccf45554bf64e006ab1d6c6228446ac0aac90d16c00f8e506a185a9836a95a9681c57c342654595bc605d1bbd45e74a589801aac75f2f16ccda91fdd6f814c0854fbb740688ee13bc4ce240288cc0be0fb051642051051b0c16315510b7c3b5eabd791481a86c13fcee513a0b1be63bd9aed70fa10bef8e412b2d7ae18f8fd0c213109cdc45491bdaeb18e30dfef54f95552fd93b18d800713556e4d5a0715ee556c5cfc1459074faea5ab42002a36045fecb55b20d2c2819e4c4df1801cf6a4169d05f7c28034d76b2aab21f4266085c82565af5c31f1fa196cb4719b0a6a864cad8820820f04e6e22a49631c61bfdea9f003558c4d36040cb6833da50ef57609de2671201446605f0d88696319c9de7e1a02206791b9cc600717df0aaac3da905a7466086374828599972f50c2cb2b4890b54c1b8ac4a130f54c3144fb109884e6e199e94b1388cdcbe994aa71932b820f1ea9f719b000d5632d89ab4ab9aed70f47305164549001c4d53110c5c2c4b2388436875ad7f7935044dad05a0756717560715ee53f050faea800a9fecb55b210ec534b088a9258c700102713558cb63d18ce4c5311b10c162803516fa2aab21c2c66086168c44bcd972f1f4397c36890b486888ac49741e513ed6e6636a44900b86d05732023a588a9288cdcbe994aa71932b820f0a6a86208186ff7aa7c00e36ab189a6cad188e4ad33336611416c4e22a0a44685d1927040043f4303c94b18e4466f179d3eebc03179b522480591d2c454904c9278099ddc2756e801e8e36ab196e6648920166cad2b4cc474b188e4e2668fd0cb67da55385f4c932cacd96a8e1ef21442056f71e11524b18e3eebc0317c1e52c41030dfe00823d1aac61e07976555c92c3003080082a500791034040fbec2e39055dd7c3621cd8264f8d0ba32b70e968b1721ca0e2f3a003558cb651250bcfb2806ac41401a14bc1929235f6e79a05c72006a9783e0b7dd8815674297832520f010364407008224b5c079768846bedcf34003556c5e218702536452f86c4005001aac65b1087d0e1e3d85105943ce44007a35586ff164351b0b7c1001486a310d17033cb02ae30038ccf40087354d4621f0b858df95b2043043832e5e4b4dc485a920c456250987a5e0695c0a899a516538ce5119b801e8d5663196e62391c95a667dd78062f1fa1800f471b5598c65b988e42879d95ee3c82c349a992f37d2b8128b28b2b78c0ba364f0f91825503ab754b138bce800f47135598c65ba899a2165af592aa61a9c00e26ab316e5165028868520a2846605f601e34e3fa98a98465084da9164aa8f6a42402ca18b23a584e6e199e88a921fa19c31f80dd400f471b5598c65bab0c472b19431ad18d1bdae007d38daacc632b47c6691bd26cc41032656c394375e10415a082b0951a14bc817613a921e02249fa1b1b18dfe19a6874b458b933660a3864505aa80dc4e23078729e1695,
  0x1160900b0b46225e623300fa1cbe1b10d10ba0f43682b99038982c210084c4c74b00210d5622d9835831040d77933da4cb6a43af5e2671201446605f2d0426222a4a374850e0d966688cdca2a77d0a5fa37030000a337a3fc062f7cc95842063a5801087135588b66089ddf6e76bd4c6c528a9df4297e8dc0c00028cde8ff018bdf325003c1aac343af6fc86b63bedc63ac1aed645493e852f992b0840c74b0021cfc7135588b9280516f6c31d610ef235dad781f87a39828b210d88a927d0a5f325610818e96003f1c4d5622f96c505a07d828b5f980840a11014828d1299e182c7809e16f876bd57af2435b1df6e31d60d76b87d09c82571b84ec133c924240270c7c7e8607928426222a48eadd7d0a5f325610818e96003f1aac45b94020835eb8cccb64184c9f1a17205d9195ba55621d2d3d64692bc1621ac41028e24c3944505b0415c4e5f079629627119bc5e744d3631d2c00843559666bb82c72be1b058064344064aaba0f2e4961001054a00f22068081f2f2102a835d179f63941b1d2c006aad944944007024838928a1b1416c10571397c1e58ca4b1656f181746ef5099529627119bc5e744d36001aac74b5ecc5c435de512f35f558155921a21741e5cc81c496139b8728322a48ded758c710eb450c2d4c1b54ad4b40e2be196ec184ca8b2b78c0ba377a8bce94b130035594c74b558155921a3a1d6b5fde4d57b31258728322a48ded758c710eb450c2d4c1b54ad4b40e2be196ec184ca8b2b78c0ba377a8bce94b1317df04e6e2aaa400e26ab298e963a143042c6f98ef66bb5c3e842fbe3904acb66b8dc276099e49212013863e3f4303c942737115246f6b9d5bab18e1555309950449d181746ef5179d21d68006ab1d6ec1a93e052c5541fedafbb71481a513a0b00e2fbe32d9a31398d81101a20d4fcee13bc4ce240288cc0be0fb051642051051b0c1643e84e412b863e3f432d982e3709d8267924848040f5a42df0ed7aaf5e46362884c427370ccf4756e95552fd93c265411274605d1bbd45e74006ab1d0eb49441056c25ec1e580084389aacb5bb3624a267c505aa60da55831397aa56acabe30d4e5a070b92c508895f0c273729627119b9555309951656e6362b8dc276099e492120103d6811274605d1bbd45e74756e801aac75b21d820717df0627365cbc6c08890b46a7e8ac49dc2751069e26750c2c48055306c4660169d152b54fc057ccd28444b56f4951d6e4a0d9104262139b8667a52c4e23372aaa6132a31b157af276bd400d563a1c1eb4398d81030038d4fc2d3a3b84e5088bb5ea6362a182c8b7d3c4cf0e160bef82402c2d18cb97a25e623300f8151216afaac411fc56240aaca899ea185a983643442a56aba0f15f0c5ab7adc941b220380413249e0270da0ae6407770b896811274605d1bbd426545554b18d8954e084c427370ccf439419d5baa589c466f179d001aa4d36558155921a3a1d6b5fde4d57b43b14c49617df1972f890b62b125133d430b5306d52b52d038af865bad04e6e1ca0c8a9237b5d4b1358c7223374aa70aaa984ca8b2b78c0ba377a631b22f3a00389aa4d5a040cb6833da50ef57609de267120144660779f97d56,
  0x16108076366b08ce24e0031988b749158a0270716eec595893538d611801f4f8793312a563d3a4f4147f0a8fee5819e55c1c1801d5b91179d5926b55e20a40d13018425f2aab0566d5e69c5bae66652034444bd8b40e7709cb2b126a7128184b9f6142c879ed7e8a86a34800a21b487e8679c89f32582ca10e7a61081ac23148c400c6622dd247c2b1404e143dba4ff6d7f0aa033c76996074510015e106129858115048ec70091e8f46339066999bc1269cd47032dac97e8a2002886d21fa186a33118c07636148c5ac23899bc01047c3c98cb74ba18f8503ee4dda6557b0c400531b4c4a61604557a80048ec70091e8f419a6269cc633966f0547032dac92c184a89ddef644059cb4245be97e8a86a34800a21b487e8679c89f32582ca10e7a61081ac23118c07636148c6266f0043d8cc45ba48f856281ee12f61427354f54fa15dc1dcf16d640f25358471939001e4b74b934e6677809c4805769f4425f19021781f1b9cd82821801c7809179d4723b2903410012aab01ba816eb999940f96cb40e41bb4b2b126a702a53058fd7e8a2002886d21fa19f3256108046301a8cc763647989ac23003b98cc45ba54f8562809cb61ed41681c837696562940c03002978182476a2e08e012cc9c8f50430c9b003eaf61bb5eabd7918d8a152982c7ebf454351a400510da43f433e64b059423cc513378ec6c2918b5846006330d6e9243958a07a9db5846008c9ca70d611802266f9ab584600749ba3ad611801666c8a35846005399a0ad61180136637e358460047989bcd611800ee606c35846003893926d6118008e3c4235846001d8d8f6d6118006a3337b584600148c4c6d6118004630183584600028bc46d918b545e006b08ea6ddd1a17385b5c4685d19270748a1041854a60f252d8c05153bf46ef71a308400600316460519bd0790550a4d364a0613d47081b31d2c4d3645e74e79a266080317801aa2f5ebc4ce860b0900a8b7d225e623304396ebe5a2e03ce3dfaec9879248480411274605d1ba428604940c25ddc840aa04b8152803c881a7e884c5179d20f18934dbf46e06000146603179454ec21031646f41e415424a0613d47081b134d8c74b001aab630085932b66ab2083c2a035eb2329aa18836289b9966663a5801086a8d800051981c6ef47fbf106c21000c5ec74b0449d181746e90a1c1b2ccd119bc5e74b61b144dc008435588360e2bdcaad8b9f828b20e9f5d4b568400546c08c0cf2ff65aad9069610c00e626f8bef85556331947b520b4e827372c6383f431aed70fa13904ae18f91524e3709d8267924848040f252d86c11274605d1ba428706cb334466f179d1d5ba0084354a26e45b003e421b2fcc02202894cef013bb5eabd79218e4ef3f0d01037398c00e2d3a0bef8500695758f2143df6cc37fbd646535431182213109cdc333d134d8c74b32ccc00843556c360819ed2633938d0265b40ccf51ba428707119bb2657041e31d2c7b5240cf230038b4e8500694d502fbe15758f2143df6cc37fbd646c460934d8273732ccc00843556c863905916fa44bce1c2c5f0da168c21a207c815d07a1b415cc818e960038daac85b218a2810b21d7a8b7d3c4cf0e,
  0x12624b44cd5631d52540694d084d499857684493e5ccac0e2adc67a0a1fdd702153fcee67ba3c4ce2402a1de4212faf03ec1410f012391d820fcbf451001443690fd0c812e2484ed61188c603b1b00200b7571f0a01b3f4ae082b64646132a2aaa58d5e7d0a5fa37030000632790a1ef094e06532bc2e03e0ea27aa7cbe996b08c0a2f4d98c00f85f2b4c04d1024c40c79530e450815bc85107513d53f059593108c5543232252069555ed2113de129cd9b3e62dade874ba820a884bebc0fb05043c048e476d18d358468f310ec6c0081af95a9342200a0094970d8da283e859a6d150184e687cd48580762aa05e754fc0462793fbadac23899bc52310040d26532813108c956070c81055e20c6cb169dd7e8a86a35ac23003fd5c86331044077e01757e953eb984ccb558bceaeb9fa15e24e061481ade12136fe555336dfcdd2b9f8288c0b858067ba524486191d18e3c0c00854a60b1fc351a400510da43f4315cb24b4da484ee937358468f3100200b7571f0a01b041f902af3f40678319cb3782ed32c16f02002936fe253086474c08a830020941b77461dcf28e06857716d64960c254fad15732d56c5541f54a2f3a9481a5554b184e0f25054a60b1fafd14400510da43f4315cb235198a463133788c60d6118ec6d19390016e922806c4f8e43bc8425f83a89781f266758282068f59f311e025b5bd1c8ec2a535fa2a1a8d2002886d21fa19ef247ec9dac231d8d91e620031d6e924207012839cb378230b6c16f07e0a136fe7ba506474638f030020b1fc351a400510da43f430a4631337b584600803716eae51248f85004205e4bc61a1a0c638f3022af1a28277b021536e62ff74b38447a0a3e6a4d38d9fdcabf454351a400510da43f433584623180ec6c8f3100200d0622dd5e843e140387e0a1edd27f72bf854ae0e40cf2abc40c00f01c78b4d026033c4ce2b368900aadc8b30428779084bec9972f03f1016b050515890f012a20d0e4769f8502002a40d83750a95a87cb65a0728604837696562152982c7ebf454351a400510da43f433584635198a462231844cde3b1b29ccc8f3100194b74a9f0ac54171f70e6d682258cb40e99020b18b18d90aa0e19ee8af6b405d4adc69c8247caf9bdb4f814bf46e060000c64f133bc8502402bdf6c8779084bec3942f03f0415b050509878f012a20d0e4769f8502002a40d83750a95a87cb65a07286048376965624d4e250fb0794bee4cf591b104e152982c7ebf454351a400510da43f4315cb2b3361c49c051788c603b1b29ccc8f313584600632dd24500d89d8c64082230e67ba1b5a0f133ad03a2402ac62c636421de4212faa838bc0fabdacc141405d4adc69c8243c049f2be6f6d0e476f814822fefd1b93018060012d3c03193c8f6192117d74820ab77461dcf215dc5b5913d3a960c03c941529afd150d469001443690fd0c812e3d646fb933104e572caccd823181c49c3b1b358460517a9ccd19390018cb74a248a01b3ef089a737b0a03b9e2dac81e4a6b08e3272003d1e4b74ba50f6091c8ec7a3d046d019a6269ccb6b24b0612a7a5707156d437048e6dc66ab1f8292a03602ea7db9d5ae429a94f8277cc95e722,
  0x11d03002152982c7e400510da43f4306c4eaf729f8287b74bf855033c8c00e2d340980c2b368bceb01499f54a5206955582918b58460066add2480280210303517052c1882a85269b250309e9a4abb4c0bd41055bc2442d3db6fe6e95d18170b00d22430c8e81801048ec7009664e47a82184f1801f769957a5f100144a830a94c163f5fa28800a21b487e860d89c9a73899bd1e621d8d852311a8cc46306b08c01015ba00a093d316f5cf9afb1cee935bb34da0d1e8a80c3c0489cd039400b31e088aaf03ef133b04c2bf451001443690fd0c4d399f5d4d6118a4623b1b0d4660080adca02541a0d0b9c0ee78b6b55406d4b0a4f6860dc30792a32725399a266f003318eb7491401277afbe12c7d7531d07003b80c641dcf3c8e6857716d64960c24d268779084bebc0fb05043c048e47608493d53e954e03c94bf451001443690fd0d19390ec6cd6118016e50269cd687d75400eef2143dd46f54f884be87792f03ec1410f012391d82124bf451001443690fd0cd6118ec6c005ba4ca04d499e46007810a85a687fba44c06179d4f414159b4a40d3eb9d99c32aaa5f42963259f2da37048fee539b595c777aa7e0ea27e8dc0c00018c8c2be4e0653307148c4e24e4d98c0a2f00401e6862813482203b850feeb3db9a042a7c24cfae47f9dd581c559f8cf747899c48055fa2a1a8d118c0010057218c04d20880ef8736b4112c65a074c81058c58c6c8599b0010c55a18cc7ec3a258c6d6819020b40e99ee8b18b18d90f133aa8382402abdac8779084be72092f03e6f6d30504f84b0f01203190e476f21402124f751bd53e4c4a34d5ecd5631d525406c05d4ad7214d4a7c3f2484e812e2fd150d469001443690fd0cb33608c6071270ec6cd6118016e500d89c2067ba1958cf133a230e2402a1de4212faf03ec1410f012391d822e28d7f36848df5e86528dd991b5a0d0112d03acf8cac62c63642a838af6b1c8246f6d18534f8d113818e18fafd150d469001443690fd0c4b4d88c603b1b23cc4471e2ccd8712735846008034998c65bab12680262501e5d5f97d74e6132082aeb9fa15e2e937001be80302f57ee61317380eb9fa15e2de1236dfcdd2ba302e1601a4486191d03002091d8e0123d413003ebd2f8800a2533a54faf0c7b2d562d341481a2603155582b36b316e4e06135682f3c400fc152982c7ebf451001443690fd0c572c92d369213ba4dc8f310ec6c23180d4662918b5846005b9f0a01b3f57df1a263f0e0fa14fc05ac23899bc00cc499f0a04c5ba59f35f63f0d9a6d150184e681663de26712014425f5e07d82821e024723b042480632790a1eea383a89ea9f5fa28800a21b487e86148c46a33118c076366b08c01015ba4cf85026ad0aedcbf85806191d03002152982c7e400510da43f4335846005b9341092340b00e26030bcea2b369481acce195552c64b00c64f2143dd4707513d53e4c490c4f302153fdd2f96d1e8286e091fdca736b2b8fc92138a462712700200b73e140367ed5215761d2e9801e82d217578980ca76124f5017d32d611a6cc6007badd264d518a5fa377dd780c00028bc00f87a3180496d133558c7549501a5342358460081be12650,
  0x11900800071bbf052fb73c64e4d611a9ccc051780234f87a371747d280781c42a042858e042c3d1c4239b76646d6834044b40eb3e32b18b18d90aa0e2bdacf2143dc6872093d61006001bdb4031aadc4ead723edcf01751fd4cc754b4d5e540694d4a471e08c60b3361c49c051780218f95e1f4a008408612a774ba75932b270320965269f5267b2dae2342e8b93436440700827b120a1c2e540892d707361c95fa3703000063525a78c2be4e06533078c9c9ac234d98c0a2f003e5e6dc632f16c6c21020e76406a511afe0a959b4246faf5cebf40ae4b80f2fa6400dc5b248c04d20068fa030c9482a560f011b4240e969bebd2c03902ec2bac000dc49980b41a0b1ec1c57d916562c392bf46e060000c6ad6118145e007cb212a5a3b8081e4d08efa2c2e8dae0b40e2bec8b2b14a701932b27032096526a64bc0f2eae4365c402f50af16f091b6fe465c4264c0cb01741e25a78c2be4e06533078c9c9ac234798876364d98c00fc79b718cc25e2e16c42041cc1c57d91656294e0326564e06412ca4b4f3c850fd1bbd610060030e4a031abe324c7549501afb7394d4a7c0a1ed02638f1fedb019e3df76319cb34fa5b2d84c8c1e023b4cabd400748a2002a15e23804843782530b79283d1e86474c08a83002093b97572803d934e61b13c351abf4502c7e400510da43f43054a6d6118145e35198a46223180ec6c005b9404ec357529f2e66b08c010c802f0f662212078305bc28cfacb559f54a2f3a9481a5556134e69376200f713378019ab7281f566563ea9036940c2a6189781a9ccc00652dd46923e1505c7d59958faa40da5030cb559f54a2f3aaa56a97591481a5acf155581c02330ee1f294050618018900a172b884bedc122f03edf8030504900b8f0128d208e4760f25054a6bf451001443690fd0c1b13a4dd8db77a00f6a733464e4231823cc43b1b35846005b94012770e2b722abc421de4212faf03ec1410f012391d820020d4a2bdca7e0a1edd2fe1540d087d52b24d62d341481a2603155582b36b3102df5e985344e0612d36923dc0526152982c7ebf454351a400510da43f43134e6d6118ec6c29188016e80281ec48db7f374ae8c0b858069121864748f31001bc1406a515ed24a1501ac7e1ab5c85352c1f427c5b934e70149a7e02923dc4cde00662dd005040b0d5d4c7cd498b237a1ede7074b06131514abb5efbb41054b65b099190b4f0f0117a806e95c3a451c0242c03086f07a3d0c8e8c71e0600412773fdb4633966a042a53058fe1a8d2002886d21fa183627269ce02936b08ce24e1d8d85231002dd2480281ec38af6b2b5c872091f2be6f6d3e168ab3f19ee8f1338900a8779084bebc0fb05040d1e8f012c73b8e476bf454351a400510da43f43134e6712708c603b1b3584600803316e9228024eea32d699ac23003e198c65b93018b4193caec024b3ee4cf591b1328d611801f0cc6316c98a30e2af10adc8a1de4212faf03ec1410f012391d82102af729f8287b74bf855033c8c00e7d528bceac9358b4d052068980c55560acdabf454351a400510da43f4340526d6118ec6c29188019ab749200a0810c255da9781a082aa240a169edd2b8580619,
  0x16fc001a3d4805c780946904723b0a8e0103f66ab18ea92a035f6e729a956e278c9c80a2f479887636001f4a03f84bd8509c243d53e5f4c93108e79eb6848dd2b874a2d611801f0f26f3318c940b8501c0c42e71099d7bf08b6a349e8a32726b08c00f866319284c0e0501c0c42689258526a7d32bc7a0a0b80f2fae9ef0930af904154e6cd02ef42d3db4246e95c2c030ca058ea966ab0a80d29a942a386fc01201746904103f798c80400038ddf8297c9cdf6e76b08c0a2f47988007d28069021136a44d76b2402c8a9570095cae23c04cea4707678b67e87a38840a71c8082875c07838045d9543e525b89c7e3e040fcd2ce580756b185707156d437048e6dc7e0a5f2737db9d5ae4238f0ee608c9c9666c38938007d2806832812103c9af54fc585c4c51c6d70c754b3558540694d4af93987ca4bb2ac64e4003e96ca0193f2e2342e2d1ce2e4d0d9101dad20a1d701e5d95430030b9ddbb32680899f1955071e42857b59ee3439049eb0803000deda018d56e2756b91f6e780ba8fea663aa5a6af2a034a6a50a8e07e3e068f478091c8ec103f8c9c9ac23389380a2f1d8d800f93e940e7747899ccc7e120150ef21097d781f86a357f772002886885d0797254058e582821e02446301d8d801005b2ac7c380b9de18a2bc2a03704b2a95664d3e9581c4143964b4b80f07008bb2a87ca4933d86006615f270329983a9ccc9b31801e6dc632d8b41a0b050e6184a9dd2e9d64cac9c0c825949a7d499ecb6b88d0ba2e4d0d9101d4321028823f0b8e41401068f478091fa2472805e1cdbb3230af9a0224e0659f194cc1c969e55071e42857b59ee3439049eb0803000deda018d5f0845b89d5ae47db9e02ea3fa998ea969abca80d29a9632726b08c76364d98ce24e028bc007d280207e184a9dd2e9d64cac9c0c825949a7d499ecb6b88d0b82e398b9343644050041d4306900847320a3618815b89e02ea63aa4969e30af938194cc1de4287b8d00c007ac2006357db9cfea636b41681d58c59bb32680899f19550715ed639048deda7c2115ae469abca80d29a9632726b08ce24e599b13663028bc00bc3e940107301854a0191d06b320c4196d464d4fbd084953d3cc64575b05ca80f238080116172e03c740981c6f1b27aec98792487c8cfc1484b74b713bedce313b31d52cd561501a53528145f19391dcc0d611801f07d2802108184bbb927a442054babc40971301941bc035b74ec249ea06e109ec280b951701e5b89d2a7a798c80400038ddf8297db9d9aac2a034a6a52bada2c2e4d98dac238c9c80a2f00469f0f45d1f4a01e07109766007a102a5d5e204b8980ca0de01adba7612dc213d850f54f97d324c41834804205254f43f463cc64575b1050e172a03c8f0a160080116172e03c7409c3e84071bc6c9ebb261e4921f23391e8fc1484b74f940adc4efb738c4eccd561501a5352a6cc6d6118145f19391dcc000862f0fa50042073a15283df841acc8773c85ce16d4693d131d52cd5615d6d161735847193900234f85d250aa4c0b0381883ce16d4693d1213664d4cb68485e2137cb01801854a01adba7612f61431d52cd561501a535285ca8b80f2dc4e575b4585cf3,
  0x10791d065d3a04c38043c9243e46096e96e27048e036506b08e266f5399a32723b98000f866140601527db4fc1480a04f6e67c1f9e27f189a86c08150186671139a0587822a54ac0e70094b6b872b8826498d0b8f0138b934ea4707109065d2c96838040d93dc72020a1d701e5d9543e52068e830035b89cfa3f1a8cc52318c9c8ee60001402c1421040c6c233b1cd01145058d77944bcd7d15048f87c0a60c18875d43bd5d93c32b30da912402c7636118c08e3c1a8cc0101783916c44200c102f543575d93c32b32007e57c61681d58b38c6c234044d76b87a38840a1f8f811ba5b89cda912402c8a95700948e3c1a8cd666c6b08c00f872388a04018048fd4c3fdb4e24e00401f0ae31140607e079857c5d5ca7032800aa660e85773c850960c3d53e5f4ca57644cbc30e50c935c13822603332722b350c00e2f3a9481afd93bde485554b18f0935828e18a80da95669b31b584713378a462a733001c4822b940884016048f1c182ca1993961080600762aa05e7529034aa787cd7cfa3f899bc5231003898ca228110802c091e230b40eaba94b16718d8468089aed70f47108143f1f404f07a0a023742e039fd4c313b2dc4e7d1f9b5224805accd8d61191c78007c388aa502210058123c425ec284e109e63240bb0049649061ea9f4aa70987e7cd7d8ea92a034a675172045a834bac8b59e3e8fe3272002e8a01d0a038184284bd8509c213cc6481760092c920c3d53e954e1335cf9afb1f8707d0b34da2a0309cd07d1fa5d649f8529036a95ab584713378a462a733001745b280b42883cea17381dcf16d6aa80da9614935ba7b424d5141b86cd368a80c27340b1022f3a9481af79215552c62783c887d1f83474bb2a86006d611c64e4a73344cde2918800a01b0b0509ec956070c81057b94cec43f050d8643dba4c6cb7f0aa067955eb46007809ccfa3f20a1dc82570b80e8133c92424020892dc7205c0796e27118c08e3c6b08cee60002e8a02e160501c0c408c9e42801259ea9f2613dee817cd7cfa3f068e976550c00c00c62806c2c1427b25581c320415ee533b10fc1436190f6e931b2dfc2a819e557ad1801e0273169a04c06179d4566d2903598842aa0d2ab12c0383b9e2d9f81a3a20a1cae598d93dc82570b80e8133c924240207910224b71c81701e5d95430035b89df35f3e8fc4630238f1ac23148c632723b98000c62813036160a13d6294e11601c1dcf16cfc4d21276120f2215cb2812e358471939001eec65d14036140620592ac0e19020af7299d887e0a1b0c87b7498d96fe152af5b0139c0cf230038bcea5206955582dd7331464143b904ae1701d0267924848041125b8e40b80f2dc4ef9af9f47e231811c78d6119dcc000632e8b650260501c0c3f0287e8c21a2e142c6007e1af95fbcd1016439cd7a5f1001516f71299de18f32b30828771c80929787d0846301a8cc010172ae45873089b5886b48198210b7c18d8a694791016471e001c48732120e61542aed065d3003c39a52fa64babc4c065ac234d98c00ba4e2009a142110a364f7aa7c240226210224b0ee79701e2d9f976550f94830030ba152a7a2b9641e440d205e632010000e377e0a5f273,
  0x14e8b00ea58513818935b8bcea9ed0b16524d511481b06e195552c6133dc347d1f874a2dd2b84c98192a90d10e590ae83cb92a0585ab7138c672cd030ec6c23180d466d611a3cc4a73344cde2918800a04a0d1101d9c0d53d099f2da8d26b726a7de826068f478091c8ec11ba7cd7cfa3f6e95c264c0c955741e5c9502c2d5b89c63396681a32726b08c7636148c400f6631404c32790a00496003e1ecf46309b7adb9ea1576e6241801e08dd175785f4cbe6be980c93018c792276124f501f47e1d2884c98ba0f2e4a81616adc4e319cb340c8f31358469b318a462007b940941a94410e0c2103d53ec79213018f63092c844fe01817a9576a04b882d4068081f2d968345d5f83002e6130277aeb9fa15e2de1236c0c151c315505206c265a555602c721d28b74ae1616a3cc4e9370019a50034a2087061081ea9f63c90980c7b184964227a692ab1302f4b00e40970ae590d06a132d42bc5bc2400371b4cd621683503517052c1882a85269b899bc00cd4a12c841c56e45578843bc8425f5e07e1a8d60a08800a5fddc780957c6c7e3e1c8eda422045c59f3146bf816396e95c325521a21741e5c9502c2d5b89c5a68649ac4c06159b5a2ae29034aaac6b08c76364798852310036d9a5003081872863c92082b7b1860ea2302f4980c40bb0969b27f0124184aac4b00e2baccbabf5206dcc2654c312f0375cfd441a6f092132d53999d26e00371b4cd62210b41a0d081872863c92082b7b1860ea2302f4980c40bb0969b27f0124184aac4b00e2bacd481b2eafd530c4bc0dcc2651069d73f2d96dbc2442d3c3c046d95836500e945ba570c955741e5c9502c2d5b89e132d62aa0a40d2aab14e66749b800cd28054701c55c595ac958074c81057b956ad033b10fc1436190f6e931b2dfc2a809cdc82570b81701e71efce8135d930f249090081e4d089162c2e0e01236b80f96cb42d62aa05a68290344c06664e606792a9d8566a180e1b6560d94028425b89cfa3f599b04630238f0ee608c9c85231001402c2d94410e0c2103d53ec79213018f63093d34603db75e0820aa05d84b4da14bc920c078089558874b4580715d66a40daa6189781a88350996a9ccc006d335885a0d0585a0e2bac0b25a4906038044bbb83e5e4205506f06e091bebd30985024f7bc918c2061ca096a14ac0a09c1500693f10880b62b30899bc00da66b11445a0d06850f383bd53e980c930189d5f13d349b31801ec6125184329983a757cf2141801ef54f97d324cbc24dd85d5ca6cc60082bd944812781c5e75169a0a40d13018aaac159b59838148c40050180547141860b1c42587be9c29585a311416222047c0a44bcc828a5f454875d72b88f0787899d82612dad448055406d0ef5109954b0a764f0cacc4f686016d8370cfc146357cf6e67c13d6e273e8fc12381d8d88e3c118c14e661a8ce266f00330a0300a8e0590f7d42d188a0b0f8148979905150da0afa2ae2d010d10ba0f2e496100104c8c1e020773c0f239d026091c06ca03b1b464e4773000180b6431e0b4153c2fdcc482e03d3b0930aedec2842055e63240bb0049649061ea9f4aa70be992628d8fc383e853f0a5206d52b54bac8b59e,
  0x149ac12eee2b03908152dae1065d2c96a342e0e0122e4d0d912327200251001e0784438ab8b2b592b00e99020b56819d886c0898d9669479af60fe15110163e05404e6494b90f30e412c0dd67e0a1f5ce4143b8e40b33611c782d03b58467b04001f6e05d2e55c4d0102d92ac0e19020ab8b18d96b00ebf854b56819d8903759b3627e0a10f307d73c04e6fa163904ae1702e03ce3df9d026bb261e492120103c9b161746d705a0715d60592d0448a920c07008977707cbcb72986ca0840a85006837805caedc99a5538af6b1c824b336358467b040b40e7730464e450031c49c00401b89a18010c458e1702e03c7409aec987924848040f26c585d1b5c1681c5758164b41122a48301c0225ddc1f2f2dca61b282102a1401a0de0172bb726619139bdb4fbaf3e12c954e3d53e815c9701e5f4c9dcc119393584650030018c60268085a0e2dae0b25a8d0b838048b93436440700826493c04ceae0700b0224b5c078aeb05bead24182aabd2eee69089081568cc906f06e09d76550f9492a9c40ae4b80f2fa655ed63904a32723b9819e1a6b08d92161681ce24e003e8dc60268644ed05a074d86458c58c6c8550715a2c809cdc82557b58e41271c81666c118c08e3c1681ce24e003e9c0ba5c9b858c433040d86431b2dfc2a81bacfd7332b26027372095c720118c08e3c1681c00fa702e972ad370b10e403eae03c935806cb2b78f959aae06c97d32f54faecaad6118b40e007d370dc60268644e246dcf5be587312031332fa6498266ecc9a02269c6d5c1c56b9156d43e050dc123fba0e6dc7e0a5f7267c8d58820010018f244ec240e346b08ca00667868f60838939860d028bc00f706099226c08920166bb59152b0f473804a4205395c4e3901050e7809ae03c7523aecaa0ece0629e84d9b6848df802402e8d208fc7c08b086cb2563d2536ab75a41542934d96eeccdcb128184f5027612f31914d5069672c03ab58c37664d01134e36ae0e2b5c87c0a1fdd0ab6a1b824736e3f052fb9331040c7923e46a020001c68471e1dcc11939358468f311400ccf0d1c49c0517b0c1a7b042ccd8007b9301826569400c00678695450030019216539400c0061835485003000f6083a1400c001681d464d4c968585e2421366e79eb6848df802402e8d2082374f9afb1e489d84bd80e319cb340c13262e83cdd2bae4a816169f47eb713b58468f310a462002801ada7ea94042cf8dd0247638048f47a0ccfa1458f13f8d8105b5a8cce2a80d8b00ea5850bcea9ed09481ac5919353f06e195552f4143184c13262e83cb92a0585ab7138c672cd0324d36f34f12834d6118ec6c3519a9ccd13378a462007b1400e4407670354f6e95c32555d07972540b0b56e2749a6c941a8c9c800852d1405941860b1c42587be9c2954505a17a75e9a4888144bcc828a1e8f57d150600416390c954868872c85741e5c9502c2d5b89d830643bd5d93c18ce59a061d8d84630148c46a3300405e0500405a830c163884b0f7d3852a8a0b42f4e4440a25e641452fa2ac18321deaec9e402da7ea92f500f8dd0e01209de8f47adb778333e800aa169e1b2c9581cf13fa0dda59588d8105b5aa50303338aa03697,
  0x13d821ac231681cee60648599e1a003743c14060858866081b0c86365bf85503759f8287d7219592ac0e2af5b0139b904a4143b8f7eb80f2df565557b4844d19920de0dc00b85c015281d0261a022ec98792487c8c120104414df5ea7e0281762483095070773c0f02abc56fd13bdc4c231811c787b04358462d03b3c34c90b1dcc119390012c602d0303e015b079722c2a87d1afe6d0915e2b7e89dee2600381bcdc5d2792c1406004287f759f5c902152b038ff65aad910139989b6e41286006e3901050e172a1ec102d03b5846007037172ae0a0b0586f6d2e05afb73be32e7c0a31d527f5313416af15bf44ed6119ec10007b381b8ba4f25918550a07c5a8d7f054acda1237664d0111f028d3579fd4c54052e496af15bf44ef71333c347b04001bc800e044180a0e2b722ab3e084bebc0fb0504bfbb8f012391d82e9608b890d10192ac0dd6ba0f1f828b7009f45a8d7f054acda12375e0820503c0aaf15bf44ef7132e496c90b358462d038ec6c8f311ec10006f200a81c0883014500a08434040f9790815578adfa277b89800824015038110602b108779084bebc0fb05043c048e4760800c351abf452a8380bc510014adca90da43f432bc56fd13bdc4c2d03b58463b1b3242ccf0d001b8b85ba30a80c00e210ef21097d781f60a0878091c8ec117186a357e8a0cb64800a21b49c31f1fa196c2d37b51541c80ba9f6e756b905a076b08c76364798800dc5c2b9187d0a0b4ee3f1f0e47608b885806192aae83c8f3100200dc5c2d9568c0a0b452fb73be5b47c0a1b8247f729cdac7b041c49c007e2bc565f5e07c419160a097f771e024723b04005581c058e557af0b00c86880c955741e5bead724b64859ac231d8d85a076786800ae411503c140883042ec4906100054ba74c2612703096114a838b6b88d0ba2e4d2682dfa278c9c800f607816550815b1b6b079632842cd2141542d6119400cc90b001285a2612c220c27a7496984b014b80f2682cbeba410550a5e0f0452a0e7e89cb6b88d0ba2e4d8c9c800f6401801e05143d646f31931040020031e4e071bb0c1a0517801faf6138a5f6e77cb68f81437048fee539b595c1c56e41e26755e20480543bc8425f5e07e1a8d60a08800a5fddc78091f8f8723b21d9c1171058e51afe0b1edb4246ebc10415429783252490603c114a83836445b928b6b88d0ba2e4d6faf4f608389386a33280185a076b08c46301d8d91e628c9c800fc4b200c00f02838afb22cac5860d64859ac23003f12a5a073c104156e4cd0a5e0c9483c110702d6f95560715ee53f050fae77d0a5f2da55b50dc272aaa58c2d40ae4b80f7e8dcc26103000969e018c9e4287aa7d2a9c2fa65ac2328019921667868f608028bc00f62682c16b80f2ec62af729f8287d739ec10007dad9004d0700816040f978365042054280341bc02e570e915b93308008325509931ac232801800bb401341c316898d910d46b75e0aa0e1001482d5ab72a43690fd0cb60f2e4160f08be84ebb2a87ca41818abdac720925538815c9701e5f4c95552c6168b40ed611b3c34c90b1c49c00371809a021384cf2493ab8024027002c224b3b98000fb5d2e55c4d070081618,
  0x8081e090880426000000098ba000002600228700600088043cb9002dc02005d000081f0286c06000e00ca614008016e012805002000d80d280c00b7c06000a0057a6103a0406006f80dd8920180102030c25c0c950180124032604804ba0f0477cb72986ca014d420dda595883c12b90046c108f31030021f028012a03083dc00005c8032ccc51935325e07bee4c535417578f91abcc64c41026032020031e489d8481c685a019840ec306a6cc60517801ee0026c581200078245d193946c10008b025705a0180236085916806004b818b65a018003e05da2dac2ae0e158f501752b5c8ab6a250227c0a1b824cdcb128187f741cdb84d4cbf0525e07bee4c535417578f91abcc64c41026032020031e489d8493d40071a3d806d6118241250031ec1071271840ec306a6cc60517800b4032f2102a1e0220de01b2837048144a37d7a8176248301dcf2541c970183c0afd13b6c260c009840f1939001ec5a018452a0e25185fa272682dee0a2d81c0061039e8af614a0456fb466e58940c26ccdbb3268089a71b5707202ea56b9156d43e050dc123fba0e6dc7e0a5f72629aa1f23562080040063c900e3427a69e7074c0653abe2d81c120928019ac230c8299e1a3d820e24e618340a2f4d98c00f73082b70e4ae2dd24ae0e1332ead722ada87c0a1b8247f741cdb8fc14bee4cf91ab1040020031e48071a3d80e9f8515d66a40daa56a975935846500310c3a09049ec10712730c1a0517a9ccc003096c0e020993023be5d07836505beac29a82aaa506ed2cac58c204a0618b2349a6d5e2b7a0a094615c841fa2779c1d30194eaf83e5b4bac81e4d8b0ba36b867869ac23648585a074798818016183632724d98c00f63096c0efe4604c00db098ec700900024121747989221f0023026091d8d87a13000e012430600400910f90018010010c3a3d06004003d098e8180100064144c5d07824025beac23be2aaa4365c6308236b80f96d001562c8cb40e41bb4b2b17a0a1281879a79269b251850abb300052e035c8415e2b07815fa277b8999e1a6b08d92161681d860d0003002114a838940c2dac89e9d2682dfa27003d92e0370380027409aec98792484804110187cb65a0f83c0af7131dcc0004b18018010537d7a812e068081d22800c01e08830079f49bb02c03402f50af10c961bc010a94d6c1e2682d72107b8993f0a5206d52b56e8743e5b2d07dac235399800e05d258c00c009ce001072095c2e03a04d764c3c924240271c80224b078155e2b7e89c5a073b98000f65c840210139b904ae1702e03ce3df9d026bb261e49212010448a1c0206ca01410adf565557b4844d19920de00f02abc56fd13bdc4c2d039dcc0cf0d35846c90b001ba1e06074287f759f5c902152b038ff65aad9062081ec10008038174b95704038ab8b2b592b00e99020b56819d886c322ccd8231811c78008038174b95718820c433040d86431b2dfc2a81bacfc143eb90cac95607157ad809cdc82570b80e81371c8082873c925701e090097655088843003078142e575beacaaaf69089a332578adfa277b89906f0118c08e3c]

theorem accepted : checkW (cnfC 3 47 E0) fk 9 words = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_27568

open PEqualNP.Outside.L_lib_27568 PEqualNP.Outside.L_lib_27568.Chk in
theorem PEqualNP.Outside.L_lib_27568 :
    ∀ (E : List (ℕ × ℕ)),
  E = [(0, 35), (0, 40), (0, 41), (1, 3), (1, 9), (1, 10), (1, 23), (2, 4), (2, 19), (2, 30), (2, 46), (3, 4), (3, 30), (3, 36), (4, 14), (4, 21), (5, 31), (5, 35), (5, 39), (6, 7), (6, 33), (6, 35), (7, 8), (7, 13), (7, 42), (8, 35), (8, 39), (9, 31), (9, 35), (10, 30), (10, 31), (10, 44), (11, 17), (11, 35), (11, 37), (12, 15), (12, 24), (12, 40), (12, 43), (13, 20), (13, 32), (13, 33), (13, 34), (14, 24), (14, 27), (14, 46), (15, 21), (15, 25), (15, 38), (16, 17), (16, 22), (16, 28), (16, 42), (17, 29), (17, 44), (18, 28), (18, 35), (18, 41), (19, 35), (19, 37), (20, 28), (20, 41), (20, 42), (21, 24), (21, 36), (22, 31), (22, 39), (22, 44), (23, 35), (23, 36), (24, 26), (25, 35), (25, 40), (26, 27), (26, 43), (26, 45), (27, 35), (28, 29), (28, 34), (29, 35), (30, 37), (32, 40), (32, 41), (32, 43), (33, 43), (33, 45), (34, 36), (35, 38), (35, 45), (35, 46), (36, 38), (37, 44), (39, 42)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE
  subst hE
  rintro ⟨col, hcol⟩
  exact checkW_sound _ fk 9 words accepted (col_sat 3 47 (by decide) E0 col hcol)
