import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27638.Chk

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

end PEqualNP.Outside.L_lib_27638.Chk

namespace PEqualNP.Outside.L_lib_27638
open PEqualNP.Outside.L_lib_27638.Chk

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

def E0 : List (ℕ × ℕ) := [(0, 4), (0, 34), (0, 35), (1, 9), (1, 14), (1, 39), (1, 47), (2, 5), (2, 27), (2, 52), (3, 4), (3, 6), (3, 35), (4, 23), (4, 46), (5, 32), (5, 33), (5, 37), (6, 11), (6, 23), (6, 24), (7, 8), (7, 25), (7, 44), (7, 52), (8, 27), (8, 31), (9, 18), (9, 35), (10, 14), (10, 30), (10, 47), (10, 53), (11, 26), (11, 39), (11, 51), (12, 27), (12, 44), (12, 52), (13, 15), (13, 18), (13, 35), (14, 38), (14, 49), (15, 26), (15, 43), (15, 48), (16, 27), (16, 28), (16, 29), (16, 36), (17, 28), (17, 30), (17, 36), (17, 41), (18, 26), (18, 39), (19, 21), (19, 22), (19, 38), (19, 49), (20, 27), (20, 32), (20, 33), (21, 35), (21, 51), (22, 35), (22, 41), (23, 26), (23, 43), (24, 35), (24, 51), (25, 27), (25, 33), (27, 34), (27, 37), (27, 43), (28, 34), (28, 50), (29, 40), (29, 43), (29, 48), (30, 38), (30, 50), (31, 32), (31, 37), (31, 44), (32, 46), (33, 52), (34, 42), (35, 40), (35, 42), (35, 45), (35, 47), (35, 48), (35, 53), (36, 40), (36, 45), (38, 41), (39, 49), (41, 45), (42, 50), (44, 46), (49, 51), (50, 53)]

def fk : List ℕ := [1,  2,  3,  4,  5,  6,  7,  8,  9,  10,  11,  12,  13,  14,  15,  16,  17,  18,  19,  20,  21,  22,  23,  24,  25,  26,  27,  28,  29,  30,  31,  32,  33,  34,  35,  36,  37,  38,  39,  40,  41,  42,  43,  44,  45,  46,  47,  48,  49,  50,  51,  52,  53,  54,  55,  56,  57,  58,  59,  60,  61,  62,  63,  64,  65,  66,  67,  68,  69,  70,  71,  72,  73,  74,  75,  76,  77,  78,  79,  80,  81,  82,  83,  84,  85,  86,  87,  88,  89,  90,  91,  92,  93,  94,  95,  96,  97,  98,  99,  100,  101,  102,  103,  104,  105,  106,  107,  108,  109,  110,  111,  112,  113,  114,  115,  116,  117,  118,  119,  120,  121,  122,  123,  124,  125,  126,  127,  128,  129,  130,  131,  132,  133,  134,  135,  136,  137,  138,  139,  140,  141,  142,  143,  144,  145,  146,  147,  148,  149,  150,  151,  152,  153,  154,  155,  156,  157,  158,  159,  160,  161,  162,  163,  164,  165,  166,  167,  168,  169,  170,  171,  172,  173,  174,  175,  176,  177,  178,  179,  180,  181,  182,  183,  184,  185,  186,  187,  188,  189,  190,  191,  192,  193,  194,  195,  196,  197,  198,  199,  200,  201,  202,  203,  204,  205,  206,  207,  208,  209,  210,  211,  212,  213,  214,  215,  216,  217,  218,  219,  220,  221,  222,  223,  224,  225,  226,  227,  228,  229,  230,  231,  232,  233,  234,  235,  236,  237,  238,  239,  240,  241,  242,  243,  244,  245,  246,  247,  248,  249,  250,  251,  252,  253,  254,  255,  256,  257,  258,  259,  260,  261,  262,  263,  264,  265,  266,  267,  268,  269,  270,  271,  272,  273,  274,  275,  276,  277,  278,  279,  280,  281,  282,  283,  284,  285,  286,  287,  288,  289,  290,  291,  292,  293,  294,  295,  296,  297,  298,  299,  300,  301,  302,  303,  304,  305,  306,  307,  308,  309,  310,  311,  312,  313,  314,  315,  316,  317,  318,  319,  320,  321,  322,  323,  324,  325,  326,  327,  328,  329,  330,  331,  332,  333,  334,  335,  336,  337,  338,  339,  340,  341,  342,  343,  344,  345,  346,  347,  348,  349,  350,  351,  352,  353,  354,  355,  356,  357,  358,  359,  360,  361,  362,  363,  364,  365,  366,  367,  368,  369]

def words : List ℕ := [
  0x150b70c00f38048bec137b7a48307609e4f2b78a79681d2402d677e39df08a9f75ad81a449a0ccb40e9bdb1df603bbacb2b8004e25722883c96cb055218b85628118718b12b866ae535af03e2402afe662332001c4c560083157833dd9677e7ddd5d6b62d038eeeb2cae2558850e00728a28ac50efc49c21e74488d2a737230afd23070042a12d55b2a9487a2b0c85020bc010365d0f95918170c00d1e700b96000901487029895c9681d2c189648729af82b04ec13bc70eef6f9c0246fc31170a73c228700615fa460e009c4aa12922b1407028c40ce6b6b9ba8250312302e5b6124a780138953c48987b5cd0672818cdd412db091816f0c192536a20d27db6009c4a9406f2261830958625ce936198a80d354f89cd8009c2488a28c283cbaba2fab13c1a2903546dd2aac000a039980a1840591d3a494dbb84ea20d3b5bc9f6d801e0a0379130601049141a417609c780977b7c7688003c0e238056086737864d53e940c11016973a124dc2a0309cde8c0ba3e06474d00270a14924051800ead650b164c2056620841e36656229836a9c0c6ee50582a302e8f81a83001db8a44e22a0327d3227361101647bd19eecb3bf3eeeaebbf8a4e6777125030820acb6da9786a15f64950854b4817b21df893843ce8911a5002730a6aad954a43d1586420b90ba33698bcee182c610821f3a63cd1801f5eddd8af15fa14f8141a021cb193fbbc6e830046a14a93d0c841815e2883460bc00214d559291409e3d198642810601712a189601d29af96c88ec13832f8f1701cafa60bc3bd3aa14d0e5145158802590a6aac9487a331588e3214082f57a580756b780a968010a6aac948a03d198c03214082f03194baa56b83a04cb00e3cba4b6b6004b1d6762b5fef6ddbc99eecfbba80220f2752d966aa431dafc2e8cda62f3b860b1842087ce98f346007d7b7762bc57e853e050680872c64feef1ba0d501b53c6e0c2b82af637782e03cbec1920c24f2b84ca02a5a91d40010a6aad548a03d1806428105e0246f6d9c55e9e0d1481aa35e1555a00501c8c250beaf609782e03c011b8542148a030178642810052f0010491416407609c740978b807a89003b8e638065f048dfac36d98f61418820f5921959400793716666bd8ba33698bcee182c610821f3a63cd1801f5eddd8af15fa1637783e050680884c71cb193fbbc6e835406d4ec4320420b2631b24010a58a91407a33180642810052f5647e0a6282d7cdd2275a35b5801107d3a9bab6bcdc83b7148c11441a4fae8b80f2fafa0c2b0046e1508822914060190a04014bc014466a12995c42563081c33561cc800e4622f4417712376b4db6ac485a6808c56c86d6d3f052f9ba1ada0ac0e37d9caf6400220fa752d95467bb04ceae73cb99cc2645059d35d44c0000fb75218ed750f2e65abb6a3a04c6c08b9eb8696c001f2ea5b1aae81e5ccb576d474098d81173d70d2d57c0a5b4247dd8dbb5a0044df8ea6f2d8d57302894d623323904ac4103866ac3992f03ec1430d810e38c0d504a60daa6390815c1e0c8e0ba34ba1a022fe730c1643ed4c79e87cc4008dc2a08a4480c8401cb90184e6f1596518170c00d1e5e0b9540090140742971,
  0x1430d4ecc00f8b80ebd9c0b4f60085af86430cf0c24f2b92b05681d2f03d63262eaf4012282ac8c19d5d278345c07a8f368f8317d7c0083a80c0440f05338040edc4365d149b518172302d230424a6c00a3471103c14cd89ddade78a78dc122402ce2dc23a6800ee509c8899a5d1701e9e0d186faa16e1c0246f6f3b04e5f5f3c53ca34dc18564805c164c47bd2c2f07b79b2042cb89268330b3da64f02c038bcec340414562314033680b36519d90ae0e2b58e3741a7621098e2a036a7620027f2c773556caa521c8ca56220c8417ac61ddc52818a082b2d76215c678ccb984ce9cc002712a883a9548640194ad99699ab26b80f3f6bcbb9700220eb5b2a8cb936cbe8526ac9bf6028a0b225ca7609be6b8757380220e755218f065cc8c65ab994e30b40e3bba0b2b5004e254e94015b31946fe3401107e2a8d465c985d1e7048c10518551640899230b091b052eaf64c30820ae4b2a83c9ccaca590756b9795e4c728a28ac502f643bf1270879d12234a91d42737284c71501b53e557f39860b21f6a63cf6357800429aab6582a9487a2b0c84178699ab2cb80f3f6bcbb973a84ce773ba56a74099601c797616d732c18ca71877cb802712a883c96cb5552190056cb899cf5c75cb9f0295d079f6d95cb4cd5967ec05141674ba112e500441e4b65aaa90c77cbe38cb946fe3401107e3c96aaa3565a64c2102f03ec5c53050c360438e3035410018cbe538c84195089a5aa6d68b6848ae0e3759aad63801bcaa35197281238b70dede50069d8274fae9e29e51a6cb98b2402c8f7a33dd9f77559df8e77c22a7e5ab975ad81a449a0ccb40e9bdb1df603bbacb2b81ca28a2b143bf1e74488d2a47509cdc8012b853556cb055290f45619083277a149b4012c8535564a43d198ac4719082f576335e9f77559dfa5ab975ad8b40e2362ceeeb2cae2559258c98babd820ae137822e1453910e986302e8bced842062e298ef260a18fc141b0220f1b71c60faee32b106a825306d53810a968728a28ac502f643bf1270879d12234a91d4273720046a14d55b2a9487a2b0c841785ccb0625a074a6be5921bb04e0ac13bd3a7009118166fc19cdba494da8576a2c81781e61c7bc70e009c4aa4510792d9608640190b8562811071921339eb8eb973e052ba0f3edb2b9699ab1adec73f602b40ea282cb3953a5d08972c906076c7c9d84a35e002712a91441e4b658219006430970ac501c63c4ce7ae3ae5cf814ae83cfb6cae5a66ac6b7b1cb40eace55241849d8460c83f6028a0b3a5d089729db1f2bc5ac64c5d5ec10570983a8e0890c491cda009c48a2106792d9548640190ac501c0a43814c8ae658312d03a535f2c90dd82705609dedf38049e38737b6c8a9939e113c1a50aecbc0f004e254a230170ac501c640246f6d9cf089e0d285765e0798585261849654b20e9c704f1b0ad71c0b21b7f1a6b69ae03cfdaf2ee5cea1339dcee95a9d02658071e5d85b5ccb06329c6002712a91441e4b658289007632170ac501c63c48ddabb6d98f41418820f79299d9600793796a64c7044d2d87c0a5f763890b62b5b36b5c01107e37cd58d0aa0df48571cd8667809cd6d675750027129401db197d,
  0x164a9586620819eecfbbaacefc29399ddc4940c2082a9786a15f6152d0e5145158a05ec877e24e10f3a24469523a8196f4009fce5d4d55b2a8ad721745ed1199e42858c41043e74c79a3003ebd420c8110d3e0d4ec2e038b4f0980cafe6c9b893884aca10b84d2c93330cc620b9396329d881fdde37418c500cda00027f398d3556caa54a90ad721745ed1199e42858c41043e74c79a3003ebd420c8110d3e0d4ec2e038b4f0980cafe6c9b893884aca10b84d2c93330cc620b946cc41ed2c2638e58ca76207f778dd06a80da97482939a50312db6a5e1a4950ce2f4d38fab838b3652b58ea76200c78152d0e5145158a4e1123a80c500cda00027eea6aad954652b5ea74c00fc3858bd4242ed032044585d0d3e0d4ed199e2fe662e03b10402d3c31cca980c8900a9b8908cceca10b25e6c3781eae4314033680009fce634d55b2a9489c3f1586c20b95c523a20e0120b050d97519a524a865b6d004e6450859158a0381407829a5030ace227362402e4405a3e06474d2834c60cec134a4950cb6da009cc8a10b246158a0381407829a50591d3a454cbbb429e0d1cafa4950cb6daa35e00272a030958a038d305d1f0648e8a0c2b004b2110446158a0481c0a03c14d2dca167b199d45807179e534194cc45902165bd0f81418a019b40004fe72d55b2a9489c3f1e8ac20b90144a6b1098dc82561081c73662ccd7d9e850b21fa38b98034040edc523a263e803e38030000a3a86a98464c68088980c0800a0b1a70c5d9f143dbb496a219a041e4e0994c628027aa99b40004fe58d252958a0481c0a02802d2095c736729ad7c1f120157b321098d842062cf2302e8dda9833a0045a1ee06308b479c30df5429a39e85de9d2302c8a6c830ac4c0684c1c5671004b208912b14090381407829a25c4a86258074a6be5b223b04e0cbe3c5c000963b8e6561c68442cb7a324cc7c0a0800a7f79094ca006631cf422d04093c1a4605d479b4797838040d9822c2e48c1e376a840ae1c2c83e72179e0f8e2333c5fccc0c00620800a3a63bca1aa668088fc14260319f143dbb496a219a05481b54e7d37123ebd19421709a592666198c417a82e74c37d50e68e77c22a7e5ab90691268332d03a6f6c77d80b2b895664063c0a968728a28ac502f643bf2234a91d40628027aa99b4053b1166ca69c7d5c1c56b1c013f9c3a9aab655194ad7a1745ed1199e42858c41043e74c79a3003ebd420c8110d3e0d4ed1b310b80e1ece2fe6c2d3c41856e212a6033098e396329d880dd06008238184a950268c044180533e2c85da21f3a8b0b9801f8ccf17f336208186f063994f41412014faf41199d942164c453019869f136791701d7a84169d53b103fbbc657a5406d4b1467089a23a020023662038e03d9c830ae139f018f02a5a18a019b4053b11a71f570715ac782e74c37d50e68a2b159b2a4750004fe58ee6aad95472329588820bd4093c1a4605d479b4797838040d9822c2e8ccf189775e07e376a60cea1c2c85e797f36710943e38729ac0c00120140a3a86a98464c68088980c08009c31767c5096a219a041e4e5206d531c48c1c063c0a968265318a009eaa004fe12d56929940441067c1037,
  0x1a80027eea6aad95456b94112017516411b052eaf6082b84c71501b53e2e326130b083991479c24c301464a4b2a83c9d641d58b254ac30a968728a28ac5270891d40cb7a5ae5e56b82c038b6b9965e2737288d29e74443bf102f6004fdd4d55b2a8c656c58818b8a61ead8ef285a94424b250301c023ebb89aa30893c265318a009eaa66d00013f8c3556cb05529d4856c5c49359f65085c269649998663105e0c37d50e008b8539e860b0514961df604605c2c039565e36624897c32565a0743daf59c9d1f068362d62c952b0cc41084c70cec5546b42a5a1ca28a2b140bd90efc49c21e74488d2a475018a019b4032dea7372004fe58ea6aad95456bc0b2176887cea1a7c8b0b9801f1701e333c5fccd7b35169e188207067d301963bc937123ebd1942164bcd86f03d5e02a5a18a019b403fbbd3b10004fe35046aad960aa54a9140602b1104178c81871f2bc5a8e08900ba3cbc8d829757a1cd741056009c4b2451084419e4ea5b2c1549243200c856280e0298bd3a8534b3bf11b167775802712c95c8a2106793a96cb055219005c2b140718bbe98338a1cd1153f34199cf4337b63bec12acbad03ab393802712c8841de4b6582a90c802b140701e0a6bd3446c5a83512ac91757a29c8c1056009c4b2451084419e4ea5b2c1549243200c856280e03814d75e2167b199d45807179e534194cc45902165bd0f81418a019b40004fdaab6582a9489c3f1e8ac20bc684e59a77d8141a8956488b8514e443a618c6ad842062e298ef285a94424b250301c0283c6cfaee26a8c224f5306d62c952b0cc41033eb03fa9018f02a5a1ca28a2b140bd90efc49c21e74488d2a47500994c628027aa99b4032dea7372004fe58ea6aad954a82b6b4ea32ca8b00ebf9c8bcf90c1643ed51a1745e76c21031714c779464c21cc88a3250b52884964a0603805078d9f5dc4d518449ea60da97552b75b463c76baab038fabb2bd9013298c5004f5533680009fce24510793a96caa542490c8033990ac501c0782802d61f05c07860b05a7587ce86595606297f3371c60010a633154e301062842c979b2cce7a0a0880a7f79094ca006631cf820791f2182c1701e1f6a169d6342e195e22f3b3dbc001188535586b6582a9485618083579258c98babd820ae138822e1401389548a2106792d9248640190ac501c0a32405129ac426372095842071cd98b335f67a142c87e8e2e600d0103a37020018fa0038ee1aa611931a42226030200270c5d9f143dbb496a219a041e4e0994c628027aa99b40004fda0a50f00b556b940c6683395bae6ea03b5d48c0b7d5d8926e33040540631b0c4e6f5206d181753c6d1f06836a1438022e1452580b00d225f0c95801389648a20f2752d954a84921900642b140701f0a6a5d676bacab10fabb4205666084164c6364ac350009c4b24510833c9d4b655281248640190ac501c0a350bd820acb99284e2256eb3b5f965a722e1401389648a2106793a96cb055281248640190ac501c0a3517d39e84c19d77d82082b9565e13285a07401389648a2106792d964b0552810c802b14071a781a834c8e0b9833a8d82c1057078da9836a9b946cc4912f87b4b09942d03ab1,
  0x19d9f8013e9c461aad0612d950642c9585bb01643ed50d9cc685cbe0fc5e76bd99002310a61b0365911464a0f1b5306d4aa2250309ea7870b21b690e985537a32e3d6b97004e255228cc4214f25b2a9248640158a04c1c053622166bd592663f05040053ebc44664620818f3d8d0ba2e600d0103e5f486bc3a37020000e3b690899f143dbb5481b53eb8063c65cfe78349d9f8013e9c461aad0612d950642c9585a24d805d1b0247c193d788364853890a968728a28ac502f643bf1270879d12234a91d4256b8004e1aab648190b2560e6bc42cd89b24cc9c0c8832a9b87a64f0cb9fcf0693b3f0027d186129c5bae10b2e7ecd89cf0689c0ccecfc993c0b3590bd6b066ee412b84d2c93330cc620d5c64c21cc88a325078db8e309b8793546354129836b164a9586152d4fee4a9bd1971eb5cbc8ea111a53ce88938421df8817b145623945002712a6aad954632b6ad513a1a128193d3f93d4e2e03c3b5831d38027d0a60130682cd60818f3d62cce342e5f07e2f685ece0011885b0981ad3e0b80f0c160c74e00874298034166b0f62c03c2b56313d270329988b2042cb9f8bcff3c1a4ef54cd7a9f8287b7830b2b3fb90449e7d7726e1e008c3556cb05529d4856106ac0a23338949aca1084804c99f03ca2009db304010d503096a827a9e7434870b27a7f869f05c0718e9e17688b0ba373d60cd18c20169e18a644c06444054ec4c4a68666546a8226a8d370f004fa30c2538832a1f5fce57a84860b06408879f46e7700429803418e9c329988a74f4c8108c00ecb9f8bcff3c1a4eca20e010b4ea13268cb2a2402afe66233231040c7790449e7d7726e1e009f33184a7106557b0415973210983a8e08009c4aa0c9130158a038c8665d793004e255105b2a90c803295b1f0451641201730b091b052eaf51e70930c2082b1464a4b2a83c9d641d58b24c41033b16131c004e25522883c96cb454a490c8032158a038bd41145904805cc2c246c14babd479c24c30820ac519292caa0f275907562c931042131c33b15517a9ce2d6b9635b4e56b85c078b00e32e4dfb5e5dcb8b6b6755c8728a28ac502f643bf1270879d12234a91d40013f6aad95456b9040cec831b0d5c1c5206d5b1e53c55a17a32e4e234a2c038b6b69ce2dd57240bd8013f6aad954a82b5e9c476bfa082b2db6a15f6009cbad0056c5e40c38f58c98babd820ae0f1b5306d4baa84c1d47040f97d217a018f0728a28ac502f643bf1e74488d2a475095ae0013f9c355a0b654190b256bd05d1b0247c193d7883648537a1ca28a2b140bd90efc49c21e74488d2a475095ae0013f9c355a0b654240c8592b5e8ea32ca8b00ebf9c8bcf90c1643ed51a1745e76c21031714c77942d4a2125928180e011f5dc4d518449ea60da97541f2b464c2180187312172c00c78152d04ca6314013d54cda00027ed5682a12029bd374e41238e09441a37e19e38750e008b851ca2927080590e56b8004e1aa9e4816451780d28dba9f811c8248c0b9bf0c8f832870106c91170a292c05806912f864ac1ed62a58a660818f1671c14ad700b219601cf1b096d732cbc4e6e465bd00c78152d0e5145158a05ec877e24e10f3a24469523,
  0x177d80eeeb955e83e628d0ba333c620818e6512014464c080081e519d0d27aa926032131c27a90265025a962f68004fa712c9144216f2753096caa54a490c802b14070200a63ef465c7ad72e009c4aa4510792d954a9492190056280e2f405129a0464c66084200264cf81e519d0d196f49eaa4f81426030feef27a9026505406d4faa169ec96a5004fa16a43d083547f1701e7834189ea77aa4e6d19af53f050faee0893c013e539e85820d51fc5c079e0d0627a9dea939b466bd4fc143dbc04263616b632610e644519283c6cfaee0893d4c1b529dc5a7b856ad537a32e3d6b9795ae02a5a1ca28a2b140bd90efc49c21e74488d2a47509fdc801386aad954592b6ac4ae134b966e20cab035ae38c0027d1885b094fad02884c623d9b0840e59bb1e68c00fafd0a34040dcee30038bcf2c578a68327c0a276267f7a894d0ccd7a661c7b768cd022d3daf670009f42d50a53b808264d0894848059e0d047b39dcf8426672cdd90216007d97125fa1534191a0213a7a1b9dc61af5ece01e4e19a04f6ed4cc38013e85b3150a5d7881866363e8040051199d9421129ad933e72096743471cd98b339e9fd7d9e1701c5a7b19a04f6ed70c5c013e85b314a30d79f05c07860b0627a87e8d38198b98137120d01194210f97d933e486be74340e8de7a52119300800080080e3b669a18e6509935a422126ddc31767c51330e07939481b53ed85bb0018f02a5a9fdc9537a5ae5e475079d11270828ac4728a68c79581c57b20cc1031eaccb8f95ae2234a43bf102f6004e214d55b2a8b256d5895c26972cdc4195606b233b171c609aa31aa0987b6004fa712a9144214f25b2a94e9243200ac501c0b029b63e0b80f0c160c4f50fd1a7032c7d026e242333b2842cddc324cc20dbc5cc01a0207cbe90d78746e040001c76d2113862ecf8a2661c7b7680c78d18f2b038af641982063d59971ec3db0b7612b5c4fee523a844694f3a224e10877e205ec51588e514152d002710a6aad954a52c95849b7b4c3059181743cfb1b9e8c00ec6100bcf2c578a68327c0a276267f7a8022d0a66b09307a166e0329d89a6cf2ccd50b80f3a1a0c4fb3d54c38584cd8c36d3181746e7ac610314c811260880ac3db0027d389548a2d10853c96caa4c2490c802b140702c1208029b733b28422202b36262535a7032e412a6cf2c99f3862e99870b80f3a1a2903631d3cf552a751b8e6c354293362be0fc6364c1daaf6642131aa6f465c7ad72e009f4e2552288429e4c35b2a9248640158a038160536d3e64086743465c4a7a524d06420024cc381e4e5206d4fb4669a0264d1201447b34e9e86007179f2182c87ce9cb371098cf6f0004fa14c360aa059b510b2e7ec988cf068980ccef549b878449e009f3314e9c106d042c988b35ea980c9f8289b879f5dca60da962ee012b8cd4cb33801c8a84e1e847b30288cd42526b884a12013862e0f2729036a7410d010e59b8dd0cc0d9084c6c2d8467624d54844a53c1a4ecfc333a854b53fb92a6f4b5cbc8ea0f3a224e1051588e514d18f2b038af641982063d59971f2b5c44694877e205ec009c429aab655164ac2dd81381c025206c264d53eb849b00894a7834,
  0x19bdb1df60830ada022955ea131c69c595077851aa0b1a67c51498f96ae5d6b62d038b3ab018f02a5a1ca28a2b140bd90efc49c21e74488d2a47509fdc801386aad954563569c6a851801d7c1f179e583b55ecc93419616e13b136619d933e169fa74349e934427a8b980359154cd4c6c33dbb5330e67c520b1a5263c013e9c4b24510853c9d4b6552490c802b1407014011a840c3d931e7ac19bc685ce412c66d2e335314c90c160880b0f538949a4e06048044d54844a40f2712d44e18b8027b1685294404d16436d30f53c605c4e0646e7a4d54b18413c1a315e33b3f1f0282cdc1fdeacc33b24ccc33192d447b76a661c009f45a14a5109e8590fd1c34f8c7d00b8f42333b28427b76a661ce18b8027d168533190a533c1d2017840ad1b0283e70c37d4f069479b4797838040f8e00c0050e680a3a22a7da0229a0cce7a169c7e6f6c77d815c1c956655ac73264401389648a2104793a99cb6552a1248640188ac501c0682802c8889a63b68c780c00560700a3757b203804330403fa9004e25922883c9d4ce5b2a9509243200c8622b140701a0a00b2207169f8627a9d0d138199ecfd3712004f99698171ea6ee412b0358e1348b75c20cab0f3f19c8c1e36e38c195884d518d504a60daa66b0bc78027d389648a20f2752d954a4492190056280e0298f3a8c8102cda8dd0cc0d90027d188530d5034cfe68e7a1506a08b8577d805391956c43a61004e259228cc421506793a96caa4921900642b14098380a6440a213488cc8e012b1040c3dab966ec79a0949ac0d6048042d3f03ca2009f4ee14e2541306810cb814464c129a02002660841e5164c4674344c0667a7f4d9e45db0870b21b6965bd2302e3e0522f3b5ecc8f6f0614d443978d9883d9c830ae0b9d30df5439a22a7e683339e85677e9bdb1df603bbae557a84c713b103fbbc6e8309940013e9c4b24510853c9d4b6552a5248640158a0380a4d442c979b34d07a0a0900a7d7888cc8c41031e68c00fafe730c1643f60cb9f8bcff3c1a4ef5ebd9ab833e13280dd064f521fdde21cb8027d0a8230952a0301102935040d50a333aaf83e2c03b0674313e8021ebc1b0bb61335f07d882060ce98e65870b0480586a98464c26030200225aa01e51004ee14c25e1384012d7a98980c860b096a8879f674341867e7b3f4dc49942164bccf4143ebc58820669a18e6512014466a710949ea43fbbdcb1910e5c013e85411c0c254a80c0440a67cf29acf8b80e313ec38590d53130184b540b4fd3a1a4f4a41001384d2c33183c96132813d48009f42a08a95018088210a65f381f31418571a174173b199e186fac41028734c79a1153ec00fcd06673d0acefcbf9b4ded8efb01ddd6e212caaf5098e39632a80da9f2ee134b0cc620c7c5ed0bd9c0027d389648a210b793a96caa522490c802b1407014c7e84e59a77d8141a8956488b8514e443a618c6b60f1b32b10013e9c4b2451085bc9d4c25b2a94e9243200ac501c0532fa139669df60506a2559222e1453910e986319583c6ccac45306d538f61bc0f5aa004fa712c9144216f2752d954a4492190056280e04014c78ae0f9c82e74c37d50e688a9f9a0cce7a159dfa6f6c,
  0x110aa1879f859fe32610e0103e3803000063967089a3151aa094c1b004f9a4a8520680918051051c3f481601cb6c996d6cea133a5d076099e5cc8a0b39eb8877fbe052fdb24505b11acbedb2da121ab28dd66990206742b7eb0f6143ce466364ac03ab5959d5c326182002b25a8c4e9701a43d68a897ea0dee051eb5846d52d06ca8143410d30d9aaccee0857d8028b3e9cc8964aa2b1407068ca88550c3cfc2cff193087008354107c70a60d81800a58a00c72ce1134e8702153fecb2e194c642d18f2b038af642a58a009f4ca00aa3386808850309ce42b2ca48301801a5612172db5846d5878a50affb2ade5f2e194164d3190b463cb00eab038b565abd90a962998d0d9aaccee097868028b3e9cc8964aa2b1407014345d4eee27d5d9041575e2e234a43bf102f642bec01396aad954672b43c329d89a64f0cc108b358cb9fb066f3c1a3904b3bcbb8e309b879354635410449ec933384d2009f42950a710aa26ee412b0358e1348b75c20cab0f3f0b3fc64c21cc4a460f0815c1e36e38c13546354129836a58a33844d3a1c085501a435846d5842483095398027d047f361a0a84b0a42885d51ede02131b0b5a009f46216a7521fc1441470fd2058072db265b5b3a84ce9741d82679732282ce7ae21dfef814bf6c91416c46b2fb6cb68486aca37eb0dd66bd85064083ce466364ac03ab5959d5c326182002b25a8c4e96f5a2a25fa837bb5846d5842483095398a0d0434c366aa857da5e1a00a2cfa7322592a8cc56280e028680309ce42b2ca48301801a5612172db5846d51e008ca97868027d399136164aa33158a03814050d01f5fcd98334710958c20709a5866310190464c080081e519d0d18b3c9eaa6302e260322f685ece096a58514a36620f696131c72c649ea409941501b53a9d4a85004fa7322592a8cc56280e050140119440c732b0de024029eb54009f42d88a411080c82164bcd9a683d05048053ebc44664620818f346007d7f39860b21fb05ecc9973f179fe78349daa0425261cee2c2e8cbd426501ba0c9ea43fbbd3b1072c64013e8d429525234330422402b25e623321eb02c4bb8cd08e58c802350a652f552209901c627d179da1c2c1a0221aa619a10980c5e6bc96a8169f826501ba0c9ea4004ee14c254881500819a106a765e07c5c0760ce8627d870b21aa62603096a8169fa74345fcda7a52710942002709a41e4b004fa14e4270d84212291d868081701c6684169f9781f9d0d17f369e949c42508009c2690792c40f560ce8627d870b21b69004fa330a72270fc4e1b049ea21669a196f412014f81411930f6f00800985af0794593119d0d130199e9fd3679176c17b7762cf21c2c86da4013e8cc29c89c3f1386c20093d606a0d32382e60cea360a912fc10561ed2c2650b40eac592620841e36656200273225929ccc56280e0501453e9c6a851801d7c1f179e583b55ecc93419616e13b136619d933e169fa74349e934427a8b9803404859dc3b7154c7123a2846943e38030000a3a68089a71f570715ac7320420b1a67c51330e3dbb4c6c324a865b6d004fa7322592a94a662b14070280a0090b7d30671439a0f8e08a9f03002683339e840a3a,
  0x10819e4915a6001f4d9582b8d064920a5f3627ecf6202d89d69b8246dd59e4287ac91641d6fb396acb7bd1a2b4c003e9b2b03419e481238abce78429034c2bf28aae102b2e3060b260049a0cb1501b8a9aa099e5d275723a84c860b3a6ba8980001f6e6451db520f2fb04c2bf920c2102b91ca60b260049a0cb12e304020d2382c80f0138e812ed6f0e50e00771bc7808d4319541c310415ad033b38d4116f4f4dada34b49f8295b079f75d5ccb5f2ff740990c1675ba516e63c04ceeeb950c652b773ad0ac0e2ce98eae1400565b6d42bee707477a748da204922382f90a5576922da3c85991395c28038fd3a274b4ac2512fd41bdc2e5b57c7c01066bb4d20640c69c4eedafbc48f2818830032b5c02c8600963b8b208d3644dd937891c18010590cb00e2be88768b29ac801066bae95c90321688c26046898caa0e18820ad6819d9c6a08b7a7a6d6d1a5a4fc14ad83cfbaeae65af97fba04c860b3add28b731e0267570a002a857dce1507775cab2ae75a20dee897ec4e96008335d74ae48190ae46136898caa0e18820ad6819d9c6a08b7a7a6d6d3f32eb9489033269cfabe3f13a58020cd769a40c84213664143f4b10523401aae03d45b82ee63329badda4ab67c069143aa001aed33490b3eb039048c2bf38b7e102b7763e0b054fc091817479c0500651a6c566e2402c8b9300419e090371488c26c9cf5bece7e65ccc105ccc0c6c6980c9553799dc28835a0a587c0a89d2e875497d95fc2a80d22074300419aed3481a0c8422009b321e5dcb96e9075099cee71f028828e2c038b6b9960c5d39894ba902e13a5e8af95239d256a844bf52b099ce0401067e35d7090341084d97581c824615f9c5bf0815bbb1f0582a7e048c0ba3ce0280328d362b371201645c99bf22f1b0cb063295b824843b4594d640095419ae902b9184d9582a302f0415a3e07095fa8034605828dba72091c5beee13bb5389f4c8020cf0481b8a445c9861270b4b9d268331501a6ea0149b401384a11c4c740797d765d55a80345006a8dba55580013c73301496001059181a417709c780976b787287003c0de3a046471ea34da302e4805a3ce047368a00c2b3a2583093859153f3419cded8efb014d649584802712b8335d202654655879f10aa2167f1aa094c1b004fa30a8521fc1a5155955605c079857e72cd17d770815a80350582a7e0400833b9448d291131e297dd75f2ff740990c1675ba516e63c04ceeeb950c652b773ad0ad7a3ab85001596db50afb41bdd12fd004e5f8d75c1a08581050fd2041472d83c58072ee5c5b5b3a84ce9741d82679732282ce7ae21dfef814bee7e007e2e1107434158857a0716d6c59473a84c400539e583f482d83cbb6a1b022e9ae9adb2007dae0d056214fc48dbacb75ad10169a82315b21b5b400893f5bc689e8ca5f6598c85fc2a56072074357c7c01328034d55370fafe6cc19a3884ac610384d2c331880c82326040040f28ce868c59e4f55318171301917b42f6704b52c28a51b31078081d2f2382e9199285765e07a360a5d5ec1057098e396324f5204ca01b2a09cae009f41952a4301202b3505915324736a7834280328e082b3880140912409a6595,
  0x1480f81443479681cb9969656ae8d7baf62fbb1c485b11ac9a5aada12376aedf673d05066083ce466364802892c8a3d9628a3215881b3050fd2c43495006aba0f50edeb9984c35eb7963984c00a2441f4ea741a0ce40d7a5a80351f02a876f20a388692986bcb00e5d0796f2c2bad172d373098d41175d78dada7e0a5f2ff43059d2e844b94ec133cbb0b6b93ab86583140056576c41bea6c339ac2d24184a9cc50069ca84566e2402df76394d7c8a9c890b5d82788d64d2d5139bde2e06d091181739049bb576fb391f0338b71e8283304141aa79c8cc6c9586b4dfa81ea30aab342be116fe4bc29ef468ad324f52a2d548f7300419dcd957240c808d68ae0b0584afd18173003d1f032faed41b3966b4bbb493d488f7300419dcd9582b92064046b463295bcadd656d69db563fdc9674d21a780258ee6cac15c64046b4020b24834891e179681d1d4995d1a00901607e08dca34ac0e1f6b8b2b574099d75e7e0a5f2d834491f70044059cee743b90e9b79bc312818499c84c06149c11c1746c093c1a51a6c566e2402c8a9c7609de3612dae50af845bf92f0a004b5dcd9582b940903211b66d87c0a4d1247dc01101643b90e9b79669813ba7ed79d42673ee4bbb458ecdd2b520a38b1739ba81de9d50a687a8c2aacd0af845bf9ef468ad324f52a2d5401066cab8c847b983cbeac30df4a40d39b80a2ae7809cddb6769147a8c2aacc00ee6ca80b809dd03cbeac30df4a40d28ab8e7a1376d8723f0469a5bb73ab9caeb41ea30aab342be001367739db2a02e167721540be506e29a0ccec139cdb4f2ec004da5a843a6dc2473701c510f0138e812ed228e47e00771b87809db075672a5aca24830840ae46c082af40126832c0bbb4050fd2c43495006aba0f50edeb9984c35eb7963984cebd8beec71216c46b2696acb6c2da1215c84f013b76aedf6702350ed6f3d05066081bb54f39198d9200a249a29067b3b9d0b150228c854200f3661643bfd12e57c0a4ed7f7ed78012c7d3ad1456d8b4d701e35045773136b6a64327e0a65f207cd715576730980130883e9d4e85b1a0cfaf6d3f2e66c089ada6b80f2ee6332194be40aabb3eec71216c46b2696ab6848ddabb7d9cf41419820f39198d92b00eace54b594490610815c8d81055e9701f31b797d59421a986fa5206d052cb7481455c3e051b824414a1cdc0eb5b10d1e71444785ef0139681c3a04c7490ed2295c84391f8235e3d4615566f7a34569921a7c9ea545aaa8534ef4e8020cd957190b047b98041649069123c2f2d03a3a932ba347dae58ea8dfa81ea30aab390d3e4f5250a69de9d9ba8001066cab8c858238235e3196db652b79c0ccadad9abe5001595bad06e23b6ad0af8004d9b2b057190b03ed74fdf52434eb25f6ea00d686975ca44800a21a3cb40ea2d5400d9582b8c8582b0fb5ab4736a4ad3f7d490d3ac97dba8035a1a5d72912002887ab45bfa8b550036560ae3b190b03ed58ca673198c85741e560716ed255b3c012e5c2b8d3ac133aebce996bf052b80f3e5b0b7691a248fbd4b9d6856072ed245b47a2dfc006cac15c763216087ab16c46c513ad3e052dc123f5b4df6b9b0226b682b038db662ad8c62,
  0x12306b8c0e2cad4b68f74098840a73cb07e905b07972d335044d2cf55071773157c8a643298f1083be2bf0a434fa2d54012e95411d4d9592b0d8460d02b8a2673cb1d2b55b078b00e5da48b68f210287e96a00d6876f5ccc0014498ba8ac40e2089a34269c7e002a57071ff6555c80012f8133959c3942d03b0815ac75507831bf0c8e0ba8700912f878081d2a858068d37854ae26030a4e62b37250304805a4e16454fcd067377d2082a81709d02739b69e5d877744b062e8134a56ee75a064b85559a15f0978549ea40095411d4d95915c8c1ae16f8aeb420029cc261fa59d72e21a4a80355d07a876f5ccc2603297d95fc2a80d09a02299c89a71f570716ed255b3cd01136b5dbc246dd66202d89d8dd35d35b6607498ad32434fa2d5400fb6e3659cac057042a837d205f336dbcd37b2cdfa7b769183977690815c1e4eb20eac646f2143d6aedc1236eb275724405a860b44ec689803ea30df672d596660818d87058d15566857c22dfc97853de8d15a64869f27a9516aa0b2311d3a716fcaec00077b654a640d4636641df15d6f2818cb5d878099d78277d7c46b2da12376aef4143ce46b0921a6308b7f3de8d15a64869f45aa82c8d2bb02bd90b565b7d9c00823e9ded9339903518832382f06e0244be1e02074aa1601a34de152b8980c29398acdc940c1201693859153f3419ce6da79764ddf52c18a082b2975205c2192e215f08b7f25e14f7a34569921a7c9ea545aa82c8c474ecaec00077b6562753206b828d1f6b8ad982cad5d02673b9ce8139bbe8eee24105502f99cdb4f2ec9a6f659bf4f6ed23072eed2102b83c9d641d58c8de42875d79eb577e0a5b8247cb61b6d52aacd0af845bf92f0a7bd1a2b4c90d3e4f52a2d54164623a74e2df95d8001047d3bdbcd95a2b8d2648c2347dae2b660b2b574099d75e7e0a5f2d834491f7a973b9ce8139bbe8eee24105502f99a6f53dbb2eed163c09cdb4f2ec966fe576038b7c1646776b48f73a2d564f5290d3e2b4c7bd192f0a45bf90af82aacdb0236be9d225f0c9583c040e986307f6a8f0040083c6ccac457c7c0e3b5306da518004f950a40d010ff8050068527351a6d28182402d270b22a7e68339bbe9041540b84e8133bebdf763890b6235934b55b4246ed5dbece4fae9e82833040b8c179c8cc6c9005127126904520cf658a59208a421e0c846057016856df3984c40d7baebcfc14be5fe860b3a5d089728028920883e914773419c15af0d28dbaa1de1cb76008327920702e153761a51b7543bc396ecbbb458ecc83be4fef66b6b2bade503100512592a9348229067b259208a38190a846056fc020924034891c179681d1f4a1651c0090158820adf06126724ac304c069b0cc52709ca84566e4705c900b46c088a99004d13e964811b7a2b82c1612bf4605cc00f47c0cbebb0041942902e6f02e8d82a3e070415a82fb095f9801e5f561481a51571b8240083240e4702e1537705820ad181784afd1f033003d41ba2eed163b32fab0a40d20a525b6128aba3c2f7809cddb68e921da452b90811ad1ea30aab345bf9ef468ad32434f93d4a8b5500419dcd957240c9ad194c6df3398cbe41421aae83caabb5052cb7,
  0x1a9bfe8e938421df8817b00c78009a4b1aace1306809d0352de5eab90002712f6a95b9f20551aa5c325bf36633020a468353004e264d55c95b9c35a1dbe8a98980c8840a97cbc7e900050264b720734e290ab8a80c006a8a04c1a027241e5d601855b22181501b25a894d64009335cbc50d78103e380edc40c000a968063c0035520280d012ae1d5ab2d63b333040cbcb377326f6c9555c8fc959ebddf18a2d56434f8ad31ef4645bf87a8c31b0d9f1482c6800d95286a301d5aca163aa840ae0f064705d1a6f50e004c0648f2052734a061270b9a0ce72a1159b8900b22a71d82778b04325c2aacd2f0a93d480136823b9b2b23711835cc0ead650b1d54205707832382e8d8127834a3559bf9664e4a4790a14d0a4da6361b3e29058d064b85559c9ea4b3d7bbe30006ca948e1ae4844dada35b4df8295c079f35c5bcb1cc2674f28d2cf55071773157c8a643298f11d7b120ef9f7c196d8416402b909e0271d02411a876b7872871ea3116fe90d3e8b556eb365fc356b1e0749003b9b2ce37997960a1fa40868f5b078b40e5ccb4b2b5003a57456207283ab5942c7550815c1d7c5e0797556500694d5e700918578736e8024d045928d406e2a2ac1a53579455670091701e736e98578a20d27e048c0b9bf668f8317d7cb00ec1ae6b565abd9066080f5185559a2dfcf7a34569921a7d16aaa14d001dcd959240c86223f2406152b85caa2603070082b3887cbe00488a03418e46f881b396d8416402b909e0271d02411a876b7872870051241147b3b9628a3799079b3d6a460eaf6442056660841e4e656518d87058d001dcd959a975e48046a2382f373063e947809c81b376d7caeb7940c65b57580756acb33040cbc831b0e0b1a1ea3116fe7bd1a2b4c90d3e8b5577c60012a6cac94a460d55ebceae13f05256073e5fe5921a182c0ad7a25ca76099e5d85b5ca2dfd21a7d16aa75e31a5aafbb1c485b11acb6848ddabbd050f391ac03ab565bde8cdf67456980096caa08d95919c8c1aab8ca633099c89701e570716ed255b3cd01136b5dbc246dd66202d89d8cd6d97d0a5f2ff43059fb5e5dcb912e575708ec132b038f2ec2dae6583194d7dd82778b04de871c024b2431d90015c897f0dbacd56b1d9f141ea3116fe81d262b4c77c60ebc682c68012a6cac94a652306b901d5aca162c1840ae0ebe2f03cc2bc2eaad441a2803542dc29abd3e9938048880b39b80929e2aace4f5200411e2d9591b88cc1050fd204347ad83c5a072e65a595aaeda841df3a04c6ce295f84eb749e0267772a202ce7ae21dfef814bf78efbe0a2dfd21a79d78d058d3759b2fe1ab58f03a4b3e28009536564a532918340ae40287e9021a3d6c1e2d039732d2cad576d420ef9d02636714afc275ba4f0133bb95101673d710eff7c0a5fbc73af1a5fc37df05bacd59b295ac732462576023a74164667c520b1a45bfa074990d3c00ef6ca943518e2baebc6d6d0025d2a823f5b2b256118340ae3ca1681d840ad63aa83c18df864705d43804897c3c040e9542c03469bc2a57130185273159b928182402d270b22a7e68339cdb66efa960c5041594ba902e10c970aab342be12f0a93d48012a823656475,
  0x17942d4a2125928180e011f5dc4d518d5041127b36804f550c5001329a98373e3f80230a852068084b1848e5327612c03a60ce2ce4e009241d68a02207828a21237daedd669b02264081a59e63632a838ad3d34e2c67628025d006d2b9526a430247a891c8fce41204004e2df05919dc2737e0c00f076280883a0620452fd80beeea8a0b21dc874099e5c6840aa05f33419cded87775a0dee897e802712b7c3a9ae7e0f2e660b7694c0646808cce446d68ab8386b6b37048db662ad8c6208194ee00973d1bcba582b0cc7d1540eceffa0cc864ce114c642d18f0025d00692b4f42879d59ef256d091681d6eb3566ca003d1bcb0329dc06152b864ac26da878090783074bc8e0ba34ce1b26aa63891839857e172d80212d72b10cd60b24a6c8e74510688a9c9cdb542dc7609e59d138049dfa239ac13f02139bca6b24ac24df917891c18010590cb00e2da3c12488e0be42958fd38768b0035d1a602b10cce1d58c8d66ca790a0c8107bd60cece003d1beb43113ac4f814bf6bd1016c56b6de123edb2dd6b1a822696936d9862081b5a267642d83cae0e3ab88b9982b64330194cecf02153fe82ab8eb3844d18a99588a60da940ad31d81801173000c6c051ec069113a5aed252fb75006b454c50ea841471601c5b47801aea82b10c364d02894d62131b904ac21038e6cc599afb3d0a1643f46c7d04354c2326130181001336804f550c5001329cf89ae18b9edda4b510cd020f270022ca852814fb0e160c00f0db48bcf3184326832c2dc27626cc33b267c2d3f4e8693d26884f50b3b9edda99870027d16542949b6d96746707477a748d9329ac92b0937e45e2470600416432c038b68f04922382f90a563f4e1da2c01066ba40ac43136d46b45b85052d32190f815319810522b8cbd0ea80097419f8d7481a08426cc8550afb40b8670a83a666559541bdc01067e35d20572309951917891cdc1206004e2df0591800ef390e811a214be5fefbd4a182c8b731e0267775cab2ae75a225fa00833f1ae903a15c8c26cce888e6d0492050068e0bc565990a5576922da3c31a7216663f4e57c7c01066bb4d2064134e8fd3a1a0b36b3d26b0365179d884c70b3b8027d1861aa14a861133c72d3d380800192b01c701e02074c318d9304eac21031714c77942d4a2125928180e0141e36d18a9f5dc65621354635410449ecda013d54314004ca6a60dcf8fe9183aa638051e80212d752068f807179f05a75860b0640887ce86e86004298234181d664a15da402e5e07a360a5d5e8020a8e301204d6a038b4ea2f3e0c8110c160dd0d0fb5303651a17464c3179d87008c21007c70c5c501800c77900c730b5288496ce11128180e013462a7d771354635410449ecda013d54314004ca6a60dcf90aa9628147ad39bc0690009935d54a4338690a2778b81da9c39048880b38b708e9a37ab941d22803546bc2aab400ee47184a448137482e8d81246649e0d00144a0471204dd2240234d1c179601d214a96d1e0096479dc5621f44d4b7692ad9e68bd10d31441ad0edf30194bf9eb9e73f6028a0b225ca76c61d5d4575bca06333b3caed902154d86701a14e61ad01125830d31da54e606000a39341,
  0x14c34e87441ac085541b73fecab797aae409584bd68b01a447e9d43aa18584b595905226b69a8e090983a409e0097c9daeb933038b6b92c90e587605006535f04915d88178a78900b239e0768b004e1aeb6501a8ac440619844d18f33e28ac0e29036af642a58a660819728df2718d92b00eace4ea78d8020ef4692d1546a29838b6b92c90e587605006535f04915d88178a78900b239e01a4a900be3a932ba347c0a21a628835a0db96f2f970ca664f698ec0c008b98006360d012730d0f9592c180c00d2672229b02a571319a0f0650c0c3a5e4705c0a3d0b96c768b4ac263f4ea1d516b2b20a44d6d398cc11a530049daeb94813c02092282c86ec139601cf1b096d732c3b4a6d73419cdd40ef4e80270d75b1a8ac47061e0fcf9ba3aefe7775ca862009c4b250d75b1a8ac769341056b03ec26386762aa036a527b7c9c63632a838a78aab4f4d0114becacfa0bf85503b3aee62af913d68b01a400267168335da4b4501a84e4f8e4209ea8028022cd757295406a1393c2677759d5c32a18a002b2db6a15f7383a11950fdaf1e5d2ea134a56ee75a15b6a42050fd2d401ad16e1323333c72020046cc4071c078081b2a050064937064b22a030147a172da0dee9584d0ea84148ba65a1d2f0a4e107832382e8d298024ed75ca404c66ca19020df2718d86a43319d90ae0e2b63ca78ab4044d39baae412e193d68b01a418584b5959ada7319800265278d419aece5c9202a661642cf70fd80b00e2f3ca68329988b2042cb7a1f028bdbb884110db4b1679181745ceacda00c5013e9ab96329d881fdde3741aa036008d4194ca4301202a661030de0c7791e8280066310fc7c10050ec34040b80e33420b4f0bc0fa6032bf9b26e24c19a3884aca10b1840e134b24ccc331801c8cc622706c3010820ec34040b80e33420b4f0bc0fa6032bf9b26e24e212b2842e134b24ccc19a08146c610314eb0bb430e76008bb91989c3f0d860750faf508c13a8c810353b0b80e2d3c260329b8932842c9799e828bf999f5e200853318a9c3f0d860753ca68322ed8266230e16320430d9cb2de8be0f9f1e4c19a2f6eec61030e770bb40022ee46631138361028c632bb64b6c33619bc04f354fbb53844533bf45295b82484563391ce842054e4a63f4b5006b45b81cd613251a7e0427378ed1653592561343aa18584b595905220093b5d728d29a6d441a2402d439a003b93c72231114cc857070cc1056c78cb9468089be4e67c50c6c352289a73755c825c327ad16034835b4e6330004c9aeb95a235479432041be4e31b25601d59c9e0c2b33a16127c7ad14365d82c1401326bad154a4469a94435a2dc28296990c87c5398cc1707fa1d500139973f1aeba469a0c08214be5fefbd4a182c8b731e0267775ca863295b958cee79610b02b60f225fb2db69d5c2800aa15f6837b80272fc6bae9708d34180fe133bbacf2e9950c5d42694addceb42b19c840a74cb4829196db4eae1400550afb41bdc01396bae51a601f14c2269679b5aeaa0e378eead63ac6526408488606765c9d84b451183390615c16346361bd68b25a8914d81f2b06006152b85cb6008435d5ca5501a84e4f1030f64c5c5304eac7,
  0x13ab85d32d950c500155c19a5b6d42bee707477a7652b773ad08ca82b6d4859948bb506f74ac25faf034b3d541c56a08012e8335d68ae13208570576c260e1f2fb3de40097419aeb457245db07840ad201782bb51e700f95850f10c00c2e5b67bc8012e8335d68ae46051e2297cbfdf7a94305916e63c04ceeeb73ad254313ab84add1949990015216065b6d42bed06f744bf63f4e004e5f8ee6bae0d0663fce0e82737a561261612e49e0093bf1ae8d3411de69221605747f004e5f8d75c234d0603fa988e74139bc8b0e9ca091817489e1de8439ac1faf04fae8d3ac2e03d724f30b0a4c3091ca5601d59c9d1f062fafa0cf31fa5a8035a2dc17731990ca632129ac92b0992d468754004b9aeb4572b504319499a576c96d866c337809e6a9f76a7001387e3b9aeb8341161d9a500688a7851c10e6b04fae8b80f2faf8a6b230b08012783bb9ae91340f8f02b82bb613070f97d213a1395c28f367bc8cac7691ea0348004ba0cd75a2b95af33789a748c0ba460f0815c15da8f3807cac287886006172db3de46563b48f501a40025d066bad15cad0a3ccf4d31dab03806002ae3a031c8147b01a40025cd767ab9e515680894c1b698ed4a05030022e60018d834040edc5531c48c1e102b82bb40a3d0f95830030b96c012e8335d9cb4570a028f10e2ad8cad681889c6a08b7a7a6d6d3d68b13a5801fad75a2b8d0f02737a7a63633f2f4aa0e1d5cead683984c6a08bae5c6d6a2e83cb7480f814e95a9051c897ebd68b13a5ad656b92795c84434ac805f1d2447e9c0093b5d5c682c825dcb9960c4b40e94ba8b28e3a5e8800a21a56402f8e920ae420468a57601da2d12fd8fd3800fc77b5d7072340f908b9960c4b40e95db252ea2ca3a6c333a5e8800a9ce048695900be3a482b90810789aa7d12fd8fd39724f7ecf5be4e31b25601d59c9d6b2b7ad16274b0049e0ed7489a08a3e3c0590eff45b99f0293c04df75d3ab85d07840054eeeb216050afb950c670849499a5b6178645dfa21da2d06f744bf5724f39ac1fb3d6f938c6c95807567275acadeb4589d2c5671372a9401a51c113eba2e03cbebe30b08a6b20049e0ed7489a08a083c744857a3aba8aeb744bf63f4e004b252fc7735d706833744aeb796d86508478644899a372a9dfa250068e6b04fae8b80f2fafa0c2b82bb6727804922382f90a54840a1fa599f41a00d5fc2aa2dc2076757c8a64329799a130751c1056710f97d204f98cc1d32d20a44768b29aca03488fd3a875430b096b2b0049daeb927986304b0e0103636010015316038eda4a332b29641d58c994b1a028f60348004ba0ad7672d15c1e76ac13eba39048b80f38b70bebb00284dc60292a98a66082a036636329e2aaa0e34044ad3d0025d00693395ca43228ec32c18bc04f2bb63bf4536199cd61354fbb5389f4c8ed16535900271286b9808a084204ceeeb3cba654317509a52b773ad0add177e88e6b04fa64880b239b45006139c8eae149061001596db52f0d42bec92a11da2ca6b241bdd2b0904922382f90a563f4e004e5d0d73010c54783924830269925e1a4950ce0cc454ca7834a15d9781e5d5ec10570729834952017c752657468f81443,
  0x167c7401327f341561915c265105cead03ab164acef662083ce8923a80020cdc6a998c8600a0ae132882e75681d59dedbad658b24d41131040dad133b215c1c55c759c2269d0e042a80d995b21980ca5f2f34b49e7447fd1e4750004ca0cd5682dcc8600605502f941b8a69bd3b6a48f737d4915f22990ca6366800aa07494bc2916fe42be1b0236ad42443092ca9641d58c9a082b4f06a12bf51af0d2d273cb25f2f0049a0cfe6b2dd68a048190c2081cb3844020034f4e051e81c70192b244be65623462b078d801aea70f81c3ebf9b30668e212b1840e134b0cc6203208c98100103ca33a1a4f5524c062f6704b52c29eb3f03c36d2c59e4605d1729396329d881fdde4f520dd06132800234a952008590b3dc3f602c038bcf29a0ca6622c810b2de87c0a2f6ee21043368031400027f0c72311387e1b01ceacda00c5013e2942ed037419fdde9d8839632008d45d5252334e0e8ef4e91950563590b32272b85006192b078081d2f2382e8d7806cc11602a9036a98e2460e615fa9d88fd9ec9861081599020df2748e53059318d92172da5612f5a2c4e9725a8cbe5e67642e5a66a089b5a2ae3f9a5a50742001aeb75a2c4cc672baa0859923bcc4e6f34b4a5f2f0049e0cfc6badd208d303c1e68c0b91a1d3933244f0ef421cd609f5d1701e61613f67b261837c9d239498d92b00eace4e8f8317d7c53593d68b13a5c96a23f482e5a66a089b5a2ae3f9a5a40083b5d6eb4421e1201777c491a7f4fae8b80f5c93cc2c2930c2472958075672747c18bebe83209faf092d447e9034b4a5f2f0035d6eb4571fcf4ac3eb4e3e67643d68b01a40025cde6bae960af3ebc51a6f0a95c4c82004ba0cd75a2b90527590760ced5ab2d5ec8334d43e5f004b9bcd75d2c122649c986304b0e0103636010015316038eda47a52b0d587d310400a3d7ad160348004b9bcd75d2c0cc640f4d4c21c02460961b26a9586a98b18820d23d194eeac3eb7e7669692d83cb99cbf6bcea9acbedd401aba56b454c2ed2441df1601c42498147b01a444e971fa750ea86765ac646f2143de4af5a280240d75a968ac1e0513452f9b13edb310169a82315ad9b5ae00893f1be689d844d2cf36b5d541c6f1dd5ac732040c6c35212e32610e010364d54a195f22990ca633035b4c0a3d80d20cecb58c8db756790a1ef257ad165f6ea00d68a98a1d5000d75cad4ac430f4e42269679b5aeaa0e378eead63990206361a90971930870081b26aa50c6b69ae03caf912de5932193984d31e20147b01a419d96b191b6eacf2143de4af5a2aed252fb75006b454c50ea800753a1aeb52b10c801e9aaed401a2f6bd3edb28ab801266ba88df33050fd2641df4705e0090478ac420524c2679761ddd12c18ba04d295bb9d6800953a8e8578b844dad435b41741e560716f2f55c80012f5c2b8d113754a06274bd4b572434a9681d2017965dd1d2415c8408d11cd6061610ed165359225fb1fa74aec00093bf1ded75c2b93c68890c65ab994ba8b40e3a5e886672cbb8ae420468a5760774388ef39c9fc768b44bf5724f39ac0a6b230b0801277e35d5c9e469a0fea622c3801387e3b9aeb84f1c8d046873a4f01375098eeeb,
  0x1690fd20b6162aca043479681c595aba04ce7260a4e6940c3af172db6a5e1a495080c78152d0e5145158a05ec93843ce8923a8506a6009cb54ac2c0da9634a962c1056660841e4e65652cb4a1f1c01801091729e2a051d3403333b85106b434b900143f482d8a0636300c78152d0e5145158bfe8f23a8506a62939a50309786a4e1043479681c595aba04ce7263af16817b00272d555958a01b52c6952c5820accd7b83c9d65a50f8e00c00848b94f15028e9a02136b51741e6ede4063c0a968728a28ac5e7447fd1e234a91d4052734a0612f0d49c21f7753bb89041542bed0efc5ccb5d02673931d78b40bd801396aad956562806d4b1a54b16082b335ee0f2759696122e0f8e00c0053c540a3a68085542c36b69f8296ede5f35c5bcb0063c0a968728a28ac5e7447fd1e234a91d4052734a0612f0d49c21f7753bb89041542bedd78b40bd90efc004e5ced52b1300b1730290361aabaa638918381474a78a80212d5688a05c6559df8cf0f9fdc8063c0a968728a28ac50efc79d12234a91d41d78b3bb89041542bed02f6149cd28184bc352708004e5aab655158581e5cb4d773135046641934b3c00fe682d9566c10bb258313c04e538c3ab9ceee573099101675d7917017e021d39840bd90efc004e254d52b022d73419ca06337504b57246059681c4937166f02a0327e042737a302e8f834181045c28a71291108746e040001c76d21134685001540ecf321733e3a6967aa858031e054b493843fe8ee9cc205ec009c4a9f8d52b0211e5a071081459040fd20b565adb24660819588a60da96350415a1df8f3a24469523a818d8c414bd086b45b8506a6a98b4271029c48746e040001c76d21134685001540ecf32171a59ee9cc205ecffa3b3e3aaa1600c78152d244429384145623945002712a833f1aa560432d6821330420f1b32b114c340f97c063c31b19a42268d0a002a81d9e642e34b3dd39840bd9ff4767c75542c004e254fc6aa44ac21ae3e052e6133ee7eeb9710d24ba172e79c009c4c9f8e86a9a0ac2e300680916028746ea40d81000a98b01c760069a983c021a038b6b62ca39d42620735cf2c5b07973cea0d4c0138993a1aaba2b0b8081d1b86cc004004580a071daa58ad21119820cf8a18d86a412c18421f2fa4010b5cb3463c6b681958eac0e2be4532e69051c580716d6cea1339e58b63500c78f3a24469541a9ba730817b002712a7e3555456160dc08000e6240e3b145e1a4224fc099f144605d482547c1a0c08018f02a5a0590daf4e8f0be429521028828e1fa423b4d004e254d5682dd68903216411145212d9c2254c71a63b840ac0c0082c14365d8c9840a374605c3989479c05008018f02a5a004e255066b355a0b75a240c80a040224ec230610e41238e09e38737e188b8550e00728a28ac527087fd1c013895419acd55bad1206414028101031b24cec558075501b59c9d4f1b0041d68a4320965524182c83b27612c64c60c84105639451456323a84260e009c4aa0cd55a244ac21d09cb34efb04a86200964a14256220e0417c39669de46050041a4a900be3e94200287e8d04908728a8ed3400d55095c88420f8aa036681d0e60326908a5f20,
  0x10500486950692927080490a52b72b02001216aa845444e6ad83d33912e5a6ae0e1ab28ad639931cdf162ed244205105291e17c84940c0082c80b40e8e812b3950f51324181cafb276118018394514562f3a24769b23a8506a609210fd1a56042c64cab108020ad568280181c56b415f223504665cd34b496c1e5c8b0dad7a0d4d7692210287e8d2b02000df6aaa8802caf3a84cfcc6ba65a6b69c4694e75a15810006fb55722c091bf06716fbc48eee28830020b24c785f214a9081441061145873c22cb3a5158c769b23a8024843f4695810ab108020ad568280c00c0f2ee5cb7063a84d33b83a5d1441a9d889434bae52341a9b9d685604195950793801aad059aa8c04106048e38237ea1e2471e90418011ca2812422b02000ee6a9c81451973aafcba0f2dc1933b85106b434bae522877e3ce8911a5506a6656541e4e006ab4166aa3b1808244973aafcba0f2dc1933b85106b434bae522400510d2b2017c7c920a008348ef013bbec077714a862820acb6da857dce30a293823ad4494da8834ed4e27d322736205ec877e24e10f3a2446951da6d06a609210fd1b295b95810ab10995950793acb3b23a80020ad568280c04516616736d14e26583148c125760510688983776a13edb37048e78450aecbc0f38e08c2c27891c7a41930c0180192ca81649590763c2f5ab2e429533040840a32b103a3720a5d4c1b02002843554c580e3ba2dc1a42299065a22167c74c6c6018f02a5a1ca28a2b149c21ff478ed364750a0d4c12421fa3652b72b020babd52c69632600415aaab10c352c189c0cd2a739bdb05006950c4567196d866a9f139b1201778644899a47c0cdc12505f4e77c779187640050041a4a900be3e9438abc800a2903486982aab6883530676876f59b2a603232042676733b16042a5406e034253c54728a28ac527087fd1e3b4d91d428353049087e8d94adcac0846c154b1a31b1a5f2000415aad15588420676299594a80dacb3aa58d410a4a78ab404263632a8a261bea844073be1153f2d5c834893419ca7185a074ded8efb01ddd6595c4a81139160e5145158a05ed23a8001aa5604369f82936085f35c5ba41cc261f029d3ca20a5e8435a2dc1773199065ff47a0d4c868f7ddd5d6b62d038b2b83bbae54089c8b10efc5514400d56815843024605d3ca6479c08e6d140b92307840ae0f9c0f8e00c00028e8063c0a968c37d39df01a4477d81422022a7e68339bdb2538c3bbad02f696ae4b40e2cae254089c8b0728a28ac401046ab44ac52812302e9e5323ce047368a05c9183c205707ce07c70060001474d01133e28a42629ca105ceacef6dd6b1a8226d6899d90d39bab83901b32b64330194cee1441ad0d2e40051a5a43f482d8d4031e054b4f3a248ea141a9cbf9e4347986fa73be03488efb028440454fcd06737b64a7187775a05ed2d5c9681c595c4a81139160e5145158801aaaa2b14436a92600208a652280c0440a13019078db462a656200264d55ba9cc050ce07cc50615c6805098e00208a952280c0440a130c41ed2c6805098e2a036a5d24f8d0a753acef6dd6b1a8226d6899d90d39bab83901b32b64330194cee1441ad0d2e40054be5e69,
  0x10b00d22710c964008e158782819e806cbb2db0a302ef0c8cd53e2736244e26e091103e2a2223e06716e2805c051d340443b201cef8ef230280209210e5140d2534e6f01b34c0652f97ad83cbb973a828b948aac3333b85106b434b90014434a8fd1a5604506a60090b559c145fc2056602841e3705064cee1441ad0d2f41a9ad83cbb973a828ab0cae522400510d2a3f46958100090b554e50e806cbb2db0a302ef0c8cd53e2736244e26e091103e2a2223e06716e2805c051d34032cf8ebfe8e3b201cef8ef230280209210e5140d254cee1441ad0d2e400510d2a3f469581141a980242d5558657f081598029078da9870a531b44751b31013921e0206cba292c074aa8c0b858062736244e2192c9103e2a2223e06a032854b511a54141933b85106b434b90014434a8fd1b41a9beebae81339d68560400242ea6aaa8286478084884c47c1a0c2b0f98a131c8d0e1501b5298d4e14688b8c37d0a968a2b188d2a0a0c39df1de460500412421ca281a4a99dc28835a1a5c800a21a547e8da0d4df75d74099ceb42b02001217535554a03285d1a5d0d0103b71149cd28184bc36703348cca6a9f139b02a5a49c20929e9bdb2543196d8652b72b02000f16aa811c450f192ecb797998212e191958f31b32b039009babe3ed21133e28636180265107d3a9a0aa5298c36a90100234a6520e02867bb376f2b72841e36656244694fbaeba04ce75a1581000993a9aaaa5398028184a9cd2f0d1472670330d9766f6c4605e543147c1a5b6148c120c2b7809d441a84c726a9f76a713e99139b1501b221314a2e53c540a3a0a969270894ade0a0c30df4e77c77918140104908ac081ca28a2b100355a2a0060ba64494f09cd8900bbc04244ce23e0d0615c2638a802c5cc08d2e8685ccf8a054b50506186fa73be3bc8c0a008248456040e514515887c70060001474031e001aad152a80182ee84d53e27361105d2db09253cf010a3cbc1c02186fa73be3bc8c0a008248456040e514515887c70060001474031e001aad167280340c170b8526d840ac8c0b83e702a5a828303e38030000a3a018f000d568a80c048220b82e9183a371f0815a8f3707ce14d5e454e1c024ec139bf22152d414183b20186fa73be3bc8c0a008248456040e5145158801e0d5502383c0c10899d35d75cb9f4295d079fb647cb616ed28a0b4d01189d68d6d66e5ed659d30df4e77c5ca45de4620028140121a541a4a900be3e6436b44cec557071501b56c794f15680314263558854b1a1ca28a2b179d12234a8ed364750049087e8d73ad0ac0800415aa0c380a30a8eb54e6da494dcb0622736288352bb0113069f6dbb8a26e091cf0861614986125952c83ab5c7194a471c12ed24f123b7c58420503002414a02c9239451456293843ce8923a8506a609210fd1b295b95810b1932ac42a1318023f056a9931c65292ed24df1610814414a4785f21222d03ab395490602b38c9d84900b9801e8f8197d76f3a24769b23a8506a63f46958105d5ea360ab1932ac420082b55426369ae03c6aca2df9b33912b838ad6380280de5d2a8ca40290ce6f6c9cc3654314b0625b614a9cde0271401a6a9f76a704e6c77918881f,
  0x16ca9d42900512057098e41e4ea80dacb8ea78abf052d0113ec580b234aec10582a96301b2ecbf8703a4801f0ef6cb499cac469a08c446d3f0526c08bec5869174bf86ad8f34044d38b33c72a8258080119308146e1c02296301b2a05006172c1ada628032e05e2b3887cbe071f064b903a4d16aa41df4869e007c3a1b2912b098142f0f2ee62b7964c864e6134c788ebaf3f052fb161a45d2fe1ab63cd01134e2ccf1caa0960200464c2051ba96301c0206ca8140185cb028030ace21f2f81c7c192e40e9345aa801f0e86cae1225620098142f51abda265669b022dce09adb301a14bf86ad8f3404503a4801f6d9693394868050b12a420fc805f06c847490900bad6566161023448d162e49f26d7c7e9c3b45caec0575b802712977b5d1c722f140701f089b5b46b69bf052b80f3e6b8b7963984ce9e52ee6332194c788ebd8bef82dd6699146af1e1a45d2fe1c0684ad8f34044d38b33c72a8258080119308146ea58c070081b2a1077c1401d16ab21a7c0e928b7f064b8071f00258d92b0782c0a1e6c5d5c47db66603235046672236b440144974b15e8a34158803c972e83ceae22e66130194ce44ae0e2dda4ab67802892e561a4ac40173215c1c330415b1e32b35a0226e091a79f6db5556cf34085be4e67c50c6c3521f2102b8387c86675acacc2c25c93e4daf89d2deb4544bf4aeb70d9760b05004a5ae8d2f140593d7e5e8aeb73aba8012989379708834108433d7e5e8d2196f938c6c95807567272badceaea44bf5eb4589d2c012983b5d70b42107dac6a29b7048d3cfb6daaab67b7c9c6364ac03ab393bd68a0083b5d686921064a6d3cfaad9e689f9adb2f5a28020efb6bae168562105394e8132eda8e7ae1b38af814baf628b7f1077d21a795d6f2818bf78f0582caec00b2306cba00974b1f4ef6cac9588d230304eefb03b5392a18910172db69254338c00a4b01601a44be192b078328f8191d34a0063c48e0c0082c931e17c8429295b8248456044769a9384054b4006a822db38c2cb06244c1caec06e093b8a273c21857f0815c1e0c29382383e5158a4e11295bc141871c13c48e0c0082484560402c931e17c84291da68e514006aa80196d9c61658312260e576037049dc5139b75441a4fc0852584605c2c034897c32560f0642a5a49c2252b738e09e2470600412422b02016498f0be42148ed34728a00355408e0fb20cc1057070ca5256c79be2c68089561f67c50c6c3698ed484b030023261028dc38040d975181754c712307840ae0e19018f283538283176922102882948f0be42148ed347e8d2b02000d547078321c56c795ec868088cc1067c50c6c33294948196f8b1561f698d14f1b018f283535da48840a20a523c2f908523b4d1fa34ac080041daa1e0c8aa076780d0a64326808a5f2067c75ff4798dbe8435a2a60840a20a523c2f908523b4d1fa34ac08a0d4c00d5692ac3f8e5a094ca526f8b1e744a0d4d76922102882948f0be42148ed347e8d2b02001076aaa948193211098f010986faa1220ac328f8341857098e07cc4a80dc6870a58a33828a7281cef8ef23028020d25054b4394514562092115811050600242d50a010365d0e9551817,
  0x11fee55f1f2ce99a42296edda23a9bc3008004a0600636499c835c8130180e3e0c9710af84bc2a434f159c400ee6cb39227414020ca0e2ca38af17200287e9675cb88692a00d5741ea1dbd73305bb4a603234046672236b455c1c55b18c4102dae4cec5960c5504b95db23261028de6c330e0114b189ac2c36544906028034a9cc2e580c9712f0aa2d540138974a1b2ac3a1a8c8290f1906737b64e5432a189201729af91538ec13bc4c73585a4830953991cda28e42402e8d82c10b4272b850068f2f05caa1c0207cc51a1c296301b1b4b5726fe5808005a073bc8c051d15d68594702b82d0113984c40050fd2ccfa0bae5c43495006afe152e83d43b7c06ccb9984c065339134e3eae0e2dda4ab679a276de123759aa76201c7c192e25e1503a4d16aae9aeb6eb31016c4ec715a60025cfc7db6558652d370e012504c8e6e024a7800f1489b84c6318ca6bf2bb63b04f36e63c58247368a390900ba34a4192e2cd948f2f070081f3146870a58c29d880096411dcd937194345a0f2ee5cb9982dda4eae14c06468089581d33911b5a25921ab8a40ae09adb2fa14bf4b4f97fa182c89729d826797616d7275e34b06329afcaed8ec13cdb98f16091d3501a1280a2d0111bf972fe1b3c7202000146e1c0207cc4d38b46870a80da96309f8106cba071f22dfd03a4c5698a7622b58eb3653759a00823b9b28d329481c592195e2e0ae3baebd2fe1b3c7202000146e1c0207cc51a1c29630a76201c7d03a4ab58e75e32cd940095411fad9329688c1a2d566202d6d21a276335b64012e8a401f6ae5494956a20d1556727a900208d9592813c6e2898035188b015483854c5a3662690883c49688e80800038f94ec467c75541c56b1c00d95719404490000c6c051d06808d01107cc4d38b46870a80da96350415c2650cf8ead03aaa0e2cd94ad63a9d8864d5ac75507831bf068e0ba87009128074aa1601a34de152b8980c29398acdc940c1201693859153f3419cddf4820aa05c27409ce6da79763c48f2c18830032bb011d3a0b2301c7c192e15566857c25e1527a9024843f46ca56e595a9ddd00077ba5b2ae2b91c36a502a9e36a962c185666084164c6364ac35c6524b4474040045cc0031b06b91098387cbe071f064b8009b3655c912c0f850508eb3844aa0e34c68ad63a9d8800682b8ca1e011258e64d5ab038af914c8652f220fd1a56cc2e65a595aba04d31b33aebd00153f052ffa0aae3afbd4b3844e773b447474db81001377d1ddc4031b4b062820ace5421a024a6d6817c920161f314d37a454cc68049eddac64ca58d1757b0415c1e0c1d2f2382e8d1742638d38b01c7c5559a15f08b7f25e1503a4d16aa474e9c5bf2bb0001f0ef6caa52002051052e43495086aba0f506dcb797802892f5c0f8883298cc267225c0795c1c5dcb96ed255b3dd517341125fc32b0b95b1e680899e39010000a370e010ebc60f98967278d00a0c2b52c620b050d9740e3e81d248e9d95d81a71684c7000f877b65528d170b8d04497f0e0749a2d5483be0591a434f003e1ded969339588d2b1185db458f00b9bc83c6ccac423a68f2ec9cdb50af845bf92f0a7bd1a2b4c90d3e4f52a2d54012d,
  0x1979acc85a81d25a23a020000639038f8012c773659e90461d0105adda7f7a716f91d3a5559a5e14009a419ded948170ddbf95d80e2df23a7416467716a0f0650c0d1c172aacd16fe4bc29ef468ad32434f93d4a8b55004b1b2d048230e8642d089a716688e95005020022e60018d8351867c500e3e003654a64194bcd731b302775001517768ffa0ac592ce1118821339134e3e67642bb5b03a4c9ea40096419dcd9682812074321699262082c368676417376aed69c5b9078d99588a00d298709fdec6cc4912f878a4fa14bf6bcea24296301b2a05006172c0a00ca34d8acdcf97f92016860b115388972bb04e7609bc6c279764b062192e155668b7f49ea4475009ce4920c256193619a5e14009c4d2552877364e8482d190c92fb2bf85501a12b63cd03ac0e921b2a05006172c064b86b6c80271287e3edb27414878a5c597d94dad17f0a95c1c80d095b1e59c9d56c6681d60c2b310403e6284c70cec58d0e1501b53920ca525006a0b054fef51817489a016432c038af174bc2a07492dae5d2e83b04cf2ec51a6d1e7052c6036540a00c2e5814018566e2402c8a9c7609de3610c970013496ca9dcea6c9d08c262404cf2ec3ab86583140056576c41bea6c339ca84900b94d7c8a9c004d1da843b11914fa9b0cd04159cdb502e1960c4e91794adcadbe95d80164642be2434f004d1deea6c905068d1f110ad985ccb5d026759edf7004405a72a173b9d0ee440b84900b229b0e86995d808e9d13019dc34149602c030a950340436b443a375bcbd5c1c020025c6a55c740639038f8325c45bfa0749a2d543e5f159c400d967ab12280089a5b06b69be052b80f3f6bcbb97001f4eb5b1b0f6297ed79f2d875098d01174cb4d6d35c1e4dad1570725c6a55c759c22698d1f7004405a52ea73b9d0ee43a19516fe81d254704229b04c06149605671688e80800018d834040e9543e5f038f800ee6cab122171a0693edb508825ab9376d8723f2d03811b92cad5d02675cb8ae8d5d0787c441ea32434fa2d556f2f004be50ee7336570a2221e64cb092410566967c1e36aa0e19492a61a2be3e1f2fc260e007d365a6ac48808686a671965e6b04eda5bb73799c7a8c42be207499bc312818499c84c06159c52f0a003b9b2ac489d05065912b8a132190ff732f359674d2ddbcde18940c24ce426030a4b01601854a81a3acc642d18f064b8857c25e1521a787cbe2b388276c6f338f51800773655a913a14044d38b33c72a8258080119308146e1c0229630071f001b2d00f068ea133bbacf2e9950c5d42694addceb42b038b68f74cb4840a5c1107fb92ce9a434f20a5e8435a0dba8b55004be58ee6c9d0106b194c6cd339140054ae0e3fe82ab8e8025d0267ab0d4580b0f0500696d844e6723a6816402b909e027500687409046a1dade4fb6c72871ea303e5f159c54704003b9b2913a1bccf6b940c6683396ede6f0c9ca8528182402d2672229b10af84bc288e9d95d8000ef6c9d04e69099ddca79762202d2c1e21dfe172c3e05e280322dfc1f2f8ace2007436522742b0981468b5ca0413419cb76f37864e542940c120169339114d8857c25e14391f95c84006ca84e84613824ce50,
  0x1761ddc53950cb062820a920161d2f4a6d6817c9153e8e0bcd0dcb1932360a5d5ec1057091741c192bb011d3aee2881c7c857c22dfd03a4d16aaa532001b29001661d0262ba35d67b1f1116f2f5cb4e5c3235046672236b4401449c4c254fa732bd00681ca347c442b661732d74099d67b5bcbe5c3298d9a002a7fd059c2299c89a71f36b455c2c68c54cac481d268b5558c9a72a12402c8a9f23a75f7a973b9ce8133cbb2583194dae57603bb89041540be6686e2eaf6082b848b9dc51838310af845bf800d953a406e8d1f110ad985ccb5d026759ed6f2f970ca6366800a9ff416708a672269c7cdad1570b1f7a973b9ce8693bb884d9341054dedb29ab102f94f6ecbc0f9a1b8bbb458f02736d78d84f2ec966fda31532b114c1b54c70c2bf2aacd0af845bf92f0a7bd1a07498ad32434f93d4a8b5552990164623a74e2df95d81dc518383001096ca405d982b91dd02675d79f8297cb60d12495d81f7a93bb89041542be116fe004e1dee66cac15c80320b1d92c061e0272fe19ddcaad8f2202cfb1633c72d03aa1dfe696c1d78c020034e2c1f313e05d058286cba051baa0371a1c2302e1c35ace4ea78da3e0c071f22dfd03a4a94c80b2311d3b2bb03b8a20083b65200c4d280a246e61bdbcec13c160a9f8106cbaf1b0a302f2c2aace4e8f83418d5377d2082a81709d0b4857c001dcd948144883fdcae65a595aba04ceb3dade5f2e194c6cd00153fe82ce114ce44d38f9b5a2aed6b462a6562298d4094440e9321a7d16aae773bee00880b21dc8742d22dfc00833b9b290356b4ca4957b44d87b75099d2b52c6e56e901f1a806360d0103a5e4705d1b05820ae131c0f989501b8d0e2434f52991cee77dc01101643b90e85a45bf8128800419dcd953240d42674cb5d67b5c1116f2f970ca672236b455dad329aa8b5573b9df700440590ee43a16916fe98d9a002a7fd059c22688e80800018d834040e9791c1746c16082b84c703e628d0e00e3e69c59501b52992074900419dcd9532407c6a133a65aeb3dae088b7979b5a32e352b892ad63c0e9345aab9dcefb802202c877222dfc006cb3cea651f008d4040e97836364705c040046c140a3a820ada02284c71a7160f989501b8d0e14e94839559e5a969200e3e5299000ee6ca40e85a8fb4844aed6b462a656233cb5072acb49000773654e903a2506329afcaed8ec13cdb98f16091d34a028c160a9f8106cba8c0bace4e8f831bf50092a8f518009641ddcd948154781f3105cab1a1c02c801c35a9e363a04c191057210e47e3d46294c800963b9b29004954d61d1bc19100400020b4031c81c7ca5324b49000773659e903a16abeec13ca090f1b08025aee6c9d0901b53b11531c326ce102b586d20abd2e6ece2884fb6c7409376d8723f1ea30aab345bf9ef468ad32434f93d4a8b55529900106773652009440103e620d97634384605d4f1b47c18010752240386b1c29e371b3141b5a1e022be44656386cbb32192b0d48c2d4bcd6a5320746e040000c72071f4c6cd00153fe8303a480258ee6cb3d2074041682a817ca0df534244db6e857c0025b2877364e848b64a89136dbce6da857c002692d943b9b274241a95ac7,
  0x138074bc17060011e260f018b22a03060062938054a88e0b868f8918385c18d60100212a446098a307840ad201782da8c3d2479c050061596430030a9511aa20d2154b1467089a31e35b41581c69cdd5720972095ec8298b02e0c6b00a023a004ca0cee5a19c90262804ceee83cb99d02645059cf5c43bfd122f003e5d4741c0e14e078d989ac02002903e07adb78491416b75ad11b11a8ecf83f3aefe7775ca863131e35804009c4b250da5b158923091b024f2b2e03d681d30f49672747c18bebe928f8a62c0041ddcb024098903b6928c0c0052b0c063631040340433b2c3e560edc568440c00d1a6f0a95d9ef2808e80a080b831ac02004b960ae48190502723c9e0cf159075ac02004b968b0572302844aa3580400a1902a2d6010024a3ea735804008f8f696d601002263ca43580400808ea8ad601001ea3984b5804004a8d1fad601001122f7bb580400418b964d601000a62c45b5804001d88cb6d6010002e0c1eb5804000282046d50436404006b0084ce95abaebc581d3f052f96c1a248af1cac45c6563ab0681601854a81ae40a45efb802202ce773a1dc874163bc18900122dfc192e001b2020d284409f6dcb5726edb0e47e5a070237257468fb563d464869ea3824a5d477712082a81709d058857c114d826030ace2b1171958eac1a05806152a06b902917864b8ef0624004af1c801b2581d099d32d759ed70795bb4a5c3234046672236b45470473b9e52ea7dc01101643b90e82c45bf88a6c13018567135b426321560d02c030a95035c8148bc325c778312002003655e391e02c8057210e81208d40e50e6e31cb6daf013ce066ed454d616272ba48301401a54e6473685cb0192e0f518978507cbe90013bc1877714ddf4820aa05c27416215f0006c8a45eeb950c4ec8a94d7dd8279ac2de263490604e574a9cc8e6d0a00c50650b8d15a503799e5a480c9710af84bc2920027783000d93a0b2bcfc293aa2f295b8a00c561789cd2f97f9d5c8860b3a6ba89803e85939064aec00b2322dfc1f2f8ace29001001ded9064c575ca990c9d068988e4af1720a0dd63a97f0d9e8056c79a0750d95028030b9605006139a66af93ab85002c0c97116fe81d243e5f159c520020591a5760003e9ded916571cc377c0a4ec137ed78f2e9003e9d68a3a0eb88578b9050745aacaec07570cd5f20098bbdd4d9408e452fdaf3e5feea132182ce974225ca007d39914771b8b0ca49578dc06360d720527373b9d28183a6dd270b960c6683394e326efa3bb8904150c9710af84bc29200295d82720c003e9ded9400b05cb01600270ef733655c80320b11a3e2215b30b996ba04ceb3dadda52e191a02331909ada0ac4033845339134e3e6d68d16aae7739d36f2c18ca71877714aec0d11d01000031b06b902939a50309385cd06739064ddf4820aa15f0978524004192e01c7c007d3bdb2af400dc4ab565c185666084164c6364a94c90983a4004006cac4c82e2c05878280315d6e27364a0624405cb6da495087cbe2b38a40040b2311d3b2bb000272ef6c832486524abc7331b340054ffa0b3844d11d01000031b1a5b01a023e004d38b07cc4a80dc6870a71bbef52e7739d02679,
  0x1699052302152e226ffb2adcff2e76ad596af641982065312c64ca382410566907a402f0928a34ba432e23c0c1f03a94a5071c40474d601000c42607969b75637ccde42893cadef585a075bc7759b28865c51c112017478183e0758c9a082b849451a5d5294a0e386b009ea3900194c426310ae127c82c14365d6b008010652234ba0f2faecc2c25006a4d334fb6cdc5875cb9741e5c97d63262eaf54704820ad2017849451e060f81d4a52838e0865c5bb49ac0200230d2621303ebae8133e852e75a3f4b0562cadda4db6abe5b000752c0dc6921098b0592ba34df331f02a4e4f20a456ed26db55ac02002e560a2349084c5f412d596af8f99820d23d1958eac2d9a0b92fb75006b454c2ed25071c35805011d50c80003110c4c5c6599a6a653bad104b194b7daeaf68c88606c08c9c9e6b69ae03cb72e07c0ea52941c705b47aed252fb75006b454c35804f51cc947d4320000d06221898b87f5ab2d5ec833040ca5c73cb20e386b00800b734188b4262e038af172cad4eae47409a565443059f36275d791701880b5f93b8ad6dbc7758c9a082b84c71501b53b114a52448be263c7a8e40106731a0ca5a131716ae8131601ce79615e2e75722d83d2b2a2182cb969baebc8b809a822fc9d9a4b72fb75006b454c2ed245b47908b4f9b14405b15ad9b5aede3b9bd5cdbab2c646ad639435ef214190212795bde4a6765ad0705f5f2245f131e50c80f51cb580400839884c38194c66133912e03cae0e2dda4ab678025cba561a4b61e5dcb9729175098800a73ad07e8d2b165d35d5bb49f429344edfa587cd8a202d8ad6e263c0037db4b0371084c5a0716d72595c4b0932a22ca6bf3950bb0aa48243bc24006d2d9606e2b1084c591f8e01208008f5120d251c82520499c5be0b230ec471f1e801de6e2b108243f1c02410011ea241a4a3904a409338b7c164677155da452bc5e56543ab910c1675d7917011d88e3e3d448bc00fd7c2c0dc42131613cf0139209000773b160262a92818019024c16432c038b6b9960c6535f049163e3d004a9da56211154248244e0fcefb0358040095be1d4b0131508456cc023452bb0205c2e8133ba1c741c39eb8473a3e05339c0bedb2fd9e9a822690c9cd60eb971b5a8434927d74ba0f1701eb92798585261848e52b00eadd08df2717d7cb3938ec46d60125469131e14c59251f3d4720083ad0c4261c479581c680895ed169ce8d81132e51572035b4e5d995c151fb3d3495487b52be56576023a75dc526f9396b2848c1e102b31b0d9f1482c69ac02898f1ea39004194a26293215c1c330415b1e32b35a0226e091a79f6db5556cf31b0d9f146b00800de529a48455cbbf67ad60144c7800833797090341084c54c99bdbc473a3b04f3950bc53c48292546853160020cee5a240c4262965dfb3d34b55b4246eb34c81033942673121a49741e5c93e4c305b99a472958121be4e6b00a263c928f9ea3900419dcb4481889026290a9ff6581d9e5c82991415ec833040caca590756b28840ae0b1a31b0d485283921ac02808e800ee581204c482ea30a21a3e4205705b5187a48f0307c0ed60114c5800833b948481314806192c854a82a030680829,
  0x10087d1f032faece6b0506193edb28ab8728737049dc2778e1e576c9b0ce6b6b76d7e720c6b008a62c22824012930158841d932c03b0406ad64aa7622cef6f61419020f3ab18d98dd6b368926a3b19d90b797cb816f51cce418d601002592857980ac1a06ca4432d5c9681c595a90d2461613a04ceb3dae83d261839eb8b73348e5305933e052b00ebf6c8dfac2d64aa7624505ab3bdbd8506408446b2f3ab1a5aa636636830fb6cb75ac6a05ae661301919d906d68cce45131e2245f251f35804f51c8025caf2b02c081b30074bd1602a382ea98e2460f0815a909907ce285546f0694c5845048540e8d0787c0600964a208a6301581a608b014340454c703a5e840ad1d9b521320f9c5106942204fb6c72870f80c2a0722824012c944114c6f301581a53836416b2b4805cc2ad934cd1f032a035469b50618a2ae1ca1c900b370488e9d7709dda4578e1e567e75cb886925d16df2d855b3cd01136b455a7a69c7dea399c8311a0f6b008a62c22826023a004b95e6a2b02e068e0e2830c6e0c4acfcebaf22e02fc14be6c4b191c405af214456b6f7ac37848fb6cb75ad390611412d60144c78f51c801b4b8359583127590760d905acacc2c2934cd201751e6c728728aba720c6b0091a0f0f80c2a0722824012a58238de560e09dda457784886925d0796f2c73061e38722826720c004a9f4ea5c228dc560c09dde1276d7c868f940c4b40e96bb0b2b53c04dd0263b8dceae443059e38722826720c448bc012a7d3a9cc8a37158310d4b03001390615830030007c06184a8d1261c0025818030b8302a070006006721301800930e1bc4c06002341e6c1301800450495c4c06000540e1d5a93567270590e0c092c038ae2a5707242952da3c8425378183e0758b254ac33103dac02000980c618c12c38040d8d80400038ed5286691e8d6d05607156c66db303e0752b0cc40f97dba8035a2a608425378180a08808ea8640002b84c1c721d22e860b4aca8ebaf22e02f9b13f27710169a4b715adab4f4de3eb4e3eb1649881ebb494bedd401ad153042129bc0c8917c4c79011d3580543200015e57130aabcfc9dbab88692dcc064ad3d378fb339134e3eae412d49a414702c8658072c5921f03a9586620796d1ebb494852b2fb75006b454c1084a6f0344c79011d3580543200020c56130254248b54e3210415a402f0928a34bb0793ac83a57212d65608009855b26154aec00b2303482ee2a9501a3c04bb5bc51570e50eb164a3c0c1f03a9586620794c583b11800de2603175181783af923042f6bd4533478183e0752b0cc40f28ab9ac0200498de2615689dc4804908e6dd24a6cac59510a96ed23409562c96db30c40f1d88c006e210984a0a1fa3482912b16571135bcbe5d3533b2d68255db515ed1360443e0752b0cca7735b59b8246f96962c96db30c40f6b009ea39001b8d042130965cba0f3a8b0b92fadda4b1649881e00511b8d242130a8b0eb971a226ba0f2e52240050fd1a562cadcff2e76a402e8d2ec1c4a653bb7cb4db662c5928f0307c0ea5619881ed6013d472005a2b8dc42130941c5b5c965712c3b4a88b29afce542ec2a920a0ef0915d1a6f998f81533b3c9c9e6b,
  0x15c81800ba580292240030017206050fc1a43030008006033f424002181a028a09001fa120b2245e87070011412721d01c00438382677049e41c003a039c68407000f20e0aa0c5c8107001080e7ccd01c00408386739064dc1c009a03ad92a008026e0eb04a802007782dd72a00800ee0965ad0fe669aabcfa653bb7e772f979a5a4b60f2ec16b104ae522400510c0cfd00b58041f01bd473131e0fc1a0095004892f89abd90b5c719820f3ab18d98da12375ac653b9a822df9d9a5b0f814beebae8133ae5c6d6a2e522400510c0cfd00ac4121503a341ef51cc4c78e7070fc1a00952ec171d555d99c2233041a31532b114c1b698ed4a05030022e60018d8340488d883a5e7c0a51c177dd75531c48c1dd026840add72e83e71741e50aa96e6630b096b25930c1ec2891ca60b2679c8cc6c937e45e3875ca44800a21819fa01028203e034683dce0e228242a07298b1ac02928f9ea391f83476230482e720c004a962090f2dcccb927ad64b26183d8512394bce46b0032ed24d6014947cf51c801f8430305d221247819be144683c00fc5810c0c618c12c38040d8d8040052b0d5316038ecc410691e8cac75616cd13b33b39769297dba8035a2a600a080f80e023a898f28640003f1be430a4e4ca775da4a5f6ea00d68a986b009ea39a190000de58244861223a4672af3e994eedf9d9a4b6ad3d34c76060000c6c1a020a4e01d2f2ed252fb75006b454c0980cd6013d473131e40474050407c074320001f8b04790c0ce43a45d0c1675d7917012b005122f004a9fa015a1580200738391a56008007e0d2115802000482c88b526cbedc0b21d006a580751531214a96d1e4205ac41aaf008540e8d0787c06d60150c80002b0044eef093b48af1c3cac166f0a114133906000ac4205c0d1c1c5061a560b58836720c22824006f2b05321070ca402e687723e06580702322a0c31455c394396d726e094b062ee13ca43aed2290d24ba0f2dcfeb92798584b592c9860f61448e52f391abc02f1c3cac173906358048d078ec464504c947cf51c801625606c6d4c0d83208c2c25ac964c307b0a2472982c99e7235802e5f135ccb5d02673d70d2d87c1fa536b96ae5d6b69a0ccb40e9bdb0b2b857805ac02928f9ea399c830012b2b02c226b0c1b5a8dbab2ea6af2c719d96653bad088dfadc505b11b14be26b996ba04ce7ae1a5b0f83f3ad6c5a0716570af00b58041f01bd4721503a341f390644c780095ac0ac0b3b99020dfad98d991416b689311b14a6d6f83f4d066ebbfcded87775ca8352d0a2c653221849d846000ade5f2e0599d90f51cc4c79390635805251f0015e560089dda4578e1dde1237cce4ec251af0c00121a628835a0dba5c0b9c8308a09a1901ac02004a95e560d11656b87609cb00e78d84b6b977848df3393b0946bc300048698a20d6836e9702e86406b008012d57958295c73099f02975cb9fb3d7d851741e6f938d21931b260d905c93d6b2b580712017936bca2ae1c8fd1f032faecdc120400540817709c1a4a76916409395ae1d2b50590cb00e78d84b6b99606a521d5bcbc8698a20d6836e9702e263c6b009ea399c8311a0f1d88c8a098f8f68640002bcc056,
  0x63ace002a80200005d9f6095b81e220175818cc03002a8022269801a20200338001031828ca030019807155300800d1013114c0200194061b548094a0300298043b0300000d30001552028b80c00a5018000a080181000060018034030045c06360d00c0003020103e030e82c001a019791c0b0007416174683d220b00238171c8400800a90141e100200244162b8284a0e02004200417489e11f064683dde0b6b00a4c13348307e0d0041c05627c004011100b61f001001a419753b8250e0e7581800fb049f9ac029c83254017581800f800cb97406003ac0c1e5c8196e07002e80c665801dac025a84400b703c95ec11002d42230928fa46130049826287a8e5e611003d823295801c012309c9960070041425235801c00f308b2560070018c144497c4d5ec85ae38cc1079d58c6cc6d091bad6329dcd4116fcecd2d87c1f9d72e36b51740a0a81d1a0f5c819ea39898f1fa1295006720c6b00800b003b2d687f334d55e7d329ddbf3b97cbcd2d25b079ac020f80dea39898f1fa12]

theorem accepted : checkW (cnfC 3 54 E0) fk 9 words = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_27638

open PEqualNP.Outside.L_lib_27638 PEqualNP.Outside.L_lib_27638.Chk in
theorem PEqualNP.Outside.L_lib_27638 :
    ∀ (E : List (ℕ × ℕ)),
  E = [(0, 4), (0, 34), (0, 35), (1, 9), (1, 14), (1, 39), (1, 47), (2, 5), (2, 27), (2, 52), (3, 4), (3, 6), (3, 35), (4, 23), (4, 46), (5, 32), (5, 33), (5, 37), (6, 11), (6, 23), (6, 24), (7, 8), (7, 25), (7, 44), (7, 52), (8, 27), (8, 31), (9, 18), (9, 35), (10, 14), (10, 30), (10, 47), (10, 53), (11, 26), (11, 39), (11, 51), (12, 27), (12, 44), (12, 52), (13, 15), (13, 18), (13, 35), (14, 38), (14, 49), (15, 26), (15, 43), (15, 48), (16, 27), (16, 28), (16, 29), (16, 36), (17, 28), (17, 30), (17, 36), (17, 41), (18, 26), (18, 39), (19, 21), (19, 22), (19, 38), (19, 49), (20, 27), (20, 32), (20, 33), (21, 35), (21, 51), (22, 35), (22, 41), (23, 26), (23, 43), (24, 35), (24, 51), (25, 27), (25, 33), (27, 34), (27, 37), (27, 43), (28, 34), (28, 50), (29, 40), (29, 43), (29, 48), (30, 38), (30, 50), (31, 32), (31, 37), (31, 44), (32, 46), (33, 52), (34, 42), (35, 40), (35, 42), (35, 45), (35, 47), (35, 48), (35, 53), (36, 40), (36, 45), (38, 41), (39, 49), (41, 45), (42, 50), (44, 46), (49, 51), (50, 53)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE
  subst hE
  rintro ⟨col, hcol⟩
  exact checkW_sound _ fk 9 words accepted (col_sat 3 54 (by decide) E0 col hcol)
