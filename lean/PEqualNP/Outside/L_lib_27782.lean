import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27782.Chk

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

end PEqualNP.Outside.L_lib_27782.Chk

namespace PEqualNP.Outside.L_lib_27782
open PEqualNP.Outside.L_lib_27782.Chk

def cnfC (k n : ℕ) (E : List (ℕ × ℕ)) : List (List ℕ) :=
  (List.range n).map (fun v => (List.range k).map (fun c => 2 * (k * v + c + 1))) ++
  E.flatMap (fun e => (List.range k).map (fun c => [2 * (k * e.1 + c + 1) + 1, 2 * (k * e.2 + c + 1) + 1]))

def colA (k : ℕ) (col : ℕ → Fin k) : ℕ → Bool := fun x => decide (1 ≤ x ∧ ((col ((x - 1) / k)) : ℕ) = (x - 1) % k)

theorem colA_spec (k : ℕ) (hk : 0 < k) (col : ℕ → Fin k) (v c : ℕ) (hc : c < k) :
    colA k col (k * v + c + 1) = true ↔ ((col v) : ℕ) = c := by
  have h1 : (k * v + c + 1 - 1) / k = v := by
    rw [show k * v + c + 1 - 1 = c + k * v by omega, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt hc]; simp
  have h2 : (k * v + c + 1 - 1) % k = c := by
    rw [show k * v + c + 1 - 1 = c + k * v by omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
  simp only [colA, h1, h2, decide_eq_true_eq]; omega

theorem litVal_pos (a : ℕ → Bool) (x : ℕ) : litVal a (2 * x) = a x := by
  unfold litVal; rw [show 2 * x / 2 = x by omega, show 2 * x % 2 = 0 by omega]; simp

theorem litVal_negpos (a : ℕ → Bool) (x : ℕ) : litVal a (2 * x + 1) = !a x := by
  unfold litVal; rw [show (2 * x + 1) / 2 = x by omega, show (2 * x + 1) % 2 = 1 by omega]
  cases a x <;> rfl

theorem col_all (k n : ℕ) (hk : 0 < k) (E : List (ℕ × ℕ)) (col : ℕ → Fin k)
    (h : ∀ e ∈ E, col e.1 ≠ col e.2) : ∀ cl ∈ cnfC k n E, ClauseSat (colA k col) cl := by
  intro cl hcl
  simp only [cnfC, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap] at hcl
  rcases hcl with ⟨v, _, rfl⟩ | ⟨e, he, c, hc, rfl⟩
  · refine ⟨2 * (k * v + (col v : ℕ) + 1), List.mem_map.2 ⟨_, List.mem_range.2 (col v).isLt, rfl⟩, ?_⟩
    rw [litVal_pos, colA_spec k hk col _ _ (col v).isLt]
  · by_cases h1 : ((col e.1) : ℕ) = c
    · have h2 : ((col e.2) : ℕ) ≠ c := fun h2 => h e he (Fin.ext (h1.trans h2.symm))
      have hf : colA k col (k * e.2 + c + 1) = false := by
        cases hh : colA k col (k * e.2 + c + 1)
        · rfl
        · exact absurd ((colA_spec k hk col _ _ hc).1 hh) h2
      refine ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), ?_⟩
      rw [litVal_negpos, hf]; rfl
    · have hf : colA k col (k * e.1 + c + 1) = false := by
        cases hh : colA k col (k * e.1 + c + 1)
        · rfl
        · exact absurd ((colA_spec k hk col _ _ hc).1 hh) h1
      refine ⟨_, List.mem_cons_self .., ?_⟩
      rw [litVal_negpos, hf]; rfl

theorem col_sat (k n : ℕ) (hk : 0 < k) (E : List (ℕ × ℕ)) (col : ℕ → Fin k)
    (h : ∀ e ∈ E, col e.1 ≠ col e.2) : FormulaSat (cnfC k n E) :=
  ⟨colA k col, col_all k n hk E col h⟩

theorem col_sat3 (n : ℕ) (E : List (ℕ × ℕ)) (u v : ℕ) (he : (u, v) ∈ E) (col : ℕ → Fin 3)
    (h : ∀ e ∈ E, col e.1 ≠ col e.2) :
    FormulaSat ([2 * (3 * u + 0 + 1)] :: [2 * (3 * v + 1 + 1)] :: cnfC 3 n E) := by
  have key : ∀ a b x y : Fin 3, a ≠ b → x ≠ y →
      (if x = a then (0 : Fin 3) else if x = b then 1 else 2) ≠ (if y = a then (0 : Fin 3) else if y = b then 1 else 2) := by
    decide
  have huv : col u ≠ col v := h (u, v) he
  let col' : ℕ → Fin 3 := fun x => if col x = col u then 0 else if col x = col v then 1 else 2
  have h' : ∀ e ∈ E, col' e.1 ≠ col' e.2 := fun e he' => key _ _ _ _ huv (h e he')
  have cu : col' u = 0 := by simp [col']
  have cv : col' v = 1 := by simp [col', Ne.symm huv]
  refine ⟨colA 3 col', ?_⟩
  intro cl hcl
  simp only [List.mem_cons] at hcl
  rcases hcl with rfl | rfl | hcl
  · exact ⟨_, List.mem_singleton_self _, by
      rw [litVal_pos]; exact (colA_spec 3 (by decide) col' u 0 (by decide)).2 (by rw [cu]; rfl)⟩
  · exact ⟨_, List.mem_singleton_self _, by
      rw [litVal_pos]; exact (colA_spec 3 (by decide) col' v 1 (by decide)).2 (by rw [cv]; rfl)⟩
  · exact col_all 3 n (by decide) E col' h' cl hcl

def E0 : List (ℕ × ℕ) := [(0, 22), (0, 26), (0, 27), (1, 5), (1, 7), (1, 35), (1, 36), (2, 15), (2, 16), (2, 27), (3, 7), (3, 10), (3, 15), (3, 35), (4, 21), (4, 38), (4, 44), (4, 45), (5, 13), (5, 40), (5, 41), (6, 12), (6, 19), (6, 25), (6, 31), (7, 44), (7, 45), (8, 10), (8, 15), (8, 16), (8, 37), (9, 12), (9, 19), (9, 24), (9, 36), (10, 25), (10, 45), (11, 27), (11, 36), (11, 42), (12, 33), (12, 37), (13, 27), (13, 42), (14, 17), (14, 23), (14, 29), (14, 32), (15, 46), (16, 20), (16, 34), (17, 27), (17, 39), (18, 21), (18, 22), (18, 26), (18, 33), (19, 30), (19, 40), (20, 22), (20, 27), (21, 24), (21, 32), (22, 34), (23, 26), (23, 27), (24, 33), (24, 44), (25, 37), (25, 43), (26, 32), (27, 28), (27, 41), (27, 46), (28, 39), (28, 42), (29, 31), (29, 38), (29, 39), (30, 31), (30, 39), (30, 42), (31, 43), (32, 38), (33, 34), (34, 37), (35, 41), (35, 46), (36, 40), (36, 44), (38, 43), (40, 42), (43, 45)]

def fk : List ℕ := [1,  2,  0,  3,  4,  5,  6,  7,  8,  9,  10,  11,  12,  13,  14,  15,  16,  17,  18,  19,  20,  21,  22,  23,  0,  24,  25,  26,  27,  28,  29,  30,  31,  32,  33,  34,  35,  36,  37,  38,  39,  40,  41,  42,  43,  44,  45,  46,  47,  0,  0,  0,  48,  0,  0,  49,  0,  0,  50,  51,  52,  53,  54,  55,  56,  57,  58,  59,  60,  61,  62,  63,  64,  65,  66,  67,  0,  68,  69,  70,  71,  72,  73,  74,  75,  76,  77,  78,  79,  80,  81,  82,  83,  84,  85,  86,  87,  88,  89,  90,  91,  92,  93,  94,  95,  96,  97,  98,  99,  100,  101,  102,  103,  104,  105,  106,  107,  108,  109,  110,  111,  112,  113,  114,  115,  116,  117,  118,  119,  120,  121,  122,  123,  124,  125,  126,  0,  127,  128,  129,  130,  131,  132,  133,  134,  135,  136,  137,  138,  139,  140,  141,  142,  143,  144,  145,  146,  147,  148,  149,  0,  150,  151,  152,  153,  154,  155,  156,  157,  158,  159,  160,  161,  162,  163,  0,  164,  165,  166,  167,  168,  169,  170,  171,  172,  173,  0,  0,  174,  175,  176,  177,  178,  179,  180,  181,  182,  0,  0,  183,  0,  184,  0,  185,  186,  187,  188,  189,  190,  0,  191,  0,  192,  0,  0,  0,  193,  194,  0,  195,  196,  197,  198,  199,  200,  201,  0,  202,  0,  0,  0,  203,  204,  205,  206,  207,  208,  209,  0,  210,  0,  0,  211,  212,  0,  213,  214,  215,  216,  217,  218,  219,  220,  221,  222,  223,  224,  225,  226,  0,  227,  228,  0,  229,  230,  0,  231,  232,  0,  233,  234,  235,  236,  237,  238,  239,  240,  241,  242,  243,  244,  245,  246,  247,  248,  249,  250,  251,  252,  253,  254,  255,  256,  257,  258,  259,  260,  261,  262,  263,  264,  265,  0,  266,  267,  0,  268,  269,  270,  271,  272,  273,  274,  275,  276,  277,  278,  279,  280,  281,  282,  283,  284,  285,  286,  287,  288,  289]

def words : List ℕ := [
  0x149b2cdebd4005a1a584194838050d951cc2675c1d0ad0632c0b6aa6fc51ec2879b1872863a050ee6a2699c5007159b9381974c6536e078bf8f2c5830ad741e82c096ef958bc04e6f5e4adeb1c5cc00d6b847b503e5c84c80e2300045602e453a60152b0693d0a4b4e8f014c810b2dae3b450019895260e25e2673c15d6f561081681d62ac166ad2c03caed3003a18cb047169601a50b8946d362081201761abd1aab4f8bc00c64715da62777bdddaba59074d0125aab8daaa003c1606a2daa83093933fdfe959725d9adf96a102cc960a057a6e099cd80a20d285c4c41031d625a0795d5068091b578f013bb5f87561bbdee5956ad83cb20eaedf6b5790acdcc00fa7032bf81a6dc10d2c20ca506158700b058c30e0ab17986ca8e69591d2a6b5c07cb909902e600711827c5e008ac05c8bc53a60152b0a1e51077350f01428038e506273312a12cc10b2dae3b45001c8c84a9d0552e0286cae1d2942858820b43db68566a5a4edf96c3658db95a06541f2e0c4ee008ac05cce45e29d300a95c24968366084700a65b5c768a64c9128184bb35081641948380549b643657850b21f171ea38010c7237d001e968081a3c048d1bc2416021bb16179cc010d6d0c0152c503804a4a94b8d9229382f83ec17dae83cb7619d02877438e8143d45a5a4e796437c78f61403004f3890e518091d2e600f58e00202e67236d78a74c200152b10315c4c783a8034ea1328d80e92a9c8261c02b0d9c6f5e86ca29f179c46000732043d2a0389cd22b341d0284e069dd0e4d42000f04a1d8a2526827034540725a804e6970094e81471b24f2c55d07972fa149c17c1f60c896eff003fdcce45e29d3076260e250246ec4db6977a0a0880c7bc74929c810aa03005c079e6c65bb0ce8143ca20ee6a1e02850071ca0c4e6625425982165b5c768a4a06127267fc8976fb159c5801f5fc95932423a5400e67237978a74c25901278ec0854f61440642f3631d02877350a1a279440f014f5898ed1adc1236e4c3944801fce46f2f130932349855034e4064248063ce24454b801fce46daf130932349855034e4064248063ce24454bb6848dd468e8143944a4830956bb2842cd84bfdfe4b332d83c2603aed8a3d440acd67891ae5f429383264800723797ebc4c25900469285906cc42af928183904d26d637b04e230003252c8092095c30a71a859c2226035a70927a7da201003919a4a84a0c940d1c3249aa171095c30a67089a70927a7d982164b04dc1339af9081665b5d06cc4a06126d168804e230003913096401e051230d285c4a369b1040900bb1e0ec357a3556ea131581ee97a1655a5b552c83a6c092c5ec695d3b04eef7eae03cbb7dad5e46b5c23da8b77fbc5d8ae0e2addaad7227c5e007fb9982a79107976fb5bb0d801f3a0517e703b9a850d13cb21ec287ac71730000405e4e45e26127210a1dd0e75348e81426038f50a2b341381a4d4f32842cd84b4844cf8512d40e012b8d923944b25acd100801c898499e050d1050ed0e3d429d8284e069d4d24b330980e2b37270329b6e935420071a60f03814325a28800801a20164a2002003eafd7e8800800e230180080000528005e02000013e2f,
  0x11ca2524184acb8eac6790a1ef1d810aa032b7ac4c768d058ec8e9564c91bf2d86961feed550715eec782a8b4b063b41081640b88566e4e06536e05fc0e0c2b82c62132061c1506527495438050d9503e5c47b5162f335ae15ae400455cee46ea9d309695891bb136fa65e82824031e71b22a69fc2a81bbd5c1c55ba9d82780c01defd5c079eec85db14f0146da30ea861c4bcee6a2699c50075bbe44e6f5e07d82e278af0b6b1630818ac066b090abe4a060e41349b2cdebd23a54d6b856b90e230003097cb053a59022a7144db8247a389b68c3aa1871306fa64900c22a69fc2a80c00eec481bbd701e570716efc55ba9d82777bdd641d5dbed6af223a555ae478af0d6b80033182b053a54b42a711a44c073a05052673ca20992f1e028768a003312a761c0aa6107750998cb074c660c2b82c0962f000421ccbd47169a7315f34d6eff7f0aa069c240308a976d4b2182c8595c34050e949041640ca9cf326ea34ee8726a10740a1ccc0b6cf87b6d0acd1ea2c8e950f970627784c82032b00455c8a74c25c14cf0eacdeeb5793b84ec00fbb5f8bd7cad9a6bf81c1856f15e41630b1799ad7109900022b0e8039dc8dc5396815320a1e58a77352e83c2803addf22737af03ec1792d03ab97eacdeeee13bb660f15e0acdc9c0cafe069b7041857058c2c5e6e6952002c83290700a1b2bc28590d9636d1875431ad701f2e0c4ef0990406568566c3db65b678022ae453a612e39054c0d4760a0a00e796409cdef6142f03ef38db05c4fe153d6270377b71a6ae0e2ddf8ab752b5c8008ac3a00ed722f960a73a168540a9803cb2ad2baa1641d340496af836af000f1581a8b4bc143dd90f38d9e028fe151dd890377ae03cae0e2ddf8ab753b04ef15e1b02469541581eef7b9655ab20eaedf6b5791ad70ad7200200f460ac14e742d3880a1b2b874a50a162082d0d962059cdb4630840389831d621f2e0c4ef0f6db158085668022ae453a612e5b0533c2673601bd7aa20d2002ca17120d9e711827c5e0062a1181287f0a9cf185ec0a0701820ad741e83c0d72fa0042200e45fad94e983b1307131553c5d8b1782b838bc942addafe1540d3848061152eda96430590b2b8680a1d292082ce782a059cc21031d62474a9ad70ad7207cb8313bc06568566c3db64d421dd0e3a050f516008ab9188a74c25cb638054c03cb97eaedf6ee13b003eed7b2f5e0b00eacd5a580795da6f198b1e0eb57abaa608f6a0022b0e80391b8be5b29cb40a69c56142c6d0921a586fa64380524030365422a69cc267f0a9d2f481bbd641d5707162f655ba9d82778cc5defd5c07976fb5abc9801f5ecc08e9556b903e5c004561d0075391b8be5b29cb40a984b5bc2486cb1032a6da5dcef322031601d24a7166ad810a8b00f7fbb4aea855070d01257bb0dabc23a54d6b856b903e5c189dc0115803c5c8dc5a29cb40a9883cb2ad2baa1641d340496af836af1e02777bf5daea5c079541c5dc055eef810a9fe9a2203092996f091b715850b21a580e014365473099d319830ae0b0258bc08e9535ae15ae40f9721320004561d00753717ab65396a60246dc55ba8d850b0740a87b6c7a8b4b0612b2f66b08e413,
  0x132b666824030548ad71c08c642c0402a582f39c325ade1237664212eb6d2e500711018f78e9554e494e4085501801dd88ff76ae03caa0e2edfcaf763c262b77caf03ec199a0654474a94d46ad723edcc1f2e0c4ee434a2fe070615c15be9867c2640008ab99c8a799cc993244bb3508164194838050d95e1528159acf0143ab19e4287ac4c00f67237500760f4ca00b80f40054b761c0e3a74973da64940c32648dc1225d9adf96a102d0d2c20ca41c02b6e2a936c86caf0a909dcd42803bfe44bb7d8ace227362619e819507cb8008ab99c8c153cce18f814b5046fd32b666824030548ad71c08c642c0402a582f39c325ade1237650212eb6d2e500711018f78e9554e494e40855019091d2a5351bedcc1f2e0c4ee434a1dcd428038ace227362619e008ac29fce460a9d01219932648976dc38590d8b00214f6723750076154a248c89925db6dc1243858df96c3642db893c850f7641e0287561ad83cf58e2e6001f2e2edf677350a00e2b3889cd898678022b0a80b9182a74048618f814b5046fd32b666824030548ad71c08c642c0402a582f39bedcc313b90d28213036e24008ac35e6e453c844ae15038d924a948a4e0be0faf662f17f305f6ba0f2dd86740a1e590f6143d638b98040054ff941dd0e4d420e814394636848df95c0d4e54073ccc0512e8800c2532b9ca8fc148680af986074b0d411c3058d99a42ce415228b010dd1db5c702f1a88c640a67c3db63d45a5a42474a94d46fb7307cb8313b90d2909900022ae453a619eaa2d34d62f035ae11ed400421e0e65ea9e62aa78bb0b4d358bc15c1c5e4a156ed35ae11ed456b9001087fb99c8a74c1d89838940aa031c7fa69e82822031ef1424a6401027937c8d2b1540d4f01909501cf330144ba2003094cafc14be618d411b66681522b5c702319248302c0402a58956d0bce70c96b7a4ebd99bfd34db4b910184998a0654e79591d2a5351bedcc1f2e0c4ee434a42640008ab914e984b48444cf8534d6ee01299822e340994fc63200d0120e018dcfa131f8ccf060080f8165d5917c984124c585c160246e2219280448719743440200723654e420a4d044cf8534d6ee01299822e340994fc63200d0120e018dcfa131f8ccf060080f8165d5917c984124c585c160246e22192836046d5863e052fd328900c1522b5c7023190b0100a960bce70c96b7848dd99084ba50073de3a5553c085501801dd882b372e03c9c0caedfc9b703c1550615969a705812ddf2b1780448653519ad708f6a3edcd19740c4ee434a32648db4bbfd34440612662819507cb8e795c2640474ab4402008ab917aa74c25a660a1ca247a8849060f0144acb8eac6790a1eb131da3400f67237590963b0aa642a80c01feed5c079541c5dbf95eec782a8b4d35bbe562f05e49e069c6fa64d6b847b515ae400421cce453a612c8024cc43093932565cbd7c9d586b60f2e601001540d3848061152eda1237656ff76aa838bb7f2bdd8f05516960c76837e5a840b3264881710acdc9c0cafe069b70434b0e92aa0ca506158700b058c30e0ab17986ca8474a9ad708f6a2b5c81f2e42640008ab9dc8a74c25a566a3b05050073ca204e6f1e0297926,
  0x16c2707026045000c213188c64f81482804fd8703472007d364480819040be4c0b010c2b48d0ba2f0f0a93801186a97030b42cc38581e02c35b41b28a50308091a5d163c050ee52936892d407935b804a2a03b8dba2936a6832008539138981c098392911b54cad79e366682153834781524378483e05905262f3b36e424348c485aff9127033118f39e30996fa6cdb04158a00f09820ace2474abedcd15678020ce46e30574a73b09a7e0b21a447e484e064293c4d9b5ac231401db33e20a4c5e76159c6242d6007e231e5ec0932df820ae133f6a99442a783ce01a3c6f091b7217fbb5541c57bb08e9535ae15ae47db9a2acf003c5c8dc5f2e94e76134f97c84601c826c41031d626f5eb0e0a5a5e2025ae61307e6eb178434b0e92aaf03e1c9ebae34c1821c4600084bc5c8df5f1aa7e481f02c293421a4538194d9b45007159c5801f5ec0932df820ae133d20a4c3a5b35ae00113833c5c8d95f29c4d3e2a0680ae61307e6ee97a2c83ab1782f03eeb8d30608b57c00212f15f1a8393d1133e14d35bb804a6608b8d02653f3440200721886b0a03094ca23193f0520a013e618091b801f4d510030ca081891c5a340c01010020b93c16380035c5c14064f14f02959501cf330144ba474a94d46006fa9c42a71031d62c56016978855f2c5e67209b9a54c3671bd7a809987e6e1b2d4405b138fba6327118002290778b91be6a9c2c58c202d2f1870558bcdcc2662b01d6564294c00f1741a83f372c4325a1c02801c8df4007835330a1e5907561bd850b60f3d638b98040055034e12018f3891152e007f36d747623485f2b60f2f03eb9803064300153fddaaa0e2edfcaf763c1545a5831da0840b2065e976dc0d390e16120190b8a9152e394636848dd9c1de76df9bc34b083290700ab17986ca8e699ba632bf81935430615b884b056fb85b827362619f099007cb8474a9ad708f6a2b5c8008ab914ecf0b215a08197b1960394196d544a06bc5fc974593d0aba9d0f26c6b5c23da800742f960a7411dc98269d850f3383ace506520e01436540f97162f3734cdd319830ae0adf84c809aa171095c2dc4c33c0115723754e769c07d7af9609c56c1e1501d72c4149a800be5d1dc4d3a1540600ff76ae03caa0e2edfcaf763c1545a5831da0840b2065f038ea5d16f6140f014f3632dd8639431ad708f6a2b5c83b46bd626007437560a7411d4993997b3584940c1c82693659bd7a71180012c81260e25e1d59bdd6af27709d801f76bf17af95b0797300800aa073578af0b6b1630818ac042b352ce27fc6d0132790a1eec85db14566b35ae15ae40f9717f03830ae0adf4c33e132058bcd8705734cdeb1300455c8dd539e4ed380eacdeeb5793b84ec00fbb5f8bd7cad83cbb629e028779b1d58cb9803ca57001540e6af15e16d62c61031580855f1c826ff4d1bd7a44062025a494c8f51c474a9ad70ad7209cd84d50b884ae16e2fe070615c15be9867c2640b179b0e0b0d2c0700a1b2a39a661f2e1c460008ab91bea79b8349683279a0700a1501c7687149a80077260f04d360faf5f2c1792d83cb40eae5fab37bbb84eed752a838bb80abdde0081bc17cb0564d618f814b5046fd,
  0x13a0648e112182c7697458f01439430ed1a2da34362d1567801c8dd612f960a73a8c44c1aa4b88566e40059384b4294d2e8b1e028768d00391bac25f2c14e821c07e90e14e12e102b0f0160f1f0e96c011382391baa71c06a8e050e96c3e59890b61c2c889d6167200452182d0d51a80d919024682c040bcec313a4485b0e16444b50b2b8680a1f25874aae8133ae349d70c2262bc0fb0644fb73465d11567c362c252f9501c515294d46007fbc1cce46eaf94e38134c45b114944cec3e058b81043250c48e18200547e414826832996e0cd00e012b8d424c97a002c836625030936c8b4e50a1643cb2852984487156782c770d8b25d163c050ed1a00723754e9c1c07c96376a4441002068d86008179182c04003914e3216060280a2000c263f07900c01031428be7c1a0246e7a2102cba4b1f92000e4200c82a101f80c1e40098fcc50a3004068092eac86e7a8b0b885348dc44be4c6c08c2c046bcf022438cba000e46a29c642e0c050191111b5e78d99a354ca15240346c3e058c01041498bcec4348c485a9c0cc463c996fc10562d3941e330a163a04d0f2cbacac1e9f884c0f2143dd90780a1d5869b36ad83c2803ae5fb09820ace2ee13b003eed7b39de6bd783edcd1567bd6270d8b3727c00783917cba58a9cec26a2cc9032a003d9cce46e9d83d3f95202661f2b3a84ce779ac288ff4d11018494cb7848dba186cb51016c4e3ee98cc1a7ef19f11d2aad724559e00723717cba539d84d3e0eacdeeb5793b84ec00fbb5f8bd7cad83cb98040055039a801fcf05f2e960aca2059065240b8838054bb6c3e59870b21a73170206236159b818024e50416386b08daa4e0a5102e492002c874361c15cc2675c1d0ad0632c0b6aa58bd9d8276c8c9defd1297d701e2a0396eff28a95fd2185c54728c048e88e9529a8cd6b847b51f6e674c64365a169d47e92880b6271f8ab3c010778391b6be5d29ced43292082c1c02a05c4976d87cb22b37438589ca1434e62e040c48e180223da81b2d0b4ea3f49002230a723097cb053a10b4380b0528809199ec6a812e2d1c4256a08dc2dc6bd0530194ea446e7a0c92a32e84db80365a169d47e92880b6271f8ab3c010a83b91b0b05396886380450d02e2128d012e16e0dcf49894908161d2c0ccf64124c30585c5a058090f3a0648e30040be84152735046d7a08fd242d3a86cb51016c4e80d91942e2a394602474da12094bedf959501cf38d9454afe15275c3018042056b80f40e6a5b5541604b77cac5e0bc0fb067e474a94d466b5c23da8ad723edcd19744559ef19f0020ce46e2f974a73b09a7f2f26a850016710950ad070b718cb04c065d2554194936900e014800b4bb6c3e592192a1c2c0c0121a730b918010a722c1388e2d0f8702f0d0528403098fc1e4030040c50a2f9f0ba4b1a02428041b9e8324a2102c82904d06532dc19a01c02571a84992f400590ad0632c1d2554194838054bb6c3e59870b21a73170206236060082e4f058e0224347b50010a7235d60a74e1687c38160681141040b48a311b050080c0105c9e0b1c35846d55a174f632048d502373d06494e21290816e16e0fd1e9894905262f3b074b6008c44e14e4,
  0x118822982a80c71fea57a0a0a00e7b988aa5f00409e45212d2e52996e274dce0128a80ee3508a4ce27348e50c0085390ea4d0e524ce28039325e2b37202629c258780a1da406e8697458f0150d8b0ed1b156789cd239431d0287962aea5000723754e76165208019238547e30040cd0041248bc8ce01285a94e35093272b1a3c163c3f494405b132dba4aa1121c559ec17d89cd2740a1e58aba9402c7600723754e7616076902b84c6a0f03750997c1f73bcd7af000411d0c058d1c102f3b0c4e91216c3859112d42cae008a430581ba186126d94ab32142c4105a1e594294c010c4b2003f311f85080334006494e01290816e36e905209a0ca75c30815c163c3f494405b139c0b65021303c850f58982c76dc1237e6899360980ef7640acd6db909e028ff7f9d586b60f41e06b97d0a4e0be9884486474ac559e00722e94e7694445aa65068d8600820a4c5e767db9801137229d302c104e0a2809406a8d0b394362c008a3d9c8dd3b0b4552888905262f3b4485b119a354ca215383478fb734559e0083391bea74c4d07e14200cd000b1a86494e0128ba224205b8dba4148268329d70c2057058f0fd242d3a84486d532834782153bedcc0088c19c8df53a62693340ca83e5675099bc240d969cef36dd0e202d58521e33889c7dd319830ae0b346ed1e13046007d7a6f134c62acf003917cba539da63116a99442a7068f1bc2420a4c5e766dc86242d7fc8a231e73c608e957db9a2acf4c9b1801f5e9bc4d316ed1c0105722f974a73b4d046d79e3666815240f8164388801c8d453a60802e0644622151f8cd00e012b8dba9a0ca752219250448600723514e98219005c0c88891bf2b79c6db74381cd5fd4478ce08e9556b91bb470041dc8be5d2c14e76a4485feed6d091541c6fce15eec23a54d6b856b922acf0041de2e46e2e94e769c51de14458bcdcd487fc6de4287ac4d5ae44c9b0566b7bb20f0143a9a613046007d7a6f134c400e46eaf974a73b51c80151f8cd00e012b8dba9a0ca752242058fe7c19238c01041498bced1216c463d04158b4e5078cc2858e81343cb2eb2b07a7e1121c559e0b1dc362c00843d9cce46ea9d3076a410066780a92000e4538fc5818054f880333c0549019238f8163004105262f3b10d231216a7033118f265bf04158b4e5078cc2858e89bc3cb3098207a7ec00fb9de6bd782c28e9b368a00ef7640acd6780a1d68aff76aa838af763c2630d8b3d6260b1db727c6b5c2b5c91567801c8be5d29cec2698b010acd620812ce261b3901320fcddd2f463ac5641d2d2f0d6b85abe000f678b91babe5829cec2aa38aa071d80c01ec285c079e6c65bb0c00fe7a2e8eb450c24db295664285882a443cb21e02876724da505c8c2e040c6923f494405b13a38b68d058c30e0a1b2a39a6297458f01439431d02879643d850f38dbfa88b1a284486ad724559e3b46bd6270d8b3727c00783917cba539d84d319cba4aa8329001bab0539d4981d9c810324a0a8fc840b20a4134194cb7066804e9b9c0251501dc6a11499c00e4268f84c160852920401fa68321420265b83340274dce0128a80ee3508a4ce4c9cba4aa1c0287e90836625030936cc28590f,
  0x197b04e24da50a80e273626193058f0fd251016c4cb6e92aa0ca41ca6c362cdc1237d1c97458f0141121a3da915678a4d43b439da502d1a36c741727b5846d51b821020085391b0a71c324d226a51d1c44c97a70328091a4da29b9484486293505c9ed611b546e794425d163f494405b132d8729b0d8b37048df470f0143b439da50db1d0b4680840c559e0085391b0a74c0e1923f0a50882901fa48b6b14d066202d58bcd8c204eb8a265b17021cd2a62b00394d189d03e5942af85b46870b066803904e1ada7009586ce37af436514a061c6c94048d26d14ba2cf2881e02873274c9b04c813ad20224347b522acf149a876873b4a0e23000429c8d85382103277395102514bb6c3546870b21b166e091bf3483c7e242d889d459416da322acf4c9b17a6f13204010a723614e390449c46d71c354ca0a010854e0d1b3784830043762c2f39c329a1d71270329b94bedcd15679d6909936099029344b6d180085391b0a71c8b0114179ac1c4e69530d9c80922fe06c89741856940c4163c976d87cb31016c3859132dc34b115678acdd097080214e453a7524740eb892510168f817132d90c941ca6860810d8b02c76151fb7048334037e68e012c1dc0e36e905201121c559e0085391b4a74da605929490f817101690c95132d860801c028b68c1b28a0248976d87cb30e164362c0b1db7048df9a0547f0770105209a0ca65b833403804ac810b8d42cb4f1301acd84b6d184b418e1029d3713cd02a038448715678a4d4769400214e46c29c4c0840bc57d3a5907576fe5abe1634778505d2550e2060b1e1fa485a750d96a202d89d0232e88ab3d3a6e609c45407149a8ed2800429c8d8538e04c0840a04694c71094600870b705e734c4a6194d169d47e92880b6274000462290a7236138381307010812705284d4118b810d7a08c4e85b5543858b1a3c34b0e92a9ad708f6a274dcc138802150478391b0a71f0e0582b0e86811412705284d4118b810d7a08c4e85b5543858b1a3c34b0e92a87293058f0fd242d3a86cb51016c4e80f17f304e29d372e83c2a03add86394309cd26b5c23da919744559e29352e588769400214e46c29cea08a407d7b025f9c2082b1401e12e1159b9394083c7e242d6c8ca2275859c81234165204b4b79b187286139a4e81481c0582fb3cb15752829a8df6e68cba22acf003914e76940590ad040cbd8cb026d28b6aa0b9196347170220b1e1fa492edb189d2202d870b2265b86961d2554194839496c8ca1715048e9b4246ed20224335ae11ed47db9a32e88ab3d82fb78bf84e691ca19bf2b23a544b4b79b18e8143cb1607015d4a0a6a3003914e761652252996e27522e01290816e340904f234a60fe9c30040bce70ca6c1604bc0fafce028038ae9227348e50c008c45214e46c300ea2c0e022922b83c7e12e1890b5392988a49328f139a47286004521504721d47e1ca71643c05870b0374300452190a160729a590f0161c2c0d96a1a73880b45c0889d00634c1aa05c4251fa3dc2a04c4a4940d4e9b89e68139a4728626d2401188a429c8d83a8b0561c04524f442058d81241248ccf6160217168152735046d71c0280419238346c008c3607c34,
  0x1360fd1f056fa60329b70275bce4188020eb153a04a01802360461522b5c702c0402a582f39c3058172490016434a0c4ef1416c44b50b2b802250e6d3507c1b25850f2883ad14780a7ac4c768d003f9baba3b0e0802673bcdd3195838a0c2b828c612e14e101d6560f0143ad10d95e1481003914e310102c760d1b3704809188c010df9a082702f3b41e331216ba04d118f39e3115678b4e4db8abacac1e02875a21b2bc290299258020ae4538c5c10620268329925801c8a74e101424c25b884a2a03b85b827360a4d47694001c8a74c92c8e30040627c2f3b02c771216b7049114937e683e204559e2d3936e2b0a408020ce453a7130408cba26f0615bc19309709ad70ad721da501e02875a21b2bc2902008239160a74eb8848df47374963c9b0e50627331281a9d3713cd0769436e2a1e02875a21b2bc2902007229c982b258756aae59bc4b50e5f4ed634726a85827171094540770a804e6625425982165b5d93244a0612ecd4205902d182c7a202d8996dd255419491ed48ab3c526a3b4a126d98520400e453875a32f1ca0d2e8b25034793626a849e6871094540770b704e6c4c1013ac978af162f373099d7072dac58c2062b010abe3904d86ce37af4d6b856b90526a3b4a1d2551fa4a0b1e880b6265b8ab3ce230003914e810eb44800b1d8547edc120cd00192537e68e01290817077038dba41482683211218b4e4db8ac2902007229d38981f101fefea22d83cbb7db003ebf81af4df06158980f09708acdc29352e58800823c160ac4e9dd92693a3884d4a4e064992f4dca5012349b442e464cc445c080e5347f3e168d06274870b0100286c58163b6e091b7276fa392e8b3ca20780a1cb243250068e5b0810890df6e68ab3c526a1da1deac73b4a0010a7229d02ae2d439681d58d1dd2550e53566f15f07d7b1147b522acf86c59b8246dc9db0817ab1df6e66fa3a0adf609c45407139b0526a40cbc9aa171095c2dc4ba2c780a1cb2476873b4a0010a7229d322c88989ec28120c9e712048e800fa7a36db327a589064f38902474da123762d0ca68761c5b5540e02f17f2e83cb77cac5e053519ad708f6a3edcd1567ae588d840b7d1c3c050e5923b439da5000853917aa7400b222d0632c10816749550652002c11c802d0761c0d26a849e6871094540770b704e6c4c3249683149a8ed2800429c8a71cb240e2b3709cde9c0caf1929b948b61c29351da50d840b6d1800853914e981cb262241248bc6a1602028041522824680d1c864a0d5863e052fd873edcc00723654e9816c39fefea22d83cb179aedf6e6133003ef19bbacace98cafe061e02c18561d71425c3058f06cb49c0cc405a9b94c4e706b5c2b5c91567ae5887694084c6f814bf61cd840bedcc754324d12db4600214e45e29d303916325fefea22d83cb179aedf6e6133003ef19bbacace98cafe06bd378780b06158980e1d71425c22b374163c1b2d270331016a6e53139c2664e93449d50c4b418e1921727b5846db1d3546e2d1a084620840844866b5c2b5c915678a4d4b9621da500085391b0a7408349e6826d2854071fa3c4e6c00391324a140582127572d03a5a582cde2c7682fa76840b2c68e81,
  0x10c928840b20a4c5e76890b6225a7db9a32e82e9087e8f8ac82102b82b7e0e4b003d1bca74c86cfc3b6e09014026dc9c1a396c08dae4f0b0102a45048d000fa7a379a82d0c17e74bf78aedfcb20ebc154b55716a1cb1a3ba4aa6b5c23da8c1388a80e293500208a7401dc4c1d21844ca7e3390868090900c667b078f422431ba08c6b667089a70b720c5a2010029cba42470f014de120e512dd8b248310c98a5e50db88a5598820b2054e1e02874be1b2a3984ceb83a15a0c65816d54f17f2ea743b439d896b14089cd8980cba632bf81a6dc06b5c23da89d6f32610ce1134e16e418b44020083a9c969e65084993666b607a8b003212e77134a2962432bce2453518fd1f0380c3cb22d3ac405b152e0780a1d2f86ca8e6133ae0ec65816d54f17f2ea74762589cd8980ca6dc09d6f39062bf819ad70b140a3da8e98cc4e3e0083b6d4f1145a58303c9b255ae4d4f32842cd611c82693659bd7a711800190813b8994ec266084e41365a78debd264ed010e419491ed464c219c2269c2dd3192daa9e2fe5d4e8ec4b139b130194db813ade720c57f0358a04d6b8388c1a2010041d4e1d2f8859ac265a78e413264bcdebd4043838054bb6c3e598729c365473099d707632c0b6aa78bf9744b7f97c72cf35ae11ed427a89930867089a70b74c644e6c4c06536e04eb79c83158a04e230688040107539d896c266084e41365a78debd264bd01314ba2c780a86c58768d6e091b665169d6202d8a9703c050ea9d930867089a70b89c7c7e8f6fcac8e9512d2de6c63a050f2c581c04a6a30d951cc2675c1d8cb02daa9e2fe5d12dfe5f1cb3c4e6c4c06536e04eb789ea2720c4d6b858a051ed474c64e23068804010e83a9ceca74f328424c9cb3584dc121c826db8a9bd7b0a162021d0d2c23da8c98433844d385b9062711834402008737960a73a9683aa71236e2add46c28583a0543db63d45a5a5e4d4f32842cd611c8266f5ea021d0d2c0700a1f2f86ca8e6133ae0ec65816d54f17637d32ae0e12018ab7691534474a9ad708f6a2b5c8c98433844d385b9062e98cac5027118344020083bfd4e382fb0998213904d96d737af52818404c526d94ba2e142c1e02a1b161da35b8246d9945a75880b62a5c87965930867089a70b89c7c7e8f4c06536e04eb79c8316fa64900c22a688e951297ca80e28a94a6a3388c1a2010041dfea71c07cbe3d0700cb8b409909a82333045ae38329f814021a5303247068d86008179ce182c6c8ca1715048e822437db9a32e831ad99c2269c2dc83168804010e6da9c7c2c121940a1d7106c969545354ca3a050854f0f8b8f51c0d1e37848dd2031d625a5e07e6ef0a236e42474a9ad70ad723edccbf81ba633138f8fd1eb1408e59e2736260329b70275bc4f51390620083bf974a73b12db2920c428589766a11a30d2c20ca40087319281d713398420400598ac00031908826881c566b1499cf01426034ea8625a0c0076270e44ccf0c24db29766c2858840b434b083290700a1b25a5514d5328e8142153c3e2e3d4703478de123748039419281a4d33a0654db909de74280387cacff912edf62b38ba84cc0a3b9de6474abedcc4f512fe06e98cc4e3e27,
  0x16d37048940c37cfc9344a5db03805330423d4432d3c3b421e0284c069d4d24b3336e422603bfe44bb7d8ace2474abedcc4f5132610ce1134e167721a05debd8139e31118f0a4dad55a06502414826832996fa75bce418974851974344020082b054f220ca65be9b36c10562803c26082b38b01de27331281a4d4f32842cd611c8266f5e93d449d6f32610ce1134e16e418c1c967118344020053a05debc58bc1e0275e07ddefd5fbe9daea5c079541c5dc055eef814ade6c65bb0ce8143ccdc8e9535ae15ae43b90cb6b1630818ac042af986ce6f091b7346ea34740a1ea2d2c184ab5d26cb1ca0c940d26a79942166b08e41337af5930867089a70b27a89c83168804e230003014e8177d11e2bc58bc1781f5f9c050075db14566b35ae15ae42dac58c2062b010abe61b384e667fa68880c24a65bc246dcd1ba8d1d0287a8b4b0612ad749b2c7283250349a9e650859ac23904cdebd64c219c2269c2c9ea2720c48e9568804e230003014e813ccdc5b113ac4d262c041010231238624f152e364641e02896962f39874b1034e43058480642e2af3891152e091d11d2a5351bedcc1b28c3db6960c255aeca10b358472099bd7ac98433844d385b90629365b44027118001b6a740cd0102d228c46c140203004172782c70d611b5569197417484006c29c5c180449d3cca109301acd6112ccc72098994e6f5ea00864f5132610ce1134e16e4189c460d1008014e772181437430fcc61b166e091b727068d86008179d83a5b890b623298ac445a5f6f9f9aab44bb60328166084829065a793419260357a6f4c9b096661310df6e68cba09ea24eb79930867089a70b720c4ba421da1deac76880400a7401dc86386b08c14026cc9c123a003e9e8db6a0324e627b0a0486579c49b4246ec5a1931879643c050ead966f15f07d8304840ae0b1e1fa48365a47b520e4b00445e8de5e29d2c80164a55cb40e96a1cb1a3ba4aa0082301648e400756cae5a074b50e59bc563475f07d8304840ae0b1e880b6265b749562b110e0145a720d95e142c0fcc61ada4a06126891c02a1f171ea391ed48392c32810037d78a74b200803a3f204311120a42282d4d066231e4cb7e08438996c3805169c83657850b03f3186b69281849a24700a87c5c7a8e6f1f92f284eb79930867089a70b720c476876880400a7401dc4c438f4405b0421c4cb61c0286e87158887e630d8b37048db5b0b4bed55a06502414826832993f3edcd1974275bc5d213d58e979432610ce1134e16e418b4402006f29d0077131f808152405c8c3e058b810434a0c4ee008a90058188890e0b1e0e536202d8aa522676869cc840b170207e48188d82804060082e4f058e1ac236cc9e1715048e85a5f6aad0328120a4134194c9f93ade720c4ba428cba1eac77db9800de6da9d0077132d812353e0ccf05e080f816612690c943741390625d210014e400ca04bed55a064944205905271216c44ea2c32894c4f6143ce24da123762d0c98c3cb21e0286cfc1d21c56410815c15be3f47bedcd197441c965d213d58e979432610ce1134e16e418b4402006f29d32803b898fc627b0a0486579c49b424879d1bb161802219431697daab4,
  0x16ac3db2508b0b830048cacc2e4c8d80000d62f8503611339fcca411b0242003199ec1e3d31854261b0017468031745e1f1959b50465e08364a0612686008d79e0548a2c040c4ee5d3dc505a3204c4d26353c85c92400d275bc3741444b51b0000208e8728b8360c224158420730998ac0759590a5374bd18e172cab400b30f8bc16434a0fd1f1416a6033138fa6dc10615c2634ea13444b4e72a00208e84e100361a0ba3da48d55a80345607a8dc65b58a44969f178018e580bad4f4150018c2a153eafcfe44001e82ae954000011b0039d5000003f4fce55400000af32b5550000024496ca54000007f222e55000001b486a45400000552125950000012462445400000130d86d4a00538c400a8003898eb10e4f4b4bc782052a8a5fbc4740a5925472cf58bc04e6f5e1fa1f171ea39bc65840ae0a423b90e0e4b27a89c83135ae000a7189f92e9c20a4076844d064980d4c9b096661325566f15f07c9ea24eb79c83140bbd8304840ae0a428392dbc65002f14e7e80c0a56ba0f3cd8cb7619d02879358a80eb97d0a4e0be0faf532474a9dc86c18242057052141c96de3280164a7132558cf2959d02903809e4d6ba0f0a80eb97d0a4e0be40bc5f0b40eaddf2b17811d2a7721b78ca005eac94e264c850eac63cb15e52b5d512073556b90ee437fa68880c24a65bc6523a5400f05f2c14e8176bf880aa0e0e59ebb7f2bdd82737bc154bc9496a1d1016ac68f132dba4aa2da30700a1b4087e62974e4362cf5898ed1adc121ad708f6a2b5c84f51390627721a05dec182456410815c14850725b6cca006f29ccb276c8e43281060088293179d81234890b459438896a2b20840ae0a428392c163b86c5800dd5386d020d26a78968365084700a66b607a8b27a89930867089a70b6880400e54b8e9390e2daa9634774954386578ad0d6b847b5102ef60c12102b8290a0e4b0036d4e652c8780b0e328b4ea1b2d0fcf110168c81313498d4f24040861cc374139063159042057052141c9625a5c0d3848061152e474abce245351801b6a70e1948a2ca6850090d3985c8c2e93c56410815c14850725c2e2ad91909697034e12018454b91d2af38914d46091d3edcc006da9c3818733b5fd215507176fe57bb08e9556b90ee43003c5b6a75a49db232048e9b4246e9085eb46fcac4b4b81c05741e79b196ec33a050f26b1501c4f345cbe97c1f60c88328120a40526d4d066231e5ec0932df23a54a6a37db993ade720c4ee43004154e42458f01496210ed1a396789e68772193d44e4188020add5390a222d22c505a140244cec1723002204017861685b0e016242d0dd0e2b110fcc45a5f86c59eb137db9902ef88c79aab40ca0482902e90a32e86fcae07015d0796ec35cbe97c1f60c897b0279b18e8143c9ac540713cd0526d4d06532df4eb79c8313b90c8e9500415baa74b108b61c02c485a1ba1c56222d2f87e62f589c35b4dc1225030df3f36d189344a5db03805330423d4432d3c3b421e0284c069d4d24b333edcc4f5132610ce1134e167721a05debd814463cd55a06502414826832996fa75bce418974851974344020082a9c4f342d8700b121686e8715888b4be1f98bd6270d,
  0x18036c688101034720b1ab60462e043549c2d2285036313b90d28008ab5868083082c7e782092464090b0106e7d0c934c0102f86cba030035884340a06c55038ebfd4af6141401cf53094cbc552100200f21197855038ebfd4af6141401cf53094cbc2203084c62519be0520c013ee1a0b1c35896313a438590b8abce24091d36848dd3f9dcc50d2c0700adf1e8d6141f2995484fd3f18c2a00803917a850d188040d1c82c6ad8118b810d5270b48a140d97820612597406008635868300d02096236a939b2390a01018020b9181635170205a4b1f9e064091b9f4324d2e80c010c6b18468300d020962a7fa6a071d22031ed3223a603e5340af4dc1339af89231388c00100723750a763f934c0100c010be1b0a939a8236c8e418020b9181635170205a4b6bc3462747d0a61c2c7c98e1715048e840066d0904a6211979ba987b0a0a40e23031e71b28a948a9a1fa3dfc2a4c48e07013c9ad741e1501deac75cb10526a139bd6ef96f8f4ba031ac292ecd40af4dc1339afa1a580e0143e537e9f8aa42248c4e230318540100722f50a770d1880817248649a400598020434a17c3714a30548a0086358b83e1686896bd404ccdc130d950e6be0f94dcc2642301d306621ecb2a935048d2ba7609dde7f7292de2f875bd4b6ae5a075663d58bc0e2303690c00df5e8f4ec2e9e4485b1590358371149054910815978203e05c1dc04148184fa433d268323604a65b833403804ae350a75924c9b1d82875633ca56474dc005503809e58aff76ae83caa0e2e5faad7589cdeb77cc16040d1e0f51cf17c2d03ab31eac5e05d018d614e525abcca630a801dedf5e9fdb50c98a509897942054e760a1d58cf29591d37001540e027962bfddaba0f2a838b97eab5d6ee13bb57468091ad52583db158085298780a1b3f87496c98433844d38589cdeb77c8f51c5b573c5f0b40eacc7ab1782bcca6d21b44020072b7d7a4b143d638f36340054740a40e027962bfddaba0f2a838b97eab5d6ee13bb57468091ad52583d9dc98956d3160d0c163a04d0b2bb9ca82737addf23d473de290f8b96d5ceb7abc5f0b40eacc7ab1782bcca6d21801bec85e86cfeaf61080ac0f6385c00c42d160f68949060700a4bca076870032128771e098992b79b188e9b3a052002a81c04f2c57fbb5741e5507172fd56baddc2776ae8d0123ba9cd6a940058b01742b418c4b419484e6f5bbe5e2f85a075663d58bc09ea264c219c2269c2d5e653690da20100395bebd0e92ddcac0e40054ab753fe370380bb04ef2142e83cef5dbd58eb9621a82476679a55038051581e3b45165589471239602737addf23d473de290f8b96d5cf17c2d03ab31eac5e0e92aabcca6d21801bec65e9383a4b0e2b5dcab7540054ec13bfe370380bc5fcf2142ea74f5639d99e4f513925a815e9b82638051cd7c3b45211a2947120ca41c0286caf0a164347a1f17b1c2eef7bafde2595689cdf0581034783d473de290f8babcca7118001bebd598f4163f3c10492320485808373e8649a600817c365d01b5e7815228b010434a0c4ef14168d615138fb94890615c2634ea13444b4e72a0680a2f39874b0e97a07c5e630a8021b04598307a23,
  0x15bbe5feed550715aeb7709dda4e6f8f5caa3248c55e652a908da4300451e0bd0d8e494182f90816d5860fcf0f8148c812fb320d5462203094660c0110526091a4485a2ca1c56410869c44b4e72a0680a1d5b07e6281539d948c98433844974e34e169d6f0dd042737c1604c1792d03ab37ba3d58580795d50680916d546b5dac5e0f58e084ba500714d4c0b1d8ed1b0d8b37048db4b91018474dc00550380ae83cb97eaddf2ff76aa838ad75bb84eed2737c7afd3f344024918abcca55211b48600783957aa30590c944149860bf12168b28715900fcf108698c813112d39ca835518680a1d5b07e62814cb5618f814becc8220309696f3630e59e740a09cdf0581305e4b40eacdee7962a3d58580795d50680916d546b5dac5e0f58e084ba500714d4d0d8b0dd044f51275bc974e0ed1adc1236d2e440611d37001540e02ba0f2e5fab77cbfddaaa0e2b5d6ee13bb49cdf1eb2610ce1134e16fd3f344024918abcca55211b48600783957a765250c5a328a988be7c209e60b027ac721b166e091b697220308e9b6f8f5f66411018425d28038a6a62a9089231004057a9c1a89036a31745d65198817020d6119849ad919060be091a35618f814c6c00fd3f001f4f46f1785a24190859ac265a78e413264bcdebd388c000c84b20470990ca6dc09947c18563e05c2640434a0022b044e100c4401cb3ceec45c0797701810a9fe9a220308e986e091b64e27a89c86280bb9581c55ba84e6f5bbe5be3d248c55e65003b57a4e0ca6dc09947c18563e05c2640434a4508c413c8c4e83425c3859132dc34b01c0286ca81f29b984c84603a60cc43dbadea5b572d03ab34b08cbd0b8abce24091d2c5e10581165526a091a57501772b038ab75275bce4312bcca6d21801dadb5e93a1afa14b5846f931b549c200305008d91c89466192503004420585c8c0b1a8fd242e044405a2da33f4fc008a44a1840180883408230a5f70d7c98dac2310019aa4e6c8e44a330a01018020c9282e46058d4840b170207e92209e46274880b4684b16d1a1c2c8996e1a580e01436547309a2b2075c6a102b83a583e2f74bd0123a85c54465e79c49fa7e0041200db59a712c297dc35f2636b08c40066a939b239128cc2804060082e46058d45c08189d05b46870b21a588aa50324a0e014840b0d86882791a12c7e8f4c066271f4db80123a85c54465e79c49d2f40f8bdfa7e0041e09006dacd389603084c62519be0520c013ee1a0b1ab58962e040c4e90e16434b01c028b4ea1b2d4405b1540824750b8a88cbcf3893f4fc0089401b6340f12da28329214c41c0286cb51016c5502da123752d138fc1857098d3a84c1f17ba5e8bf78ac83ae782a059cb557308405a3db152a358509cdeb17841604df1ec05dcac0e2add4c70b965526a091a574630a9b486af32801dae45e98a64779d3de3abb80c0854ff4d11018474c124620080391babe400983c961540e02ff4d2ea7444061d8fe474c37048db40c505b138fafde30615ac83b098d2d5eaea13444b4e72a068c484603a60c2737ac5e1058137c7a358512462630a80200e462af52a061098c4a337c0a418027dc3416386b184465e79c48123a7e9f80115,
  0x12b001d0b40f8f4bc22033ce242131b6848f81137c782519bee1a0c18358360080370843417050365e11019e7121098db52c7c08a182c188d84a337dc341638859c818306b06c58470a9207c0b20a4c5e7621a46242d4e066231e4cb7e082b83c65d02673bcd601d598be2a5c87965d6560f0a613045abc9801f5f9c1366d1a8552b301401dcaa266a7c56685e84401006e1d89e38130e09014180f8164348a7032996fc1057078f905271216c545c2f39c44b50c9686a660d1e37848db18a0654e7148d42a0084401c8dc5a269281e1498c40067c0884a337dc3418306b06c2a481f02c86914e06532df820ae0f1f20a4c5e761197a244b79c4801088036d34340f0c678d60d800843417050183030b5c70091a02a582c040c4ee2f398022b0d6d0d05d1787389bc246385db64b2cab6265b59074380558bcc365400401cedc5a250681e14c7e244b830ac6a1584b85cade4e259b4246e8a603000f8bd701e5907576fe5abe1e0116f8f60b025bbe562f0002f4222061c158a95734fdcaa27bc749ccf810a870407fa68880c23a604e6f0f8bceec480c01701e5dbf96ef96385cb2ad590756af87804562f0003757a298518c2a00720d42a2e8d80001188b00052fd3f001f4f811089a201003499c010e2bcca00562a83813388c000723704c246d21800d46809038aa4200148a00e0612462002311018194e9b9328f1501c7c031499c9839402d838050d95136e07334e0c2b84c803e5c8a045caa31da35b8246da5c880c23a6d1eac800a8b00f81c04f2c560bc9feed2baa1741e5a075541c2daa8d0125cbf566f756bacd6bb7709c4e6f58bc16ef982c09be3d76938923157994da43003c17a110a1d50c779b0e0143d45a588200409e0983a130e42875431de6c38050f5169608934063f238b68c1b1c89cde79628ed1b0d8b37048db4b91018474dc00550380ae83cb97eaddf2ff76aa838ad75bb84eed2737c7a358539546630a92462af3280228f05e844828008c1604c1792d03ab37b9e58a8f561601e57541a0245b551ad76b178134063f238b68c1b1cc362cdc1236d2e440611d37001540e02ba0f2e5fab77cbfddaaa0e2b5d6ee13bb49cdf1e8d614e55189cde630a92462af329b486008a3c17a96089f46c093004066802f8f9c025080fdc6a12e80c6b0a3185400e4268f84c031b032783004358362f3b10cf512168d81311490ccf01524002283f1a0b08f363b0507a853aa189c0d1c4bc969d6408596d74a06126cb66b08e41337af4e23000259027826098827a1b024840b19a008249700942d4a71a846b0a3185400e4268f84c101f8143f310ead8010c823016496472003411040c48e2f3b06009121685c9f1149358363e058547e414810cf41120a6832360499022996e0cd00675bb804ad21138d42cf841326cc8941d82875430e0143d458d614630ab4402008a39138973c0e858260235d94214a0619b0949a2496831c50232b32f0c9f66411019b239128cd9324060092edb4eb841234890b61c2c8434c59438896a1657739510251139bd1eac2c03caea834048b6aa35aed62f07ac70425d28038a6a6058ee1b166e091b697220308e9b800aa07015d07972fd,
  0x1890b86a15068f05e73860b2165787c5c01087237db49a0f06c5c4363389d2550043968940e8f85d1416c325b112d204a2350a80224e46fb683c1b170143a550d945d043400598cd1002d108820f0e034391f00200dc5d09834ff7f0a96c1e81c7572c47b0e0ec1a00401b8ba1c098344363345d25542af838053904c365737b06142c644ba1ada41b3128290f90a26414d9b46a151401e13045abc9caa2159a1801f2733d7e3f3b8fa1f176f091b68c3aa197a1100401b8ba1c8987c481f02c281b21a4538194cb7e082b83c7c8293179d8011384401b89a1a1054e800b32610836633802940c25d38d385b907d152e214a61e20bb5f90781acde2b60f1326cbe9d2e5883b43a4d123d4737848db4600200dc5d1dc72261f01436570e83e142c40a9e1ada64c212818670052e9c69c2dc83e8ac82102b828f5268987c5c7687264d87a8e6f091b68c609c45407149a80106803b1b8b23b8e44c1e20848d6bb34aa1dc272b03de2f82dab9681d2cab16347472d9d25500411d8c0592003a0f0d8bcec433d4485a3604c4524333c054903e018d42a008a401c8dc268987c7a1b0248430199e02a48179cc7c03864b46a15728d4829040ca9341988c79cf184cb7c1a3c87c5c7687264d87a8e4e9b85407149a801056fa48ee260f0f4011759466205c08358465f3e3546e340482004333c02c6ad9281849a3e058b810188890d28313bc505b132d8700a2d3906caf0a16435b4940c25d383741002210e72a48803a0f0306a246dc49be8e790a0780a7ab1c76873b06801007b3717438130e034c72187c7ae98cc1857056fa60329d6f3907c9b368a00f09822d5e42b38b003ebf1f93c70bd0880200dc5d1d870260d091b7156fa3a142c1e02a1ada1da29281a879385e410042200dc6327134761c07834316d0b86a798a0b4801a889683405861243ae274c66271f830ae0adf4c064010e844018c9c4d2503c1a31104f314168d063113ab68482c0437e2e313a44e3f0615c15be980c8021f0880371389a170789c460d86a2a62209e4465e1a0c5e712048e9b4246fc5c6274871252a8a1d0287a41869cdd31989c7e0c2b82b7d30190042200dc6327134761c0bc3c410286cae1d714285800874318c940f1243ab179acd5ae6131602eeb83801d0c75a10c8c1b0d454c4311b104f20c0108cbc341882474f36336848740a37d1c79443a633138fc1857056fa60320b1ac34e60084401b89c4d1d87a2f0f104143d470ed14de1225052db1887c85133b0b87c9c208d42b098226cda28038ace20080391b8c1270e04c3e15c163d078cc405ae81ec54b8b5794260800893043e421eba6321e18c1856da12415bedf47260323c050ec82b57942608350a80200e46e305389a270e08319740f60c2b0f0a60adf4c06536dd71095c2a0250352a8a26a116af284c10010072371829c270ec82143ab0cf26b5b07854075cbe85270002fd7476130fc5309822d5e40080391b8c14d2503c29050f51c3b45378489414b6c621f1eba6330615c163d1016c4d27153b9001630040fc902d2285036b5793003ebf3826cda2803c25c243488acdc350aaf4220080391b89d1c0b84c3e79ac03ae6132cc5eeb,
  0x1a6c15be2d1a26246080125db60d19c3858240342cae23320680afa3007488df96a047ced7e304e27935c1e06b378ad83c2a03afa74b9620a4d4761c394200b1d8ed1b0d8b084acdc0d00174260f04004091a034662ca189095150037e2f0e1642cae1a02874450781afa747630a75bc4f510dd040b1dc362cdc0d001caba1307820007d84082904d06532df820ae1320004560cde6ea706c006cc2858921ec3e2ede003ec2041484505a9a0cc463c996fc10bf132dc362cdc0d0dd049d6f32610ce00b4e170781afa74763093d440072ae84c1e0e888a0d81186222d51b8b468080103466240335e1a233202c76212b0022afb6e90020008cc422eb26b08cb8106c940c24d0c4445a34040081a336ac3048327c088163b7ac4cbe7c1a02466781f02c8694004560cfa6f37538401b0019e38203fd34440611d30dc0d001747627098c20f76bf1827140a9d6c1e1501cec3f5cbe966f1149c00104642fd74260e97c01198845d64d61197020d9281849a18888b4645f3e0d012333c0f816414826832996fc1057099010d28d5863e044008ac19f4f46f2706c24191e07c0b19024864a1a9f082930c17cbc32890b459437ac4e1b166ac31f0227d99044061095a225a00451bcdd1b090364a0590c944149860bf12168b287159042057056f8fd1e9891a5db70e16444b50b2b8680a1d222047c3b46bd6270d8b35618f811304e22a038020cfa76391bcdd591e050260f18055038ec054cf6141481cf330144baf589bfd34440611d30006e884ad234bb3532df4205a080f4194800ec7230164803c0a03a4416c5641114942057132d8f807058c0700a4c1cb9a541b288020ce4409e074260f0f870855f20ca472098700a6f5e86ca8809939a7eb5793dd90c00f9e028bf1f9d68aff4d11018474c3d626dc0d2f42200722e8ec260f0e026735f1bd7a841c20266832906c5c1c2226cda2803c2608b5790acd0c00f9399ebf1f9dcc4e53087cac38050ec7c3d4737848db4b91018474dc0034bd08801b8ba1306a410815c509f0781c147a4c9b2fa740d1e24d1238050ec7c3d4737848db4b91018474dc00341f2b394c2006e2e8ee263101436570e83d8271850b102a759bc4540786b699308828f57d3a149a9281867004eccf4ba71a70b27a89daea550715aee87c5d26891c028763e1ea39bc246da5c880c23a6e001a0f95800e56e2e84c610b2054e836632610940c33802974e34e16e4279326c761faf83ec127454b88529834784b41a4d1238050ec7c3d4737848db4b91018474dc0034bd08801b8ba1307cac30179d8867a890b46c0988a4866780a9207c031a8540114721344c0c279207c0b0a0c086911a855381972a8932df27036082b4d9b49a6783c7c8293179d850078910a1304159c400c1250983e0c270c02a481a8547c0b72b7886914e06532df820ae0f1f20a4c5e76891083c440e8f9366d1401e13045abc8566b6007cf0145f8fd2a8a3ba1ceac35b0797300068f21f176f091b697220308e9b800697a1100371743b130fa32e82241857056fa60329d6f3905c2f39c30590b2b8680a0d1e43e2e008437db49a0f07088480a0c07c0b21a4538194cb7e082b83c7c8293,
  0x1004463c37414101ee42244cb67962acde30781a74dc2a038a4e0be0fb05f6810737048db4b91018474dc0054ff76aa838ad75bb84eed193c5fd0380ae808bd08801bc260e8d802d385b3e10e41f3214e7962c1e06be0fb05f6ba0207c063b439d846bd0880102260747a202d8203e265b40a9c380564c20364a670062a0069c2c6e8272181f66411018f2c559bc60f034e9b85407149c17c1f60bec3e033b08c425d28038a6a66e091b697220308e9b800a9feed550715aeb7709dda3278bfa07015d0117a11003784c24031186274209e61c2c1a12e1715048e9b4246ea60465e23031e71b22a6a2b208996dfc2a840ac380580bba0b180d951581c7304156ea81c0566f183c0d7c1f60bed74040f80e1a225e84400ed6f0986446189d08279870b0684b85c54123a6d091ba98230308a9a8ac82265b11979fc2a840ac380580bba0b180d951581c7304156ea760c9be2379b18e8143cb16070159bc60f035f07d82fb5d0103e03868897a11001d84c238f4405b0407c4cb6814c8700ac98406c94ce00c5400d3858dd049745b90c03c053ecc83b468880cdc12084badb4b89696500711018535311d3700153fddaaa0e2b5d6ee13bc5fd0380acde30781a74dc1f018e59e4f340a80e29382f83ec17dbcd8c740a1e58aba0237c46bd08801d876130c84eed0d3bdd6c5602b03885682addac624bf8549545405363a0511a570f8b8f51cf17f40e02b37887c070d110e59e4f340a80e29382f83ec17dbcd8c740a1e58aba022f422006f9d84c230a1dc4475633ca56de1236d2e440611d3700153fddaaa0e2b5d6ee13bb420e72a0680add8b074b07962bc5fd0380acde2be0fb05f6ba0207c06bd088021a2611482284f840adca9c828f52d2449b58993664130768783c0d2ada409441a3c1ea39bc246da5c880c23a6e002a7fbb5541c56baddc2776841ce540d0143a580f80d66f15f07d82fb78bfa07015d011bb165e844010d3b898442675bd5d3065a075881a58bd800ed732c8210b69005c84f67c20993664130ec143ab19e52b1ea381a3c6f091bb164ab69b6978600c880c23a6e002a7fbb5541c56baddc27768698ac08a9710a533cb15e2fe81c0566f15f07d82fb5d0117a11000983e03238f806350ab94464c0692d0638080ed0e76110b4e50a1613cd02a038a4e0be0fb05f6ba0243cb3152e2f42200860983e0353b26108098b3802974e34e163b439d84400863944c1f11891ba8d6fcac741079b1872cf3a050f2c5279a05407149c08e9b800a9feed550715aeb7709dda1a62b010a5359bc57c1f60bede2fe81c0574046dc56142c879657a1100430ec260f888f65b5716552b40e9a824b17b1a5740076b11641a238f806350ab9616d200b3e10c84c930728098a5d163c051e58aba02454b82d39428590f2c802183a1c0983e101b0309c300412d062f3b0e08112211de74c00fafc082d39428590f2c87820ff4d110190d8b11d30dc0d2f422005d09808a764c210131670052e9c69c2dc8041501cec3f149c0768d86c59b81a0f04000bf5d09808392680d01311f91d2e041a854768d8a9705a72850b21e590f0421b166e068f26b4e9b800e45d0ac4c04904205714,
  0x13b051be8e3ca20780a1ca2524186ec592ada864c43c0040af4dc1339b0998214ba71930865a78768467004980d69c2c9ea23a81896040039400246e801b60f6f80a22077f84172fa5f07d820e1da1102bd3704ce6c266085930867005a70b65a78980d27a897a112581000e50f00055014dc0e3a46063d824454b801fcdb1d03c1e1c02c163c1b2d2cde2be0fbb40ebd0880222c0400780e143bb1cf2887a0a0780a79c48728c3a81800f66d8e8242778bf9deeb5d079581c5bbfd56ed7681c00ff5c04055038ebfdfef6142d83cf563ae588760a405367944118183c053ce24454b8e518da1237c04dd004463d0415c2608bb7d8ed084c0693d450770268329d6f1d40c990192c080072b043c0e448e01492070f51c3b421301a4f5112c080088395be1e01366142c4903a1f176f0021b1600441cadd0f00004091a034662ca1890941a02874b71216c5400374141dc09a0ca75bc0b1dc362c990180220e56f3743c001ac3e2e0d1e0ed084c0693d444148268329d6f264064b0200220e56fa483c0e01024680d198b29a242502c77151137048df8bc38588468c35b4836625030db4624d1238050f510780a1dd88b80f2edf6974e3003f07700ed08bf78a68324c06ac8209d6f13d44374142caee72a3901c1a0287c341d03b1c2f017716552ac0e1a824b77e2add4695d1d40cbd08a64064b02001da070d31580b317a14a6007687c34480a06c7c0b219e86c0919a01c02571b7482904d0b9bc246d88c5e0e6ecfdeec83c050eec45c07a13045dbed801f5fbc564107395102510d0156efc80bb9581c55ba83a071a854ea065e84400ed720781c480a06c7c0b219e86c0919a01c02571b7482934d0c6244b1a854010880391b8db1707846246d92dbf2d899da1a731a854010072371002f0f038fe776237052b80f2565cbb7db95bc2b373003e9c0cafe069b704180ec9609b826735f07ca68468a0ca4b77e405dcac0e2add4c70b965526a091a57475032f4229901801da1d03a4080354d064768a49b653ade4a38a142c724b61f17068f1bc226d8387a883c050eec45c07976fb6007d7ef18a0b5641088c79cf18820ad6efc80bb9581c55baa1a588996c3e5340af4dc1339af908d1419498e172caa4d41234aea12074c80cea065e8440106768740e004eb786e82721fdb824004560d006f3690a76110349ea226a11c8151d028684b1ca3096040044a00db1e0781c74870b0604685c54123a6d091bf146ea60465e7b0a08c0c79c6c8a9a7ab1dfc2a3b05207013cb15741e0d95172fa20a41cc265f07d34198ac81d71a60c113ae15bbf202ee5607156ea749561a588996cea065e845320300425da1d039b04c030026406691300c0075031984c030012c08ea55071d80f56bb83805800aa0a3d0d95dff1b49a26142c790a0700a87c5def141ea39bc0640839eac71da1cec23868883e0359bc57c1f81c0582fb5d0117a110009807254cb7dca82820ad2edb1b0021320870b229438595c34050e8d85a34040081a3312018163b6e091b697220308e9b800a9feed550715aeb7709dda3278bfa070183c0d3a6e1501c52705f07d82fb5d0103e0386889020e5e84400de130185b15,
  0x48a2c020500000000c01a031a8045e02218000014000205e0218810002c0225228000010c00778a00000310247e242d8301a220000450005a0d0000111001ce1807000bc05330f815bc0272801020400068012d728003e056f0090204004300e040f81400810201a0e058a970001f028c05e76219ea242d1b0262292199e02a481f0281a031a80401148301884c00fc4e3ebf81af422008387c0a471f02a2b20840ae0f035f07c5a7260bca142c5a0761a5882c6162f30e015cd2a0d94566ad2c05d8c2062b010abe3904cdebd61b386a015e8461e04002043c048bb7804008781078de010001a03602157cc4101c826c3671bd7a800131c86b5793003ee98cafe0706032f422006f009989424a082d0f6da159a96014362c93933fd34440611d30dc0207c85138fb1c86b5793003ebf81ba63306032f422e50026406006f20004050d95c3a52850b1041687b6d0acd4b009032a73c62082b84c803e5c8a01a1b1649c99fe9a220308e986e011ca004c80d7a1100419bc066bb2842940c32648cd010012c924000a5c940c326482b38a5db6c00fa04a30e162fc0e1aa342ce42c238f8150d8b24e4cff4d11018474c37008750339400bd088d402990180229066f0185b118f44d27041590017097090d229c0ca6c14990180229061f0281233400dcf4e01290816e36e905203500b9400004d8f815254bb6d0251870b03546859c88e9886c59b8045e845ca004c80c01146f2fc5a070241e06be0fb040f1540c053646061152eda120d402bd08801bcdc021d85c1b890b42a4888a487c0b219e86c0919a01c02571b7482904d0653ae1840113203728006a01004520d006e0123d1016c10571302002290883401b8042107897130242609014d91818454b8d402006e36d820724050363e0590cf436048cd00e012b8dba9a20905262f3b0d402e500002270880370090925811ca0000334041572800003500841fc0f5cb11b424]

theorem accepted : checkW ([2 * (3 * 0 + 0 + 1)] :: [2 * (3 * 22 + 1 + 1)] :: cnfC 3 47 E0) fk 9 words = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_27782

open PEqualNP.Outside.L_lib_27782 PEqualNP.Outside.L_lib_27782.Chk in
theorem PEqualNP.Outside.L_lib_27782 :
    ∀ (E : List (ℕ × ℕ)),
  E = [(0, 22), (0, 26), (0, 27), (1, 5), (1, 7), (1, 35), (1, 36), (2, 15), (2, 16), (2, 27), (3, 7), (3, 10), (3, 15), (3, 35), (4, 21), (4, 38), (4, 44), (4, 45), (5, 13), (5, 40), (5, 41), (6, 12), (6, 19), (6, 25), (6, 31), (7, 44), (7, 45), (8, 10), (8, 15), (8, 16), (8, 37), (9, 12), (9, 19), (9, 24), (9, 36), (10, 25), (10, 45), (11, 27), (11, 36), (11, 42), (12, 33), (12, 37), (13, 27), (13, 42), (14, 17), (14, 23), (14, 29), (14, 32), (15, 46), (16, 20), (16, 34), (17, 27), (17, 39), (18, 21), (18, 22), (18, 26), (18, 33), (19, 30), (19, 40), (20, 22), (20, 27), (21, 24), (21, 32), (22, 34), (23, 26), (23, 27), (24, 33), (24, 44), (25, 37), (25, 43), (26, 32), (27, 28), (27, 41), (27, 46), (28, 39), (28, 42), (29, 31), (29, 38), (29, 39), (30, 31), (30, 39), (30, 42), (31, 43), (32, 38), (33, 34), (34, 37), (35, 41), (35, 46), (36, 40), (36, 44), (38, 43), (40, 42), (43, 45)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE
  subst hE
  rintro ⟨col, hcol⟩
  exact checkW_sound _ fk 9 words accepted (col_sat3 47 E0 0 22 (by decide) col hcol)
