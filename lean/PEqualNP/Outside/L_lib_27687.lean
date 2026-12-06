import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27687.Chk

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

end PEqualNP.Outside.L_lib_27687.Chk

namespace PEqualNP.Outside.L_lib_27687
open PEqualNP.Outside.L_lib_27687.Chk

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

def E0 : List (ℕ × ℕ) := [(0, 18), (0, 26), (0, 33), (0, 44), (1, 9), (1, 29), (1, 51), (2, 6), (2, 9), (2, 39), (3, 10), (3, 15), (3, 22), (3, 37), (4, 13), (4, 28), (4, 40), (4, 55), (5, 18), (5, 26), (5, 30), (5, 36), (6, 7), (6, 19), (6, 47), (7, 9), (7, 32), (8, 9), (8, 10), (8, 22), (9, 14), (9, 16), (9, 23), (9, 24), (9, 35), (9, 41), (9, 53), (10, 11), (10, 53), (11, 15), (11, 25), (11, 30), (12, 17), (12, 31), (12, 47), (12, 54), (13, 17), (13, 21), (13, 54), (14, 52), (14, 57), (15, 28), (15, 55), (16, 45), (16, 51), (17, 39), (17, 52), (18, 20), (18, 56), (19, 32), (19, 36), (19, 48), (20, 38), (20, 44), (20, 50), (21, 40), (21, 52), (21, 57), (22, 41), (22, 43), (23, 29), (23, 57), (24, 25), (24, 32), (25, 34), (25, 53), (26, 28), (26, 40), (27, 30), (27, 49), (28, 30), (29, 33), (29, 44), (30, 34), (30, 49), (31, 46), (31, 48), (31, 50), (32, 34), (33, 40), (33, 57), (34, 36), (35, 39), (35, 52), (36, 56), (37, 43), (37, 46), (37, 55), (38, 42), (38, 45), (38, 51), (39, 47), (41, 45), (42, 43), (42, 46), (42, 50), (43, 45), (44, 51), (46, 54), (47, 48), (48, 56), (50, 56), (54, 55)]

def fk : List ℕ := [1,  2,  0,  3,  4,  5,  6,  7,  8,  9,  10,  11,  12,  13,  14,  15,  16,  17,  18,  19,  0,  20,  21,  22,  23,  24,  25,  26,  27,  0,  28,  29,  30,  31,  32,  33,  34,  35,  36,  37,  38,  39,  40,  41,  42,  43,  44,  45,  46,  47,  48,  0,  49,  50,  51,  52,  53,  54,  55,  56,  0,  0,  0,  57,  0,  0,  58,  0,  0,  59,  0,  0,  0,  60,  61,  62,  63,  64,  65,  66,  67,  68,  69,  70,  71,  72,  73,  74,  75,  76,  77,  78,  79,  80,  81,  82,  83,  84,  85,  86,  87,  88,  89,  90,  91,  92,  93,  94,  95,  96,  97,  98,  99,  100,  0,  101,  0,  0,  0,  102,  103,  0,  104,  105,  0,  106,  107,  108,  109,  110,  111,  112,  113,  114,  115,  116,  117,  118,  119,  120,  121,  122,  123,  124,  125,  126,  127,  128,  129,  130,  131,  132,  133,  134,  135,  136,  0,  137,  138,  139,  140,  141,  142,  143,  144,  145,  146,  147,  148,  149,  150,  151,  152,  153,  154,  155,  156,  157,  158,  159,  160,  161,  162,  163,  164,  165,  166,  167,  168,  169,  170,  171,  172,  173,  174,  175,  176,  177,  178,  179,  180,  181,  182,  183,  184,  185,  186,  187,  188,  189,  190,  191,  192,  193,  194,  195,  196,  197,  198,  199,  200,  201,  202,  203,  204,  205,  206,  207,  208,  209,  210,  0,  211,  0,  0,  212,  0,  213,  214,  215,  216,  217,  218,  219,  220,  221,  222,  0,  223,  0,  0,  224,  225,  0,  226,  227,  228,  229,  230,  231,  232,  233,  234,  235,  236,  237,  238,  239,  240,  241,  242,  243,  244,  245,  246,  247,  248,  249,  250,  251,  252,  253,  254,  255,  256,  257,  258,  259,  0,  260,  261,  0,  262,  263,  0,  0,  0,  0,  0,  0,  264,  265,  266,  0,  267,  268,  0,  269,  270,  271,  272,  273,  0,  0,  0,  274,  275,  276,  277,  278,  279,  280,  281,  282,  283,  284,  285,  0,  286,  287,  0,  288,  289,  290,  291,  292,  293,  294,  295,  296,  297,  298,  299,  0,  300,  301,  302,  303,  304,  305,  306,  307,  308,  309,  310,  311,  312,  313,  314,  315,  316,  317,  318,  319,  320,  321,  322,  323,  324,  325,  326,  327,  328,  329,  330,  331,  332,  333,  334,  335,  336,  0,  337,  338,  339,  340,  341,  342,  343,  344,  345,  0,  346,  347,  0,  348,  349,  350,  351]

def words : List ℕ := [
  0x1255a20429710922d6988d35ff4470cb10eee0052a811e82c01f0e4682f9247631180642cb887d871a62bed9c214a061a6ff4bbe400d063275257015c36a10f6fcd8627e0a4d6767b6ece596e61299822e99c9958f0b001f4c80089ba8c56f0ca6e02994fd0866440651536494c002809c2310edc07139b4526b3a04c5c083cb5862780031cec2c155b4205f4e9749e460605008494c0649c42058fed8414d5086741801153e980ca75fe9b7c34842940c33e34937d3083ec76b314ee78098b81087771d4da2d35410542603c268d079685cac292240852e21204006ffa3b865e0f24c585aec13466a6f1a00ace51b89bbd9b481a4805cc00f1a825475747556bd541a54a4ab11ddb0d1911858ae59a52ebc13240c4ea373da5d19454a802a31e803757cb2561b07a3ab105912804595068090c010667c0a93000861f8d82d6c05904fa43270d01218020ccfe15290fd2c860b110188bb591d3a1728178205d602a836af8492548bab1226cb05b4c5ed06162b96694baf0dcf66743bf52537208347800a8c7a00dd5f2c9586c250f4756213bde0cf32f288341a02a86061d2e27c70007a2b43d6a0183c86112509aceeeb11152c3e05904fa43270d01218020ccfe15292182c8bb585ca05e08176d46162b966813240c4ea373da5d19454aa26cafd4919d0f37208347800a8c7a09006eae9646c250f475621238e5ae12ac18541402425e0192a00208e44585ad616439fd16541902430041a9f42e4d2059c4e430700c224a775888a9c0a93c2648189d46e7b4ba328a9544d95fa9233a1e6e41068f0011e82401baba591b0ba4a1e8ead42d8dd263330810a5c4247fd11c32c0045a0b00725a41a4d5793d55481a3003d47a92f62200a545d7c4ab40590e7f4595064090c0106a7d0b934816744d966e417ea492e8c33a1c6e7b189d41a3c1e0287362139c2382e90b4ceed868c8801448f41200ee6eae9646c251107414b101c526b15b485c0863c705a7669085856467d8ceed868c8801446eae92c44200c04d670b22de08775c2054f81441e9cfba100227047e222cd3d75096703173cd66ac97f0a4c41181d19d33932b1e102a894360eef004da09007e224cd65058fd32434c50066480650e02475026832997ba4830957db103ec78e275fed210b3ec600a234184ba4b110816419d0e03414ca68323e05a7542434c120184751ae03ab787265fa00a233d74442058c5915a7c468308153e0510777bedd80089411f889868716b0d588f61c2b0400a1b50059061600004dd640c208308ea324a85701d4e0656f0e4cbf59c2169c7137016334a84331557e8293169cc1e46005123cee682e8ec6c2511073620ca65fa9b7c33842940c34e38977e319a42aafbbec0d546a4d142d3983c8c3805276043d4a8ed073d5d8028b1e681d8d85925584653f94ced9ed8111a024d7929ad9a009e3bda86cb000c264b08911e0261401ddb3e139c2382e90b4c011e771b0942a0757c2469661ad4cec131301af1a013d5a0090bb8d84a6987d86d4629dce81317020f26f189b000c63b0b056d2699c00200aa805a47000800fa64321c00200118e874020000216001c8080000648e47002000013e38,
  0x1118e800de68abb120d26ab09eaa8f0b9801e8ed557b140048e40be25620de2aaf9e0271fab1ddb60092bb8e86c2503b0e1b55c1d5b035b075401a5d99d46651201842686d08dbb226860172a3230302c0424a78325130040bb8822a587c0b20e1d5e5d0f014bec40e988d2b10d9629c352803aa35e2aae49eb06fcae82930a9569b324f8e0463a0055e971a80384a4421ce005f236d496ac7409c7b00776c37046db909e5acce10b1ae0d37fa72e8df95c9eb29345002af508d401a0682e13884401c8682f806d1d02722179e5ad25ab31ae11ec0272fed1911ddb0dc11b6cd02003094caa20d28606ac0daad80df95c9eb2934508c749f1c002af508d4015c682e93880390d6200c2532884cca20d2d83aa181aed48b987ab0364806342feab60115385c08276046128d1066180250d34474b85c9a231d27c7000a85015c5e20868298796b88490615394af057706008860b056e689c2c2702008d401f0e04518884320b61853039bbfe88eab7c105512bac1dde0084401f08931617085dbfa76e0937d3083e00a846a00d0633107a1ac25e6138170cca9835a7b10bc1030a78900c22a7d301923dd936f84a0612e8c0054235006831938922e0f7080d25aac9aa68e0b8d41290d00dace00479e2682760c882803840062bbf0023c6827098240ec14013019a05b936f8215e528181b9ed2e8ca2a548f7600421c0d063271245c1ede45b17a3c6660fe14b884903a33965c008d42600e0c08590eee44dd6082a89dbe134675cde04297fd1e2c2d8ccc20f2d71091c332a60d69ec42f041ca5745950c2510c0102a4c0bdd07c0b21db88f762edfd3b7063db4577ea0a4df29049a28c685169cc1e46005423d1a80340ec6827100721ac006532fd4da819c2123031a71024a91741d5b998400612995441a5cc2143035606d5e5d0f0143a62a70d69ac355b008a9c118e93e3800541a09c2e86afe1236b38d6a678098980d76cf896ab7792a382e0800e427209914011e34138560ebf05912804394868090a0106e7e0c938008a218c82d7d69bbc952017040071d3803c86008f1b09427095f02c872922ed6140205cac89b2b884905b4b8664e598d306b1a16d3ebb19a9802a1499b45a00fc33062f61b57b09565b30040340556da8bec40e9883e5aa70d4a80ea6d70a2b7005428ef42e14af49aa10cc800ba0c007f774c0642f744edc136f84a060014484381a0c64b248b8421b5e4653b93cfda2d4111b024d7929ad9a009e3bdb068bc4b60c2a710920aee7295d0d6c0c0102a4c00421c03f1b05aee1a50c0d46655606c480655c1c42665b0757710690859efd57b0930193004172a34da80be9d4f8e0463a00341385c23dd85911a6c568704153f0510777bedd80089421f089ba869430351995581b120195707109996c1d5dc41a42167bf530195ca8d36a0230315ec224a788a96300407c0b2f940824d4f8e0463a00341385c2105ee8091ba046a7d45058800b439487e4c0022084320adcc69475bd255e50071301a555993d4e00a51b4a44ab9040be9d2e93c8d6e0a010840b1fdb032544edc0827d1a0246e814505912ec7d0a1fb438a0b2276f63db45672900ba3aab75cdc2e56,
  0x11b49b2d57ad83c8c2d39d540200a54cda0c65e1a0a439cf885a72367c69bc236107dbad862b5400da68318ef9e368980e74098ada400631e0ec2c1467434a182a8e08f413ab836f32f2acb69f1c001ecac0de72911816c030b1b98c265ce412222e6e12a85008192898020e39997d88333c98d0af9480029f162e1087216cdd80db729eb98a6b500529ded44192b34102fb10c2c2a70d55c1b56daa9a615596deb1d0d01594200fe319b8d79b8ab6be40054b00f42b9cb6bc9f0c906b50e9667b2829039ac22a8d78aab96cc9a95689db3ca2b17809a2c2d34609db3e25aae371327aaa382e6007a3f565fc55de4a920bc200391b684e6d909c826453a04c556d3cb598d704e65d7b1793d66ac36a9d68eed868c881e46169ccae8249a29aa8d84e52276f31a15d6de3f050f6e07fd2992393e992aa01004be30dd2e0e7320d25aac9eaa8e0b9801e8fd597f15920be46da909c8e813155b4f2d6635c139978cd4c9aaf5ec5e4f59ab0daa75a3bb61a322169cd268a84e52276f31a15d6de3f050f6e07fd28fa64aa804014997b74b839cc65c2f7421e2a82930046225087f341385c1ce5e5ee0c34585b1ba4c085301a2c1b268b2a0600815c7226ea333c98d0af9480023112843f9a09c210e42d9717c8eb1258ad486cbe0f55eb6c18cd54020099c997996a44605b00c2c6e63099745ea4e4125186888b9b84ab49aeb8e6614025386a17ba5458a192890f1460081753844c92e83ab98417d82b7332b03620032be082532d34c2ab2da88341a02a860a1d2f8ccf26342be521414987cb54b5c88c749f1c001ead04e15473952b38848160238658192a410548ac9c1f1f09ca44edeeb6f1f828ffa51edc0152798d0af94839669501ad3ebb4d619f4c800a4cbda09c2e8e71f498d0b604298be3e034571cb4a6b88cd4c014983bf9a09c2ee3c4ae79c3a66d10164005315a7c0e8c0089425fceaca0590eee44dd6082a0044a11067c22b26040b958325471091141670cb10eee44dd6082a84d3e282c88ce1cc2589dbe0f4574cd9d6de800a4fc147fd28f6e0970c2675bab0daa758910be4edc3c04e074972cc4ea6d8d0b44c0798c62331292d5852715f6463d5f77d862f5225ab8eed836accfa64aa8040147a2be1e8dd6a188ac55150501d611032e3ecd8f5686ef613d65d0f3715757e800a9681e8373166c33cb047e7e776c346446d59a156cc91c8028af477b75a8562a92ac2194cbf536a0670848c0c69c4092a400341769c226482675369e5b82603c985f25ab0a4e323c447abf2169801dcbe3b1b0942a0764432997ea6df0ce10a5030d38e25df8006831d3892c82e4a80ea50d0a258a4d74357fa70d6a334720928f5270cbe9ac30045dc4d04e174a58fc510ae65d278ccf34149801a09c440e42b8e0aa05d08371d606ef413d7640f78f002b4f266a131a2066c81971dae0dde827acba1e6e24005506b529039ee602a96992390056908500fe306b4d9953d88e0c3178208b2a184a218020549817ba0f81643c5176fe333c98d0af9485052600a846a00d04e100721ac5db88f7600501a09c2e10f141b55c1d5b035b075401a5d99d46651201842686d08dbb225cc3d3e38,
  0x1199e4c68524a84829aa10ce8b02a0a4e2f1197c5cfa6400539c8bd4e97073aa12bae74e99b4505913a1402d311a6be85104b5bf5da8abe908163f2605008172b38848e1995306b5162864a2600817f52333cbe520414d5086745815052600a7459cce44e97073a99d4505913a13a84ae99b402d311a6be85104b5bf5da8ad285ca0333cbe5204950905354219d160541498022ce672274be39d4c255c1b5d58d56c022a70014467ab0ba40d42587c0b22030877d23a742e5000228be48200cb4a143db74fee173096643075cea634b74cda282c805a6234d89d0a096b7d0a1cb347ebb6a035455f69ec40b940bc102102cba9c1fa5889645dc24c2c25706e9a615596c66797ca412ef961c699c2169bfc829aa10ce8b02a0a4e2f1197c5cfa64003417aac4e8e437951b55eb353954985edacf495b676d0bbf4d238a12d50bcc7bd72ac7c824d146d59a156d550080294d04e154738fcf1db3adb951e5b9521b49b2d57adccb482922396621001c685a1325c6624f0132fb4eefd345ea4ed6612d4b461a1a025495c1ad6452c783c8c2d399b566855b31f2093453d72b550080294d05e270aa39c7e78ed9d6dca8f2dca90da4d96abd6e658fa40d05244a3d4820038b0b4264b8cc49e0265f69ddfa676b3096a53469637317268c1e46169ccdab342ad98f9049a29eb95aa804014a682f13855290e71f128c0b57da78bd4896aea30d2938f77b34d41299e7e37317268d8f9049a28014a682f1386c3414873a59bbaadf0214c4b2f01a597586ffa3cc0614c1ac585b2fc7d3ebb19a998d0b099746e63519a002933272b413839c7e95eb952a038a3a300529c8d0632f138521ce8f4113b78571ceb9ba270b0214c270301a5c6e270796cc060c00f388492fc7aff48ffa3b865f481a4cf3f16d1d1d6e695898d0af94800294e468319789c2914473a3cf1db3adb951e5b9521b49b2d57adccb4829222fb4e100184c96f0133bf4ced6612d4a68d2a156c6d5983c8c2d39d540200a53d1c8d0632f13855290e74adb920bcecd291e20555f8fab0980d93c589eaa600781e46169ce42d3003b98cbe5e1b09439d3c7d9420ad0dd9b1eaeafdec272d03eb2e879b88b2bb40056796041e68ae826aa35923900529e8ef421b09439d36802b8e89dbd138575cde0f2d84e06042971092034b7fd1dc32f980c22c2d97e3e3353a40d28eae25036371327aa9801e5fe909aa699e7cd41231a15f29000529c8d0632f1386c3414873a5a2c1b4100148571d03a4a26eb09ca4685b13b7c5ea4eb6f518687e0a5271effa51edc12e184c631198918d0af9481f4c800a54c9c8d05fa7073a48c4c060be0f4cf3ebdd14bf1ec189c685b19a9d2069475b9a56200a5459a0c64e148a239d18daaf59a9caa4c2f6d67a4adb3b685decd35048db7291c5096a8aa804014a683197a68290e744dc3c6764c2f149c64b158f57d7d9115b481e46169cc012277318ec6c250e742560b011c4240c951c32c4564e082a0044a11067c39029a0cbc272913b7badbc7e0a1771effa51edc06342c66a67d32002932f68270738f669a824ee131b6e4ed9f12d56f125c705c1201c7ce211220a33a77cf36e5521ab9e5b952,
  0x10f968a80e28e88db724eeaa9f5d29ae01e4625aa13e38118e8014aa4af473a2371d82628039d5a827380ac8ac20fc705c1201b1f591f9f84494ee133c64ced6636044680935e506b684f0653f5e1681e595f56b1b3b72b3040800abccbccb8ea0dc61a02bd2d41d2e2b036ab601702061d91e5b25f4e9052edec491818af84925480f2315d04d546c8e2921569381a4d5792d50c58db247200a4b457abb421b088390f6c4dc76099e5b228039d5a8dec489ce02b22b083ed0b84705c1201b1f591f9f84494ee133c64ced6636044680935e506b684f0653f5e1681e595f56b1b3b72b3040800ab2e3a8371bd2d4ac0dabe12ba0eadf66f32f0680a1dd8ae5464606315f6ab6011538940c17354d37fa5df2495083c8c574124d14d546c8e286db94855a4e069355e4b54396631a16c66a7178887cb4855b1501c51d114d70c91c8029d4aa4af53a39d5699ddb07ac15b42350069bb226f9a5466568084480667c38426607918db7225aa10ab62a038a3a24f8e0463a00529a4bd5b94873b303094d2213337846b60eb7644dbd82ee12d0d5bbf4cae0dbd4bead2e03c8c6db912d501f2d2156c540714744231d00294bd5c2a93a521c87762236ec89be6968084480667c3842665b6c5a6ff4e689b7b0a7d767ad077b3690343504a8eb734ac4365807918db7225aa0463a005297a52288e744050f98c3a5ca80d5581ba6b0d56c02e040c3b22fa748297230315f0924a91741d5b9984006129a48a9f6f08d30196ec89730f4dbf9a1a20d9629f5da40d28eb76dec1decd35048d2b136dc896a807918463a005297a9c2914473a26e9e828e6129fdc2eb9d4c86114164c696e99b44e8500b4c469afa14412d6fd76a2afa42058fc98140205cace212386654c1ad458a19288ccf2f9484be2f4faeb96631a16c66a717889f4c800a4af4c2401cecb20c6d124d1400a53417a9c3414873a20dab4b8af848700aba0e87cc6b951d406a460653586ab60115385cd71254200a752a78bd5b274a4390d6c6b32617d586d25c3d4e54756b92d51238a55402007736d7a6c076c06b4faed44c7481a0780b475b86cb050071575e1d2e2b3514d619735d3d6814d646a0952d606d539381a4d564785d1d9f1a598414d508674581505264b5433842d37f80240ed682f53a39d783cb6bc2cafa7c32ad63676e566081001579979971d41b8c34057a6ad0ab60f968ae82648e4014a9e3417a9d2a8e439af0796d78595f4f8655ac6cedcaf37133040800aa156ccb8ea0dc654073d2f4515bd458b461a1802149ae97d894ed53975a574145e22c91c802953c5ea74b8521ceb81e5b5e1657d3e1956b1b3b72bccbccc102002a1a02a156c1f2d32e3a8371874be54073d2f4515bd186949a9c605b519a46e62c91c802953c8b394b856296b6af20174985f1d38495b626039dada2b22848071f9f844940f230a4d62e040c4f02d3980244ef638e75834a4d4e8f7a8c0b6a3348dcc5c9aa2eea29e622996438050de555b6a67085a6ff20a6a8433a2c0a82938bc44014a7a3417a9d1c87b576b456942e502f040c2c5a80d69b3270091c72d830aa0b6980d2e603084e52276f99b85d6de3f051ff353db75cda9,
  0x19feb8d1af579758afb0f014f2d64a0603795635c12ef94e6d95b6e2ba09268a6aa34a2b7a30d293a20e964d6b241ad4a5aa68eac014a9d3b97a39b75fcb98aa898c85b50f014379c7bed2babf2d03cb2bb9e0ca7ed1366cd8f902ba09268aa0a4e2f11a6d728c34a4e883a5941ad4a5aa68ead5b6e0052a74ee5ea7073b6cf1db42dbd803c8c4b5448e2800773418cbd360e76635a8b169f9b300402f7421db8ba9c23a8089924d0653b7063db4577e8fab0980d27a9cd81234b31d8264cbf5e32667085b0223bb61a7106bca1b8235d07678326d9a16e669feb8400657c104a6551069730850c0cbec1079185a732ba09268a6aa36829325aa22f1128ade9b5ca30d293a20e964d6b241ad4a5aa68eadbfb3118e93e380052a74ee5eab4736e1ad458b4fcd9802017ba1753844c92e83ab98417d82acce06b6af7da10edc47505757e9a0c9681e9d7c96576960c4f064957dcfda2c4d79b02469663b04cf1d9a65fab73333842200334e46796c894d2574124d154149c5e234dae5186949d1074b26b5920d6a52d534756231d002953a7737d7a39d9e6c2f74a70d4bb7fa898c3c05005322cd04e108721c0d6d46f5b8fd65d0ca102002acd8f215c8c91c802b8f7416d33a77cf31f209dcaab606a00d0680aa38207cbaaed74f8653d940a488d61104006d99304c960f230b4e6574124d14d5469456f461a527441d2ca0d6a52d534756796cb6cd02003094d29f1c08c7400a54e9e2df5e8e766226bca1b3269e0c9e0269db3ddacc346be7fae77ec4f2d957c25bc235d075b6685b998400612eadbb2262c6d730f2ba09aa8d91c50a2b7a30d293a20e964d6b241ad4a5aa118e8014a68af473ab0fb0da8c7b69d026776dc905f27abc805c2bbf4767d1f563b04c4c06bc59c4f539b0240f230b4e64b543bf63238a00188bd3c1a8d039d7da9581b7ac75565b65080340566e343f8c79b8ab6be40054b00f42b9cb6bc648e4013f57208ac500e6bb4ceed81b5a33e194f576580796d7f5c1bd6e3f59744edcaca102002acd8f215c8f6ce0680a1f2ebd60aad81b6846aec4a8034df34a8cca0f2315d044b54074b2835a94b54dd91324729f1c00294d15e8e44babd52db5cdd913435600a52f4a439d5499e0266c089dbaf6bca242d39e6c9dfac7a6ad8d704e63cae8249a29aa8d91c50db7225aa03e5a2a038a2b7a30d293a200529a0bd290e7562678c99dacc6c088d0126bca0d6d09e6b9dfb13cb65bd8957c2492a45d0758b1b5cc3d36fe6aa36471436dc896a800529a2bd5b14873ae4e918185e081153e6162a603350bd2775c5d602a836adb53d764574107cb454071456f461a5274400a54f17aae4d1489039d703cb6bc2cafa7c32ad63676e579979982040054340565c7506e30e97c3e5a42ad99239004f1ea562aec85d21abc74e126178980f256d8a4dc76099d5a82b22b083e1201b1f591f9f844940f2300244ef621e073b1d33d60aeed828034da11a8ccadf918900cd2d9884cc0f231b6e44b542156c54071456f461a527449f1c08c7400a53717ab7290e755a67ac15ddb050069b42351995bf2312019a5b3109996c1d5dec48a9f4c065bb225cc3d36fe6863d0ab6,
  0x16ec00527a0a3904903a61fdc2ffa3b865f32184585b318c46624be0f3062d2617c9766e3d7d46bd1baa5286947571281a4dd11a598ec133c59c4f53be520bdb74beb4efd8c8eb1521b55e56796c9f4c9550080290df621b4bc390a6d83ec7b6b0da82bbf1d0271fab1ddb60f230b4e60092b10f068270e766102eb0cc251a60d43004a7ccc2e5600541c65e0a6bc50fba13f5db12162282d11a6a1ddc8929c105416024265c192b80229067c39429ab0ca7604994fd1066440650d34474b802809a2410754d46107ce81363db4eedb920be4f1615df9801e8fab17ea9079185a735edb8f2d991d62a436abcaeaa010037d88682713473a20611d3a494c1782042b99749e14d041e8b0014a26eb03a4b966309ca44edf1a16badbd17a91f829461a3fe947b7052d612e181381b318c466244d54afb112217c85a725c392d4aefb01a0246d68cceb727accf865561b4f57753951d5ae5807cedcada1196d7e800ab7cd35cda215c824033db384551084ccad81ad83aa00d0680abb84a8e08616107cba0f230ccf2574118d0ad546be520b987b76446b5920d6b495c1f4c9550088c749f1c001a2af298e43995d83bec06d68cf8653d5d9601f3b7296d7eda11a002b5cda37cd2857220d6a24033db385207084ccad81944b0b60ea80341a02aee12a38207cbaaed507744dd912e61ed0ca955734ab703c8c57413551a231d27c70005e8e6dd289e0c9ac229feb9b32641ad5e0262903a76cf76b30a2b1346bddfb13cb65bd892ba09aa8d91c50aab935a98980d27ac2956e25aa18b1b686543ba2002f55c39d5260857324030280422a888e9d0b9416c1d2f041770930b095d8944e1432576fb66138172090f1af70cc8bac334ac698352803a9e6229964667931a15f2902aae6a35e35a98980d27ac096a871cc203488c0b63754a55ba2f115cc3d8b1b6865400bd1c87744620e6569c35a6e8aa35ea55b800d05e8e72bb377d80dad19f0ca7abb2c03e76e52dafd0015ae6d106b5290390ae428961ed9b0d6d4ae826aa362f112aae6956e63e413b9549a2a9ba2003417a390e655023604a2b0c353e85c9a43c510316e199175861b308ccf26342be5214149d46bd01a44605b1baa52add1788a772a00a6b417a39d140d599550068340551c103e5d576ba7c329eca1ac226cc9906b50e965e0262903a76cf76b30a2b1346bd8afb77eb0f2d64a0618d704bbe4ae8249a29aa8d91c50aab935a98980d27ac2956e25aa13e38003417a9d1ce575ec57d9e5ac940c31ae0977ca7336f7722102a81729a59f3ab734756835a9ad641d2c94b554dae5186949d124d15178880294bd1cdb86b4fcdd458a17ba1802043c51753844c92e83ab7330800c2532a8834b984286065f60ab3381adad0526231d27c7000a6459ecd04e0e4399b1ad3f37516285ee8600810f145d4e11324ba0eadccc2003094caa20d2e610a18197d82acce06b6af7da5757e5a07965773c194fe529db836044c7d635e4aeeb715d0493453551b4149c5e23238a536b9461a527441d2ca0d6a52d534756231d27c7000a54e97a39b75fcb98aa898c85b50f0168293005322cd04e0e4381ada889b3266bca1e0269e0c9dacc,
  0x1531a8246d599501c512c0680b4baf396681f31d437b338cc6e264f553003cbfdf0ccf26342be520bdb714f2a69d141f767d32001a2390e0532b54a56e6342da6cca2f2f70091c7c072efea2630f01437b820ea95f0924a91741d5b9984006129a664306f08e5f5a6dcaaa436abefa63188cc4866792ba09f290a0a4d36fe5cc3dbb2229e54d3a283eec463aaa80400d15f8e43814df15115a50c010bdaf0b95801507192080320a7026d0014ba04affa23ae75041545357099740e98e76e9e8287f709f4c80099c19f0e50a6ff6ce4d052d7309ca44ede54073adbd4d30944b07e0a0680affa51edc01f2ecb860aec4cceb6df9598d0af94814f2b07ddc6625318c1f4c800abb457e390e0537cb9a56d8a80ea6984a2580d0143e5d57625bf2bab0daa75a970c2674c810a5ff478b0b663188cc497c1e60ef6a3348dcc5c82470eee034571cb57b6e29e56aa010041da2390e6ed5d461a526ba4a069354c6a0952d726d59d386a5407534c2512c0680a1f2eabb12df95d586d53de13d5453ca9a7455500802a0d1608e439bdd99e5b32417b784723ac36e54c58db76444f5549e2c00a9b4582681cef2b12217d486d25d9d5e56796cb7b13278b2bcbac00f0780abf8906cb118169401d1baa155724f5852b771797af6dcc58d94f2a69d1554020080385a2390e6ec6949a9d1d5d18169281b1b8993d54c00f2ff7533add586d539536846df348900c4d53084cc6a092d83a6d59aee1254072bb70512c0680a1fdc95d04bdb72e61edd9114f2a69d145e5f4d9955402231d002950070b44721cdd8a5ff4a81d265c308d0b663188cc4801328b4017fba1a526bb475bd386a5007544c6552d002994a2907f72d09e6c8d4127a5a8dab30f969581b2a039565b2896000ae34158a41bdc0b637498bcbe042970092034571cb60da072ed82b7344dd6139489dbdd6de3f051ff4a3db825c3098c6233125f622442f99d6e4f59ab0da4b87a9ca8ead76d08dbe6990b4c480677e988aa210999eb055b075401a5dc25470430b095da2a69843405a5ae50ab636acc3e5a2a038a2b125a941e46199e4c6857ca41730f6ec88a7953e992aa01118e93e3800344d2390e6886949aed1ea54e1ac585b519a46e6200a652a30e5db0308e9d24a60bc10215ccba4f00220c04419056e7b777ec67fae91d6106e3a90d9e96aabcacf2d95606dbd892ba09aa8d62c6d565b0d0143e5a2a038a2b129e56aa01003455c691c87345ae9f6dca2b13468883aa24a91dfb15d07647585b99aa4361001aaf2b3cb644a696f6255f95a4ae106b535ac8ae826aa3682934dbf9730f62c6eaa01118e800d1298e43995164469b13a141054fa14425e0fd76a282c87290536c89400d012373f0649c42058ff71159d3a84b07a2ba66ce76ec00527a0a40e987f70bfe8f32184585b318c466251baa2f83d4a1a3062d47574985e4a06c97664dd113d4e6c090ccf2f9482f6dc796cc8eb12fad5486d57959f4c9550080290df621a8d048200e744500b010bdb600521bec4368e43014db2748c0c2f6d88a960a93001486fb10da481f8e770226bca1b3269e0c9e0269db3ddacc004f9dcd434ede7514d5ba84b07a2ba66ce7,
  0x1100184a696f08db72aa90daaf5b990c2637397e81bb225cc3d36fea0a4c463aaa80400d12f8e7442575ce9d3368a0b2002988d35ff4481d31cedd3d050fee13e990013389417002f91e224b8790b4ddfa642ad8a80e36dc8a2b725aba8c34a4d4e302d8bcbdc024a5d79cb34a80d69ac32e040ead730b09b42357625bf2bab0daa78071958be500b5ce4f168dc4d801e5fc601e465edb9bb2229965ea5fa79883995aa8040131688e6e6102eb00c2c55506ea03557c269b5c5d0768c345b99a96b9a4abc40062a038980d129a4a2b125a95bc23346f1b72a5cc3dbb22299655a5ca7988399527aa9801e5fc617b6e2f9402d73118e8015398b447380d2a2ed65e08416d25d60396686162aa83641d55406aaf84925494dae2e83b17b451868b73352d7349578800c54071301a2534945624b52b784668de36e55521b55ee6333cd05269b7f2e61edd9114cb2ad2e53cc41ccac06964f553003cbf8c2f6dc231d554020098b447216b9e161381445cdc2550a010338022a896c1d3ab5d770930b09b42357625bf2b199e4c6857ca41730f6ec88399580d2e3713600797f185edb8015798b447216b98be478892e1e42d377e990ab62a038db7228adc96aea30d293538c0b697808bcbdc18645950864e07918667931a15f29029965ea5f80d2e371393c59801e5fc617b6e0055e62741c8743216c00be478892e1e42d377e990ab62a038db7228adc96aea30d29353a5e02302d5feea37498bcbe042970092034571cb60dbe7295d16542193830040be802b7322a896c1d3ab5d770930b09137584e51b42357626276f93d65bf2b99b85d6deab0d8fc14a9d69ff4a3db801e46199e4c6857ca41730f6ec88a6597a97c3995aa804fa64004bda239d00be478892e1e42d377e990ab62a038db7228adc96aea30d293538c0b63749810a57fba80d162f2f83681c024a5d79cb34a80d69ac32e041c6562f9401e467ca40a6597a97e9e62004ca4d12843f8e8601c8742e14d0140bc100b704c2c257625bf2bab0daa75a970c267bb98c617c1e60ef6a33472688ba4f0a6557b6eaa80400d11c8732b7d2102c2e5320ea9101624a9116ed5d075f8285b999f7421001a242c129a62b3a6f08dd4256dca9d33673b76a436800a4f414abd6e074c3fb8466797ca4282934dbf9730f6ec887e4c4394829957fd12234d820aa132e7268a0fbb118eaaa013e9900133688e439bb12bae74e99b450590014c4e8511a6bfe88fa1439dbb04b5bf5da7a0a22afb03a61fdc24205cc86041d54c63049522f83cba0eb07792fad2dccd521b0800d5795894d2dec4abf82172b38848333cbe5214149af6dc9b7f2e61e69d10fc98e12a8532a7d3255402231d001c8d11c87345138d619801e80d2d7f18980c25fbe99d6eac3645a06a72a1b025b4231aa01be6921a61117312018900c22a88426623a756c1d2f041770930b08667931a15f2905edb9730f6ec8a0fbb2e93dc2550a656aa01118e800d1578e43816e0e52119389dbdd6de3f051ff4a3db80c6857ca40fa64004be0c8a1cefb2908c9c4edeeb6f1f8287b704b86131a5c030c8b2a10c9c180205cace2123fe8ee197c585b19a9d206947571281a4d,
  0x154af83cc18caf6dcdb955486d57ad87cbaad81bd60aa00d28e089f1c5540200a54cdc8af4e0e7796077098daa79eaeddb3e7892c9c0d2c03e382e0900c96ae2dafe3e71089128c34ae6d1ed9b1467692b841ad43a593be78a5a363e413bbb5dc255da922a587c0b21e8297548d0b69b328bcbdc02471958be500b5ae0b8089d08827d7d0a068097ebb46e81079185a73199e4ae8249a29aa8d7ca41a3733cb724357936589aa98cc497c1e60c657b6e6dcaaa436abd6eaa01004cdc88b1ce82c6ce10d1604d37f801a0ba4e91081bb081858a5d605406aaa0dd3cc4ad2e073534d9900266e15717873a9589432a68093bf586b5931ae052dca736a1e0286f446d539381a4bd095d049345346e64d54c8eb1521b55eb74d9952ea91a16c5e5f19892f83cc18caf6dd550080266e1570e439a9d12acb6512c002994a914595c6c1c87037a20286f701fdc94d71481a51d5c6952802994a57158961cd08d292b8a3ab8a40e25034aab327a9cd9a22896034050e971581b57ea43e63a80d69fa155b008a9c2e6828a9b26aa64758a90daaf5b209f468091ba046679a6cca97548d0b62f2f70091c6560b5ae0b8089d09f4287ebb5f2908cc497c1e60c657b6eaa80401337222c8639d0698daa7770989c0d42b91db3e25aade24b7b66e382e0900c3a598f9c422442968c519d3be798f1c4ebfda4217ac159f6350069770951c101e46169cda3733cb724357936589aa96dcaaa436abd6c827d1a0246e81199e69b32a5d52342d8bcbdc0247195a33125f07983195edba8a9b22a70b9a00b5ae0b8089d09f4287ebb5f2904f8e2aa01004cdc8af4590c73a9d0bbf4c77cf215c8c78e3db38d210bd60aad81b3ec6a00d0680abb84a8e081f2eabb446d539381a515b92d5d461a526ba1d31346e64d54b6e5523ac5486d57add2ea91a16c6624be0f30632bdb727c7155008029f4ca24ce2caa2210073a1d74fb6e83719a370f4b50680a1fdc94f2aefd631ae09ccdbde0ca20d28606ac0d95d0493453551ad1b9a7c7000a652a4516572a8d8501c87345b79feb8d1b841b8c34057a5e83fb929e54daa727034a2b725aba8c34a4d743a6277eb29da9635c2a2c557b09398a30040ae8249a29aa8da0a4da37373b74f4143fb849aa991d62a436abd6cbe50a6cca97548d0b62f2f70091c6568cc497c1e60c657b6eaa804fa64004cdc85c218e42fa0dbcff5c680920d6a6b5915d04d546801dcae3614ca0390e6568512c03e85104b5bf5da8abe908163f2605380172b38848e5ddb86654c1ad458a600817f445d602a83641d52be1249522e83ab7330800c2534b7846db955486d57adcc86131b9cbf414f312b4b81ccab7644b987a6dfc333cbe521414988c755500801a239b9a0110161a02516ed1b9f9f8282102df7421f932258043bb829bf820aa0f45800a5ff478b0b6373184cb866797ca42074c8cc497c1e60c657b6e20ea892a45d0756e66100184a696f08db72aa90daaf5b990c2637397e81bb225cc3d36fea0a4c463aaa80400e5688e777477f0a62c2d80d163731830a9c96b82e0227427d0a212f07ebb515a50b94066797ca42074c8cc497c1e60c657b6e20ea892a45d0756e66,
  0x100390721c398c25f5a98c62a4365f07aaf5960c5aaa01004ca4ebcd1aa9801e276cd7f155edb8f2d6635c1a37362bed28184bbe5268a004953a681ce8840cb8eb371af413bccbc1a0287f195b5f1601e857396d793edb9456257413551ac91c801ecee348e43971d99a54b241792ad1278b13d5516b4b003d01a5afe3130184beb5521b55ce71998388494baf384ab501ac12d6140253d881728064a85e0822b7a616117750ae0dab606ab2da80341a02a8e0c1f302f6dd33cab15f6940c25df2414d5086745815052723d036e42ce10b4dfe796b31ae09ccda4d14d1b9d54029f1c00298f7720e43873a5c02e3301847eacbf8acbf32776c4905edc11c9eb2df958b4e6333c98d0af9485052733cac8f40db90b3842d37f9e5acc6b8273369345346e600abd2a310572180b8393988dbf2b6eb62ac363b04ea7583ab6aaa010048db478d04adbc23ab0d9bb98a9d6aaa01005265eda2e0e730bb2c03e78329db94b6bf9fb450015ae6d0d81241ad4d6b229038d2a5289610ae42568c35b57b66c3a628bcbdc02471cce9c35a6e8aa35e2aae695a02ba09a373003913839cdd81dda736b467c329eaecb00f9db94b6bf40056b9b441ad4a40e28960340542b903e607b66cae826aa357b6e63e41268a68dccaab9a6e897ea9260349eb0a568000e44e128721cd1dbe259775b7a12f03f05115be3db825c3098d2e018b7fd1e2c2d8ccc20f2d71091c3322eb0cc68568dce67958dd52a35ea5680fa6400535c89c1ce881237408d4fa8ac310316333c98d0af94806cc2e19905ee843c550526d1b99758600a853635004e0e7162470cbdc7338b66e9c3568dcea35ea5680014c7b39138390e66f4eefd31b5a33e194f5765807bd60b3b7296d7ea00d2002b5cda28e0c85723db374dae45ea44b5751869495c20d6a1d2c94b46bfd215d04bdb74cf2ac7c824d14d1b9a7c7000a53913839d0688daa70d6d49c0da6d722f5225aba8c34a4ae03a592968d8f904ee5697c257ef2475826aa6a4365f07aaf5b60c65268a5edb9a373aa8040133720e72bb834edca7959feb8daa7289609c0d41b8c340525e85e96a0e97159a8a6b0cb8100f98cc251a86bc30040a9307c0b21df42e5671091c3a92fe94829a77eb28433670858d70a2c09a6ff24a8466792ba09268a6aa36829368dcc9aa95f07983195edba4758a90daaf5b45e815fbca5f0aaa01004cdc89d1ce549814e00f81641d526df04950a50309cc825df8c6e090efa172b0a4e2e2124785ce197c755716169281b51af46ea84f580ccf2934550526d1b9c86af26cb1355319892f83cc18caf6dc8bd00029733720e7859d3be785a7368dccf2dc936597b6e6dcaaa436abd6eaa01004cd8c39147045d1d55c7ce24a068a33a4f581df3d4ade31f209dde8b4e69345346e6796e486af26cb13552be0f30632bdb736e55521b55eb68bd0554020099b915e39de040bba82fe94829aa10cd9c21a2c09a6ff24a846679a0a4da37330b095b035006947044f8e000af4ea2873bdd33b84c6d53bb67cf1259381a85724705c120192d5cf6ce47ce21122518681a028a33b495c074b277cf14b46c7c803c8c2d39a4d14d1b99e5b921abc9b2c4d,
  0x12f2acb65b422451200a84e9645c1e86c6cc230040bba85706cbec4a70d55b03a6985565b50068340551c183e607b5c4d1a2920be4e3677ec647a020a69b72162becf2d6a10cd9c214a0618d70a2c09a6ff4bbe5382b0ee2ea334721cda373a0a4d268a000e4561644a0116ed1a025f8281b9f9f7422102e2580439487e4c820a829bf83d1600297fd1e2c2d8cc4a074c5f07a65a360c5866797ca417b6e84cba3731721cc829aa10ce8b024e0ae82930049c72360714d705158d206868091ad9b4b581b54eee131381aed9f12d56f125c705c1201c7ce21122486ae28e0c9b2d3242c4b2e5d1b51ea4ffa3c585b198913552be159571ec7c803c8c93452f6dcd1b9c265d1b98b90e6004e0e456bb9e0c8b00f9fb4676e52dafcd81240056b9b434a950ae441ad4d6b225035ed9c290389eb056c20a258a56d977920d5fe9ac322a70ae8268dcea334721ccab8f26aa633125f0ac009c2e8e46c8d29039ed9c28960357f2e0ad5b085de488b95209342c040ae39137589a16671960079f2905edb8325784cbaa334721cd8f9049a29a3732ae3c00be4e0e4577421e2a829368dcc009c2e0e42e2b1b5540200ab548022b85800010e8600040c91c80198ca100693e3800289401a0a1f4c8003f1e82806118e800241001b144205975383f4b50526d1b98013845200e72b8fa5ae5a37300270aa39c78184266129956c1d51069730850c0c463a4f8e000ba56c234e4b52bbec068091b5a33e194f5765807cedca5b5fa002b5cda215c857413551abdb71ad64835a801eec65f14c728d184c6972fdf40052ffa222ddb039bc1054fc143aadf07a73ee846342be5210997390e6009944c72856f3aade7e0a44b2e7b703fe892e184105531a5c669107a2c03169dcacce32c00f2ff305d61d306b4f3118d0abdb7346e7099746e63519a390e67d32000721dc5e81b721910bcf2d6670864ba2635c1a6ff49a29a37334e564f16600797f985edb8009d1c8772a2169bfd9f214e65db42389dbdbf2b75b7aac363f051bb99a9d68f6e0970c267987fd1e2c2d98c62331231a15a37384cba37312eb0e9835a798aa334721ceaa013e99000bf1c87730ab25036382e27ac23e71a567c51c163e413b02a20ce869a2002c877d0b94d101645bb5f8287dd0a2580439487e4c820a829bf83d164357800a64d9681d30667949a29f290a0a4d7b6e68dce132e29964d39526aa5ff478b0b633128dcc5c873004cd7e390ee602c894022dda3404bf050373f3ee844205c4b0087290fc9904150537f07a2c005303a64c861318c4bf30beb43fe8e414d36e431616d0866ce10c66a7458134dff481a2731f4b5c9501c515892d4a333cbe5214149b46e7099746e62532c9758747ae5306b4f3154668e439800d2390ee56d68ad285ca05e08416d26162c069150bd4605b461a45ed14b5c9775054073d4bead2e14cb34957870e64c06c6e264f55145624b52b003c68d12fe2b2417c9f4723d010534db909e5ad4219b3842c6b851604d37f925429ccdccf2a333ca4d154149af6dcd1b9801c839399843405a61cc3e607b5c5dfac3468a482f93e8e67955edba47a06dc859c2169bfcf2d6635c1268a68dcd399b,
  0x175b7a6719600797b117fd1c3257a8cd0722b0047a2f12843957cb33b62f38ad840680abb8487cba007b2bc39750fb1df8c36a258307409a4dee796ca6032dec4b16369b7f2bd84d0ba180205f2800138943b1708417b98c2634b97b8200293d05207373fb7801327f3adbc3a2922a76cf28ac4d046ad8e5c32f27aa9801e5ec452289005423d17843417cb23b1707b7124bb04c0e233bd1af1c1802b5508f421c0d03b1a0b84e1e9182e8d49d6c729179ad038b11eacd200801034853818cde78eb9d4d592620899d91141644682f8b73ed228f441950c0b1d9749e8729002a11e8bc4a10be1d856a0dd73094f4143fb7e1c0086d41d33c004ddd53c76a282cfc14226ea0089421f4f8435b82a8373205693c191401d3f68955666c091adf6537abc7066949ced74f58e9581eca10215d45b5fb36175c1bad039597a2c5e24f553003cbd8896506d747002b5508f45d7cb24697076931136652d5924f864ec134f5a0ef6680274f06b1adf6102fb10c2c2a70d55c1ba6985565b56da834050fe30a2b44005506b50e964015aa83d1085c29bd4205f62185854e1aab8374d30aacb6adb50680a1d2c87f1852451456200ad5422ef45f210d25c498e8a48a9db3ca2b13424eb63959a41d737810a6034b980c25e7348a241a3c70cbdff4727aaa6719600797b11005423d17842f8ec5c240f4e7896fb655e853c04d730f3a9b5a046136081e4976099de8d78e0c26480056aa11e84380ec682e138903d49895d33c73b766c313d05273513fb7e6a4087000100286c30163e003a9660c484299420590e99b2028ad2b83740054a482429e506e69dc9da8226bc96b2bd2b03cb2bb9e5e1b28f2da10015aa83bcd05c1ea3418455111d3ab60e97820bb8498584005c2bcb848428308aa223a756c1d2f041770930b095d895cc3da08534a28a673ad8e5670c86001bf2b87b7eac013f052a75a3db81c32f27aa9801e5ec452289005425f1e8bc217c762e1207a735c9501d4ab4145624b528022ebe3494915279d1e5a82242209af2577099da4907119e3832da11b28f0056a3d0870340ec682e1489c3d42be9841f491198a7763db45c08169a84d8215df82648189d4011e84381a076341709c3d071196850072002a5559a0dcc6c094f2f06b66801ded8421a0a4820795d7a595dd606f3c19575d53f73802b53a42968f20f2baf4b2bbac0de7832aebaa7ed142054d81240ad0d2b1280ea766441ad4d6b22da11bf2bab006a75aad8e5670c860021edf3f050f6e048a24015097c7a10e03b170a64e1e9cf38ad840680abb8487cbaaec4b408c937d3083ec53bb1eda2e040b4d426c10aefc0f24bb04cef92bddc8d6112102af1c1b564e81729a59e13240c4ead947874b2835a802771e84381bc762e14c9c3d325e53b7000421c0d063248b83d233a9098cae0deb2bd2b0e15e5d0f01436362da12b63948a243a590054274b22e14ca03d1d0716b0b58bc598204605d971f47bd4015b5924072329eaee7fae2c03c3a5941ad4013a57168ac53280e1765807cf064575ecfdcf581ba131b5b7aa382e8d78ac0395d902d616cc1032e3af413bde0ca20d28606ac0dabd84600817d894e1ad34c2f3,
  0x11f02d36a020a5c8c0c219f88a9c0a93c6a7aa1a50009845174903bcd899e32677e69b0226ac9e74329faf0b40f2baf6b037adba67ae62ca0dae8e0057294ec4192877990b21cfe89298c81216020dcfc192700114431a050fc3d58070100259a401a429c0c66ac99bcf0c41175ce8cec8058ecca8600455683bcc01c526e159b0ec1318020ead4169d800c33c0b84d97113564ed9934e864f0134f5a0ef669a82469589401d3f739556c00763590a6c296380a1d2f87cb4f4139501cf37114568007b204a41ac587d8a7763db45c0815df85a6a0790c011e611d8d04e1809efc194cc0136a0a00cc8c0ca2a6c92982102c7e7c190246e81450590eeb7c0a1fb438a0b222c631044cecb9c0c66a40040081a3f5a07162f14605e86947da451e8832a186a7a058ec0136892c9389044110803ba80ce869aa0c00800b4c0647f774ea8486980b94090732f040bac3a663a7b286b089ab2434b31d82678d01de4a900b820038e9c01e431301c526b170228a956ca3c6e7b189d426481e028775049be85a766107d8ed6159bcf0133ab5db4236f9a44806109996c1d5dc24c2c257229bb2262c6d730f4dbf9c32fa8cd1678b1c8ac011e8c45e250872b457c76450ca76e59fb4500153604906b535ac8a40e289610ae40d015ed752aae43a62a56da9c35a8cd03e5d00532791872abcd18e18cd48139658200466088347e63632d03910162c5e315a1a302efc14245ecf975d7368860b20d6a8b409481c3604944b0333e0680af6ba8f816555c874c4434dd2b6d4e1ad10674d61d06005c0826032892997ca04126a75f216022583015a850d28fb48a55168f441950c353d02c77379e3adbd338cb003cbd88bfe8e192bd46681f2e98584008f4622f12843957cb257a69243ba80ca7ed19eb98d81241054d6fb40ad1e38328630d3959dae83d6a2b03d581b42ba8b6bf55b02b8372e24eb2f44605d22f35a071623d04639ae8e47a20b2831d0287b97adc7deb1d650819a8a4bbf092a46307d741d61b504e6d5b998e81310018f2d9129a5bd8927aa9801e5ec46a33459e2d36fe5cc3d8b1b1c8ac011e8bc4a10e568af95c76451e676ba42054ac0f41b98b2bb9e63cd39540b89e4277b9803d6a5606d56c02e1cdb28f2da10264827aa9801e5ec44015aa847a2f087a2f95c76240f44d973ca13193b679456200ad1a4b41fca8e0a48a9db3ca2b13463e7abb2c03caebdac0deb6396ca3d22892da1026481e028778e048f5601caec816b0b27aa9801e5ec44722b0047a2f12843959abe592b93496132284ced24bbef00ec13c706009e479b06827098258f3f8c81286b70dcfcf9a09081710160fd331564500666608d16046364a703334189049a997bce4841602248300c01056a1434a3ed2295459950c353d02c77379e3adbd338cb003cbd88bfe8e192bd4668008f45e250872af934961d8231c1f63bf186d44b060e81349bdcf2d94c065bd8962c6d36fe6864975085606d5f750e98a9c35a6b0d56c02e5cd3b02a20ce829922a587c0b219f86c09199fd0d6e7cd06202c8ab20824d330442c0431b242b50a1a51f6914aa2cca861a9ea68311d029ef1e9c9087a3c66080189065c2a6f3c,
  0x14ba306e7b189d50c161e02912ec1da44f2dc6dcaaa401abd64722b0049df68a2f90b441d5cc3d6e6668084400669c8c4a690037d9cba9196035ad28038a6b8a40d297a4a3b28d3ac2aeb8780a598fa27421da45f4287ee88722b0049df0612e05194a85e078940d5fc489aac8c0b63db38dd509eb060c5a2fb1719582c040c944d3ac1e028769189d09f4287ee88722b0052e4ef83097029a40f2fe24bd544605a4a06c6ea84f5852b4947d11a598ec133c496ef9f935581201c785c1123c74e00f218e81426d4c56863d491e5b8c18b486ae494f45f62e32b0580819288e4560093bf5f0612e053455da70d69034a6e92a2c5719582c040c944014aa349e28f83085349a22a699e24b26ab024038f0b9ae8e0891e3a700790c740a136a62b431ea49f8287db28f2dc90d5dc65624a795ec2a8b14c0102f940722b0051e4ef8341702e14d1338d81278098d6b276e9ca40e2aeb9663e1e029dfab1da464357a8b14a2b71c8ac014793bedf0683097028ca6318823101619595159d4d87cea4844e840d1e19d0e3c050ed223915801f6b31f091cbb170cbc01278bbe1c414d8eadf42877099fba976cf84e708e0b9e3833cb72435724a7aa2c50b01032510049e3cf834184b84e0a6cc72b31f5691a914483479379e0f014eb9d0ed2314d58e45600a83edde682e6ae8b0014c1b7f03a64cb46ffa3af6220093c5df0e50a6c68b0014c1b7f03a64cb46ffa3af6231616c6e62e412386654cdcc66a61e02d20681dd6b8cac1602064a200a551a4ef830970a41a0a6b5753a1b15b701a028775a53591a8254b5c9b5661f2d2bd8551629a75913a13e850fd490024ef859184b8551e8535d45800a60dbf81d3265a37fd1d7b118b0b6373172092335370cca9034a60d68f7aa7989ea5fa8b15c6560b01032510052a4ef830970a41d0a6b68b0014c1b7f03a64cb46ffa3af6231616c6e62e412466a6e199520694c1ad1ef54f313d4be1c02d2d721fca9501c1b1b56c72531d2cd20eb9d453593b67945620d1e16d089144d458ae32b0580819288024f127c1a4c25c1e8535835a798a9ba40e01696b90fe54a80e0d8dab639298e9663e9bb28c81131b1a202c068f0b68433a1d2289a8b15c6560b010325128ac676cf0049e29127c1a4c25c1e85358319a902733d04009d490058f80136598307c7e1a9e8840b1d0287fa945bb47a9220934722b003f4f05c240982e14d48c66a409ccf410029bb29d490058f8c811590e4c6c6ad235228933a1c1a3c880b0780a89d0876911c8ac01508a3edde682e6ac3ec56ab1df876b9a58309d8124def4419a633e433f30f2f434a25516353d0bce83a0522dda3d49505323915801fa782e1207e260b85352ac8f0b899a68ecf8d2cc0051e40ed2a69d4e4e069b0244b571ad6452071456e00a39a0a84cd353204299968dff475ec4603458b0b63353836ae3731a40d1c824a3d71c3320053695278a3e1c414d253204299968dff475ec4603458b6b60dab72091c332a60d69e620e01437b82baea74fb9eb40a6b23504a96b936acc3e5a005424f147c3c1c4d6571a0b8550a688329d8126d41441991819414c9152c00a1260903fcf8ce8b02a0a653819,
  0x1179d12a8ba1a5000da3c0f87627d56ac5407149c63c2e8eaac015c90150963b136ae793618bae6f3564c085262c2bfe89041541dde009c42200f844e156880d59401c53591a8246d673c3791e174755669528448e00ae480a84b1d8ac4dabba05808433f001a09c4517068180a6fe46cf7eb7b12bbdf26032af6126dfc6008342e8e32b17ca016c3386645d61d306b4fdfa7605441990cfd414c8ccf815260d4f5434a46ea951af22ddafc143ed235d78ce59666089950c00a5c01f077310fc77860611d46494f2e03a60082de0e5d602a836ad842ef7cafbabdcc0e39997d881d3115572454b002b94fa5be0ee3f1defc1a4d5612d511e172f03d1d382fe2426cbc605ac20fc5f6321abb062cc77e4985e960c48f40796ca4deedb3437b1298cf8800cd0c91254825338bce8954593d611baa315ab256d85498454b276054419d0533434a00296f8712ed5c771f8ef7c319a9026e41040081a3f5a071670a58bc594204605d9b2048bd8163b47a20015d9c0ede2fc4b0618c1f49bdd8b1b4c67d86d46864892a43a04d75083cb65581b6f6f55f754aa2c8a964ec0a8833a0a6686940052e00f87b2a8ec621f8ec39bd07144b0535a8680a82da07cc000ae3dca81c30649750868e25599c57dd435bd22a593b02a20ce8299a1a50014b803e1ecde3b1887e3b0e6f70308b7384aa87290023512803e9f015b75d43a62576269c35685fe9ac32e6f53b02a20cc867ea0a64667c0a9306a7a4aa2e8694a8d7916ed7e0a1f6910052e00f87b378ec621f8ec35bd625386a5e08536646128b830c180205ee71baa546bc00a5c01f09c4a228ec622e1086414debd2b0374605eb63948bcd66905a6cdd73d06908163b47a20015c9c8ef662677cfdda498f0b81c03909c8264500471e02b086f026756d1e4df22178a80e2721c96ac2938838071ec184c9600933c4ec68270436bada40d26796a3ab97aa83b9b895ae1401e4f5727ab45672906b2baf68ae6273b35abcc163b005292280341487626d6871623d59a40100275cf41a42004e5680ad98ce8299a2c087c0b4e5cc824d2eb0c2d86a66d8867e7209116ed70cbe374971cb4667f0a949f8288b6ea0429830a90d6e82d35f34180cda1394880b1d02589dbdcf3b31b2668319bcf1d6de7fd2a5c3098c617dad1a9e92a8b7da4686948cd4c014aa4ce265268a1d89c3bd6848d6a636dc8980d00528d0522712b5c33a0a668b021f02d397320934bac30b61a99b6219f9c82445bb5c72d199fc2a527e0a20c2a435ba0b4d7cd06033684e52202c74096276f73cecc6c99a0c66f3c75b79ff4770cbe2c2d8dc4e6796600797aa825036335326abc6a7a4aa2df691a1a50014aa4ce24d145f1d89c3bd6ba505b4ad0ddec27acba1e6e200571e881740550b8e41e64db7276cf896ab8e0ba3fab6ba38015ca54810068290ec4dac0795d7a5b5e5606f3e1956dd33b93a082b3d683504485c71a824d9931b59cf0133b4920e0184c8a2a03bbe7e29388448e5941b5d1c00ae47d0068290ec4dab1fad0380c20ac5e336a82302e8f4400224b24e2411044200ef486d3a04c4d673bb61b8236fc8d9f635da908a96246947c0b209f46809199fe8a95,
  0x17e22429cab4b94af041506009077785ca688e2aff7509a34cdc302149f828ff9a9edba4b571456f17a92cd200801034840b1dcde78eb9e8549e00a3ce600e72e90077c517c962b27d1af83cbd8bcb86133709f8287b6eb984b31a5ba66c0091405d4c0e48b2273988b19d02531045d73d33b2e70f1ae7222a3f139b4e8133cb70eed8930bdb82391d61b72aa9005cf35abd6dfc2982da665ba32a1a4b15270349aa925ab9cb3181d26342d8cc4a2f520051e00de5fabd3844200ec7ecc346b1d99929ad505c740ba096ae28addeb0550069470490ab696b0005728eaf278ec4dc80714cb2555b072ea840abdf6881743d60aa00d28e0800ae2bd0450e3b30d1ad76664a6b500572949141a00943b136b748b34844e7289b2a45e60d1fba04b379e2d330fda1bae7467640022b04803993844200ec7f226e08da0216fc8d770967ea15c1b6dca95b6aa90043f8cabd6d0aea996e9eb1dae6ce034565082b63959a4270319ab260c2a66c2d22f3068fe6f3c310460b2c5a661d73a33b21c0248a705cb318d0b633125f719c6560b0128b0269bfe12f00c95138194566c7f9f0a93d56c032a1a869428ade2f5220a5d36a0230308a9c0051d305d240ef8d488c0b601c68dcc5c9c18af1e2f5220a5c8c0c22a707f9fa1a51159b0051d7c982e92077c6e282004b348034853818cde78eb9bc0853356498b8c0b1d92d5c515bc25e0ffa2412cd12164578f11a0be050fb48a24a61602064a81527bf5da00a3c017c8b2e90077c6e282004b3480347f379e2d330eb9d02c764b571456f0978224a61602064a815278028f155f22cba401df1d9114e31982265433ed22008022cc43b0a71896f0dc0480721abc74e00f21c9b8626cb9d5a8796cb083edec4b1636c77e34042960c33dfa937b8448e2f3a25516d7472be12d38836cd02003094ceba840028ead4c8ef70297fd12073782599d56f890b223414494df0280b011faed0c9500114803e916620a7197456dc0680b3a7d94d641f2d1a82454d39a5986d53bb04c4e06bbe7e4d564785c4b57074b8af84aea1000a3c8238f06b2b7702a83d3a0aee896910c164ec091681a20cc6c09a0a64667c1f02c87c456da9eb1d0fe310aea65082b639ae6cd9b0b48bce70315a0726a40588f48a9c1a9ea8694004da10be59220ba50251007609e2e224272910bc540792b6c526e139aa4f593b04c5808ab004f2d6189e2a72a3ab5d8c1f6d08d86fa6ec898b1b49061a1bb4bbe538196fc8d33004da819fa8a00cc8c0ca2a6c929822a705e744aa2e86945dc255c1b55b0000be561749443200ef88db920bcec1391e8001266d1e0e9c37aa15d452bd57366f58ed6c733818b2840b3484d592cd85a45e60d1fcde786208ad330eb9d19d91141644682f8143f5da8a3f3ed2265430d4f400a851e245c218ec29c2b344859059644682e0123e050e32b224a6fd76858088a3f0649c42059052e46061153815278d4f4fb4880228e42e9207c3be0eb102b434ac4a00e29ae29034a5ac09c0d25eac015ca3480a84c1d89b560b21a6c83aaa20ce83004c06492a44ebe575234b0619f1a49be936fe6f08d841f68679bad862b558e783b04c60083a9b45a6a,
  0x10992de16099d6c5271ab0063c2ea9d623b553ab682247179d12a8b2e8fe42ad270349aa95f66096ae0051e46af1dede2922e4af03cc189c685b19a440361116318822eb9e99d973878d733117a91950cfb4885ca0e59a5406b4f621782061611747f4dae0028ebe578ef302574ce5cf35890b1fc298ad3e0746840aa0f9d45dae0b690045a21007d3a9c816d80a1fb437cbae282c4305a274e44bbc011083be9159d8d3083ece91b1cf0de118c010dbd8375b0c56a8b4d4bc0f1db2226e4305542b22bbf344ed704806d5921a5980f249b6e4eccc94d6a82e392d5c515b8448e2f3a2ee134baf5406b4f621782061611747f4dae002b9475f2bc779891b3e34de11b083edbd8375b0c56aaf03c76c8b0554c73c0ac8aefcd13b5c300404806d5921a5982d3503c86eccc89b5b4b5c9b566bfcea402e8d7a5606e81741501d5b74bd5c6535aa0b8ebb84ab836adcc5747eab6012d5c515b8448e2f3a23d1000a3974763f91b3e34de11b083edd6c315aac73c1d82630041d4da2d3509b90796e4985f23ac36e555200d5eb732b09381b258a935524b5745ea42f3a4e7675d1faee12ae0dab730ab600028ebf2e8ef3bc624a9133b85d42001475697477989dcd062e612cde78eb6f3a66cffa5403752e184c630009c4ca2cbfb086536fe4cbdda02149061a71c4bbf18c1f62b559f2161e5cec136d680f26f1501c4e430700c264b7858052718f0ba42ad270349aa95f07a3b555ec50eada99b8645c93f05183133db76342d73096334874cd9d73d800fe70f125aba2f520891c5e744aa2d3bcb005768e5d1d8fe48ec13352c06d53bbe7f1e174855a4e06935524b570028f328e3c17e3bb003cb6bf2baeab9b39d3ee70313504a6b3b34eddcc259bcf1df3f75b7a3c2e7fd2a42ad74cda5c302703601ba98c609aa925aba2f522ca0e7f296c089ae8e0051e651c783517e6c1dd82d2e52bc105418024268c1726c085240e2bfe6ae612c1e9ce99cc487f17a90549eeb9ece1e200aed1e005d1d8fc08192a05c9a8a0b1007e8775a2794f8143f687141645ea4fb488549eb38532840cd904458c620899d9738789950c00aed1e25002e8ec7ede75095ff4a74cda5c30800fe631899d6d7c1eab005bf235eec2a72a67c85b59d149c5bb618f57d82aa639e0564577d809dae1802024036ac90d2cc169a81e4376664aebd136b696b936aceb03740ba0a80eadba67ae67ab8ca6b54171d5c1b56c21a2fe5da9134192467d33cca20ce82991f02c867e45bb5f8287cd05cf3831b1a202c8ae62baf65abcd21a40891c5e741a9e9f691a1a5096ae28adc2a4f22a7156c04ef2c0147892c9105d200ec7f9d3cb64ef9e6f08c00dc6d3418c2c14675bcea12bfe94e99b4b861001fcc63133adaf83d5600af761539536846ddb0b05542b22bbec04ed704806d5921a5980f21bb332575e89b5b4b5c9b567581ba05d0540756dd33d733d5c6535ab7e4682e3aee12ae0dab770cf7e8448e4b571456e454e2ad809de5d75ed4419d05323e0590cfc8b76bf050fb488549e353d50d2800a3be1cc9948988ba401df32014019a638d458112543434a0028e9d2e8ef9657725a43004824342e530045a2500,
  0x11544b8505773e5d600a851e35086821c7618e10ce8299a2c087c0b4e6fc867e0a955c18145bc001428d42600d02e1006818e60ce8299a2c087c0b4e6fc867e209342a550b715c18172cb916f084720c5ca80d22302d8dc4d801e5fd8667968bd4a9b5c1a9ea86942e8fe2ac832a1832510051e7126682f0c23be514c2dc544059cb2e45bc211ca890b2234143badf1cca6d7001479946a28d03118477ca19d053345810f8169cdf90cfc4126854aa16e2b8302e5974239512e122ddafc14536b8353d3ed23434a1747e1928d458b01a44605b17a90028f328d3e1a062308ef9899a00cc7c0ba2c08824d4e6fc87c20b0102b6e1a9ea86942e8fe03488c0b62f5245bb5f8287da440150a3c6a24f8680ec31c2a23f9bd04153aadf07a700265138418b95447f37a082a754f20f4e9b0c6242c9ab2622c6004e265148418f915ea56b6a0350e71a9ec4a6d715f98005728e5f1d89b5b4078582402e5f07a3b555ec5266e191724fc1460c4cf6dd8d0b5cc258cd21d336806c02e502f041cb3430b16a17a2996438050d96d541b56daa22c60fe30c411adc7deb1d75cf4cecb6508270f166c810aea28ade2f5232a19f6912e8fd5f98005768f1e1dc7ca016d817820e59a1858b01a4542f5181694cb31b898700ac00f06cb6bf8aaa8372417ab6d527acc458c1fc6558026208d6e3ef58ed4eb4bd8bbae7a6765b28412edbce1e2cd90215d55ce448f40515bc5ea465433ed225d1fabf3000a3b68f03b136debd4ad6d406a1ce353d885e081879501e44e7674dae1747eafcc002b947911e07626e43266831315be6f3c75cde04297fd12082a83d3a25cc8dcc6132e72728929e0c945f6912e8fe2ac832a1801479c400f0611d89b95a90b0102b6e7e0a1f341880b0011a8a44a00fa3c17090260c730633564cde786208bae746764002711532322773418b984b379e3ae6f0214bfe8904b33a672009c44e00fc4472c12333e0dd023e05a282c43e121dd713b33e050fdd4854aa89299049ae01205b8b05b4c5ea4353d3ed225d1f9253ce399d386b5162d36b800a3c01c878308ec4dca164468313b33e050fdd4c1658152ab8048e32b224a616e29253c600817f8c1dd6c5674eae4d2ea8e598b06271a16c669117a9536b8fb489747eafcc002b94791404f03b137200a1f3186cb7501aaa8374f622b58200a62b8be1ce3091c733709569c350a012a2c50c944014c721842dc57a5606e8c0bd6dd291d6a082a855b205d054073d4be532c92d5c515ba3d1000ae52a8e3b130775b19990c181c998d2e01b00b940bc1072cd0c2c5a85e8a6590e014365b5506d5b6a88b183f8c31046b71f7ac75d73d33b2d94209c3c59b2042ba8a2b78bd48ca867da44ba3f57e60015da3cba443bdbb1a21b03104603c975cf4cecb9c3c6b9c813ee1b72aa9006af593cb724c2f91edd82aa270364b1526aa57d9872cd2a035a7b102e502f041770930b0896ae8bd4a9b5c179d0ca867da44ba3f0051d5e3bcc48d9f1a6f08d841f6eb618ad5639e0ec1318020ea6d169a800da5d1e05c27dc28490854e065730f4dbf932f768085241869c712efc6307d8ad567c8587973b04db5a03c9bc54071390c1c03,
  0x1ac4beb43915802a7479b415c99a9ece062eae4cd592c189988231a169958f19a444a1b00b2c5ea46743bf5243c050ec7e39158028f3691411139874a082b5a1ba07175d903de3d597a330408c0bb2e148f790016690421483591a44605b00c2c6e6309973938a1729ce67b159d222c0ea482caf4e399d386b5162c5ea54dae034783c050ec7e39158028eda571e0c25cc3ae8ad1f9d0e8a43628adc780a1d8fc722b005428eda592b8f05cbd0b637318cd21c8248072dc32c890b209cc88d06733d8ace9f02875241f63e8bd481a3c7ea48780a1d8fc722b0051dc4b344583867536c9eae26c7c834f1f563b04c4c06bc59c555993d4e6c093bef06967cf5773a1c1601e4b571456e132416d08d9478f0143b1f9ad6439158028eda571e0ac538faee798f2c03c9ea734b3caeba36116743a290da3f56139b6482f3a70d663e93b29f4287cbac2a5228adc26482da11b28f7ea48780a1d8fcf2d96d9a04006129a64758a9006af2ba8b14722b0051dbe873097194369dae834052b1943e5a7a5e8a80e28adcb6841e028763f0e98a9c35a6d70722b005428eb22e1486db29eaecb00f003d4b4562a9959e68094e8746b591456e3c050ec7e3915802a147591b0b85322859125343bac2c047c328325130040be9d45a048c0c1b0248a96199f02a4c9370c7daa24a91b6685d48c400667c68f2d9129a5841f6f6258b1b681158e7818020ea6d169a84dad57e60ba3f1a9e85e740051c763f923b332d4cd2082aee22a156c6db9205d0540752ebcf52f94cb3501a8738d4f621782061b01dcca4b571456f4dae1747eafcc5763e00a3b407645164468313e5be050fd76a282c89c2c06911816a1ca51b98c265c14023938a17e15458a1928c5ea54dae3ed2315644e7675d8f9950c00a3b40c23bb04517996910be656192e1d7d9125aba2f521591424030790c22479cecebb1f93b70f0133a9b44dad0051ddc76360ec8a1234b30daa735bedd8262703676ba77cfc9aac2b03e3d1f2dafc96ae2ca0dae8e7892c24030790c4dad0891c015da38ee3f9941055dacc42ad8d1ae2a03a975e29966a0350e71a9ec42f040c3ca40ba273b3aec7e3eac260349eaa600797b147ac157f60910bd401a99d6e4f5951996ac011201aa72a109a1b59e92b6c96ae28ade9b5c2e8fd5f988e9c1e24b0900c1e430891d8e78180205a6a136b45e740051da0771d99638d210b183ed1c4b15aadf349d826240333e42756b884d0dadbb0f2e79d68bce8afcc0028e3b136b45911a0c4f96f8143f5da8a0b2270b01a44605a872946e63099705008e4e285f855162864a2600817f5b15644e7675d8fc7ce2d1c48a00edf6c8acdf17a9536b865433ed225d1fabf3000a39e47626d6f20c56f99d31d737810a6242c7fd122341820a9f18583bbc01388a4220089c28ce8299a2c087c0b4e6fc867e45bb5f9cc82cb02a5570091cb318d7091253209346a7a7da4686942e8fe2ac832a19c733a70d69b5c005428f38680ec3017e10b2234189d99f0280045208fc7d223982c88d0627cb7c0a1faed450590fc284f3203488c0b62f521a9e9f691a1a50ba3f8ab20ca86209351253005428f388d34076180bf0a9d06,
  0x121a6090852ef357db790eb853c20bb4e675bab006a72a3ab5db4236fc8d9f0e5b07577095716dbb2262c6d730f4dbfa2f52189d46e7b7ea4a8a951e028763f1c8ac01476896e8512c9be850f975a1b948b2a060081527c5ea4fd4926dfd33add5803539505da6bedbc875c29e11d5aeda11b7e46cf872d83ab987aee12dd9131636313a8f0143b1fab8b639158028ed12ef3467418050d34980c900169d508fed848d38dcf7454a90c9c18020549e004d218ba3d0b7283ec76b30cec78098b01077370bcd600621d06029e10205e6b169d850076107c4e7063b58566f8e0b8f0138fd58eedb920be478825ab862751e028763f62c6cead793d66ac01a9ca9b4236fc8d9f0e5b075730f5dc255c5b6ec88722b0051e40d15f6df2908c9bfe9507a2bae7b2e184037538b0cc630009945a24f85fa2b2766896520b2c7fd29c02475cf65c3072eda11879c58663188cc497d88a5ac2442f270364b5626ab23c2e8e9c04c0790eb8526b170205a766107d8ed6159bcf0133bb4dc6564494c96ae8bd4a9b5c189d5fa921e028763f62c6cead793d66675bab006a72a6d08dbf2367c396c1d5cc3d77095716dbb221c8ac01476885da7947fd29d73d970c2716198c617d8890eba276682bb90c1645bc210d3910be4adb149b896ae8bd49fa921e028763f93d66675bab006a72a6d08dbf2367c396c1d5cc3d77095716dbb224494dc6561c8ac0147689dc2ed3194f6513b72b5844800ab564885723b04cf6babbc94835a874b210019481c0f21cfda255598980e6c333c6802b391456e13243651e3c050ec7e39158028f21578a35d2476099a82277929af280800e78320790e7ed11301cd86678d005672906217f879db95001542b91ed7541ad43a5929038aad325ab8a2b78bd4826486ca3c780a1d8fe675b149ba442f92b6e4f59ab006a72a6d08dbf2367c396c1d5cc3d77095716dbb221c8ac014784389a27769cb1c024820a9cb3183d16342d806ea3312004ca2d08712ff0f2c820a9c02483d15cbb6806ea33125f6224266a5ae4dab325aba2f52a6d7001479948e10e22a8a1a77c8fcfc4c077734c567225ab826481e028763f1c8ac0147909b05066b038cac892985b4e5cc3a1dd6f8143ec7cb28f97cb649522e83adb342dccd52008800d57959e5b22534b7b12373dbf5243c050ec7eb9878e45600a3b455c5b4b8fed8004317490360b69c2061c38028eda571e0bc5cc382c8297219388c0c0c0108a9c0a93c005d240f82c97b53d7641f2d1501d3d5d94e3e580795f5aac0daad805cbd5474f5b1c9456e5b42245123c050ec7e39158028eda592b8f05e8fc7594207a5a99b200fe32b837429e6b2bd9dae8a2b72da10780a1d8fc722b0056a8ead2beb63e520715d7a555b5606e84c6d7640cc103ccbccb8e8680af4b5074b8ac0daad805c081858a1f319456e00ad5468eda571e0bda73e9034a34048ccfe860b227308bb5c17353720acf22855b1501ce59a06cb6532cd406aaa0d8738d4f622b58217281456f4dae03478373da45123c050ec7f23ac0e45600a9d1d5c5f2416d93341898823399e9958eeae4c4b00c189cc8611a16cc69719a4402d317a919d0e3c050ec7f23,
  0x10a94896ae8bd4862751b9ed2e8ca2a55a25b598f9f4287ea48780a1d8fc722b0051df087330653aff4dbe1a4214a0619f1a49be985251363e3eac9eaec99a62c03caab327a9d329f34b3caeba36114880c9d0e8a43623a8dbecaa8b14929e5c074c0105bc1cbac05506d5b085d994a2b709920b6844ba31b28f6896c827d1a024667f1b9ec780a1d8fc722b0051d64ae43979952167085b42369c71bad86307ced7e6896d8a77170205a6a189d4780a1d8fc722b0051e3cde611a09c2792899de8d78b38d2cf36116743a290daa2c530040bba856995da490700e3e71089105007139a85808179dd881f63b58566f3c47d871a6d9a19c2110019a7101299ca2b7099206275a2a55a25bad8e522891e028763f1c8ac01475dac95c5e201971e4f539a59e6cb6ce8705207154cb3d5d9601e57d69456e132416d08d9478f0143b1f8e45600ad51e3cae56898cb6a7a9943e5a002b4b4562a996d4f53287cb4540714eda57d6ab036af84aeac8c33b1b59c2c043c24a2f358a1a523872ad805c0817ccc454b0f8168b2a184a243271456e313a96d0897465152ad12dd6c72b31f3e850fd4924512413e8d012373d8f0143b1f8e45600a3be064193333cd0129d0e0d6b228adcb6841e028763f1c8ac0147571b0ac53b69c04c078e0b856d28fd58eedb920be4fb763c70ead4169d9a421615919f635dc255db24ba328a956896e436dad8e522891e028763f1c8ac0147912c9545e2210050d29536b3d52009d82757ac9e5b80093b418c74db8205e77169a9881f1301d8ed6159bcf11f61c69b66867084400669c404a675d421581b189d4780a1d8fda25b1c8ac0147592b9545e146c9f4c20fa4ae0c53ba7324c7b68b810ba840b4d4ac0d8980eafd70a64a776dc905f27abbc6802b390c4ea3c050ec7ed12d8e45600ad51e452155110816dd93d2d454074f5761fc614c705807a14f257d6cee4eac0db5044af84b5e4abab23b84cc33b3b4922c04038062f3584488515b84c90313a96d0897463651f454a8f0143b1fb44b63915802b547782a8884014c9764f4b51501d3d5d87f18531c1601e853c95f5b3b93ab036d4112be12d792aeac8ee1330ceced248b0100e018bcd611220a21cf1a048310bf69c9eb35600d4eb04b571456f17a904c90313a96d0897463651f454ab44b713a156c72b31f3e850fd49245123c050ec7e39158028f237c2a9144420439acc60f9e340c38d36cd0ce108800cc53bb4e2025338b810ba840b4d4ac0d8980eafd70c4ea3c050ec7ed12d8ace439158028f2390aa8510e2c94ae41ce31b0ccafd7483112217c961cbf698a4d62e0431f202d3b24deec2b2260334baf2ed489d50d406b27d11234b4f6212d5d17a9536b8313aa5d18d12dc4e84fa143f5248b2a1152c9b80d0867414c8f8164327104fa34048dcf7454a8f0143b1f8e45600a3be0be320c99b8c1d2cabf5c52b94805c6cbe474e026038ada51fab1ddb64b5704c914baf5406b4f62536b829358b810313a8f0143b1f8e45600a3c958c5f1643a28bccb4885f32c9c962a009345a24f85fa29a7668964d1280459520aee7cbac68090c0110d6c199f02a4c1f02c829aa10ce83004c0653aa1,
  0x13a8f0143b1fa1dd6f82305cca39158028f368fb91b4c28f8205e77169a9881f1301d8ed6159bc00c23c8c050d256478c84c0693d4e6c22b84aa77cf4265d3a1d1486c140237db2c76b3938b5162864a2788f980204b571456f4dae0f0143b1fb44b617328e45600a3b6964ae2f170cd216d5b59d233cb65bd2561b284d8f4ca7e3eac220327abb260348ea32c03c9ea75c074d2cf2bae8d8455bc1e743a290d9541ba8b155ec224a78c0102e9995b085d99567607195912532f94096ae28adc26482da11b28f1e028763f1c8ac01470b994329d7fa6df0d210a5030cf8d24df497460f0143b1fb44b639158028ec34c32b0f33cb2fb10bd8a489a521d70a4d727db8b810c7c824df4756a0b4ecae0da7776c2b22ad80454e12d5d17a90c4ea97465152a3c050ec7ed12d9049a5f282cec0e32b425e08a0b224a68775be08cad842ecca39158028e5d0b998caaf849049a5f282cec0e32b224a600a3aec2e6532abe12bab217ca0412685808454e0549e5c2330d94192a2282c87332cc7c89763e85097463f525454a8f0143b1fb44b639158028ef823485b56d6748cf2d96f4944d8f8fab27abb26034b00f27a9cd2cf2bae8d8459d0e8a4365d996a2c557b08c0102f940824d0b11896ae28adc26482da11b28f598f9f4287ea48780a1d8fd86ca1c8ac01477c1708ca727190d8459d0e8a436a8cd1c90e8f9c45007159bc4e6a3c04c58083bb545e776207e675b63c71be69ab005a4211201aa72a67c84ead7109a1b44670954280428adc62756896d663e0c95212f0450590e6644bb1f4287ea48780a1d8fd86ca1c8ac01477c1702c46569381b2017135531daaaf83d22e4af62ec189cb8611a16cc696eb6f4666100b4bfe88e212412d64b5745ea4e12a85008192a0028f328f3911616875664dc3ab004ea6da9e684d0e825adcb34a85b4f2d66311a6e41598f81a3c450590e6644bb1f4287ea48780a1d8fc722b0051df0da2e0588c1030b08bec4575ea9c35a6d700150a3b6964782e5b5591e231301a4f539a59e6c22ce874521b54668e48709cd42c040bcee77cf3103e4b571456e313ab44b75b1cacc7c9144c25e0c365384aa1402064a88a0b21ccc89763e850fd490f0143b1f8e45600a3be1b4c62e0588c2e8f9c642ad1401c9c0d159bc9aa93c6823b555f07a45c95ec5d8313970c2342d98d2dd6de8ccc26780805a5ff4471092096b25aba2f5289d09c2550a0103254450590e6644bb1f4287ea48780a1d8fc722b0051df0e46d0982d0e0205ee8152a90f14e0bc97595418026032c78e275fe9b7c34842940c33e34937d25d18d12d864a909782282c8733225d8fa143f5243c050ec7e39158028ef861b2b0f33cb2fb10bd8a489a521d738cac5f282b83616e52ad804b5745ea4b31f425e08a0b21ccc89763e850fd490a4d62e040b4ec313aab610bb8849f6ec78e1d5a8454f905354219d0600980ca6df0940c24df49746275fed210b3e34d12dd152a3c050ec7e39158028ef861975958784bc267965f621150e5ec5244d290eb8526b93edc5c0863c70ead4169d9a421615919fa855b008a9c56c20b8105dc24c2c257329c6562f9402c040c998827d1a024667f,
  0x110a653ed18791018b842a6df0491fa50303fb625d18373da4df4cf8d11d3a5e08185840061abd0c5c1e8595c0b20a6a843f4ea84869800248923e1e8fc8b1e173b5991d32c855a4e0692d4a68091b56654071ada0535c1355f3c2dd20694b324458c6208a15d4eb9e99d975cd9ce062fb48cd4802b360c01008011950c2f3a0448e0b1d8b4ed471b002b5367a30cb8501d858186698b93611a16c5ed0bf8ac905f276e4079278cbc8eaa2738466a6c1551381a4d57d2069471b002951d883e9d4c3250b82c657a9481d51af1557200ad52de8842e140c9318d0b5c9b08bda17f1580f26482f60aaa4edc27034f19725aac4e7091d56382e9091a22c631045d73d33b2e70f18f915db246a089b3299f0ca76ba2b03cb6bf0891cb28332a19ae8e159b06008179d05a767da449aaf8cd4e9034a38d8015da54f1863b0b16ef06952bb84c4a06bc6804f5680279217636098460184c960f21bc04c2603bbe7e29388023eec150408a194cc0136f8a00cd2818a2a552e8c0050938921e8fc1643c5105345de5508669d7fa6df1418034842940c26194cf8d24df4c21b0fed81732a1dd6f823344b7454aa5d18373d8f0143b1f8e45600a38d9d282e3d686f5d90565e8cc102302ecb8523de4b220cd88aae0dab610bb521234eab601706c515b83478373da45123c050ec7e8775be08c17328e45600a3b086c1f63c718ad569084ec1367c84f2d26d47c52718f0ba42ad270349aa95f07983138d0b63348801163b555ec50eada9149496ae8bd4862751e028763f6896dca574405916540c0102a4f2e0d82e6543badf0461c8ac01479b3088b6582da62f5233a1dfa921e028763f7295d1016459510eeb7c118722b0051e6d000c916cb05b4c06911816c6e26c00f2fd524c0693d5b2017476aabd8a48a4a880b22e1ce59a5406b4f6217820611b47ce228691e026776ab103ec78e37cd2d2108900ccf909d5ae2134368cd3720acec04b5745ea54dae03478313a99d0efd490f0143b1fb44b68775be08c39158028ec22e0d8c84f53ce8746c22b84ab09971486c14023938b5162864a2515bd36b83c050ec7e1732acec039158028f1e6f1d8c25c1b616034844582302d71cce373184cba9c3572716a2c530040bf629ccf62b3a752422f52a6d701a3c1e028763f0b994722b0051d665cb02d8a80e42644a6590de7039c656b069b5c7bc795fc741ba6b437acbd1181747bc922891e028763faec81982065c28a2b71c8ac01475997ec56582da603488c0b63713600797ea9260349ead900ba3b555ec52452544059170e8fc7dcb34a80d69ec42f040c2c25719a6e4125aba2f52a6d701a3c33a1dfa921e028763f43badf0461c8ac01476d309645c330b637138cd21801e805897ea926035b82327ab5bed9900b8f1a08ed557b1491495101645c3a3f1f36dca975e72cd0a659a80d439c6a7b115ac12f19896ae8bd4a9b5c43badf0469b9041a3c1e028763f1c8ac01476d30964ae2e19b92eb6f3062733adc685b5600c669153cd402d2ffa24133117a90028f3691391132500d5eb753cd4ca1d04b585cca00a3cda3ce445c382c8bb5a273105cd5480357acc985f23d01e5a525ab0a4e231,
  0x1ce2beeaf7722102a835a9481c512c0695c8172c06913a19074c51816cf6514e5bd46bd1baa358454a1a356494957bb04c4c06bbc953f68bc59c555993d4e10019b2f80f218980edf6cb1dac2b379e0271fab1ddb72417c8e29178892d50756a33e3413240dcf6d9478a4d6c53b8b810313a8b4ed471b0024d127230d7a3f1e85a3f8957975a1840f01401508d401bcc6620f4381a5701c566f13df0f0138fd58eedb920bcdb7291c5096a85e416335329ae29034a5adc7c0b93e8a2742209f4526b7d0a0680917021fa921b9ec627509920780a1d99a9ec42f041ca5745950c2512193830047cbac667f0a9490cae169d8ead4a38d8722b0030d645c0b030cc1e60c4d7ed38d0b62f0599e5801268c449f0bc450fc6c1682e51d6de845ddff4770cbc01328bc487e360b415bd33cb3a84affa3af622e79c4585b10163a66d19984569f00c0b884908bbb86654c1ad46bd1baa0029d4b93449c83f1b0596e458f60ddb24783eda822350489eb06cca4dad1a516e7c329eb9a76ba41054ac0f42ba8b6bfae6ce7031159b26a4040ad0d2b118020100228199ae8e2ca0c5e740891c163b9b9045a760030d645c1d858186622c7b06ed923c1f6d4111a8244f58366526d68d28b73e194f5cd3b5d2082a5607a15d45b5fd736738188acd935200c010080135d1c59418bce8112382c763a050f55c815a1a562505bcdc822d3b0e4560061ac90c5c0b0315d8378099db3e8fab1de8d8e414980da8d789eb025aa294345e07a93535fc4a302d8dc3a2eff60c5a4dc397d6a47586d9a2a4011001aaf2b129a5bd896827cf3044dbe0923f4a062b6391fdb15eae7ea492e8c48a24ce871b9ecead449be99f1aa38d8013661ac90c682e0f42cae5dcf31e58079a59e575d4e874273847d5852074720a4c06d46bc555c93d604b5452868bc0f526a6bf894605b177fc6e1cc18b49b872fad48eb0db3454802200355e562534b7b12d04f9e6089b7c1247e940c0fed8fd493651e974619d0e5b420dcf613240f0143b332bd6f37209d5a8937d33e35471b0e4560061ac90c5c2805818b79742054e47fc17011363990226364cd063399ebab9307a2c005303a64cb46ffa3af622c18b0026d279145df88633059fe1131b24cac79a0c624ff9ccf6643075726634b80439cb3133a1dfa92004da5d228db010c3d0b4382c8bb5a26cb05a23f8526743bf524e598c0e92009b46e00861e85a1c319ccf66ac975094c41174ce4cac7893fdcedd3d050fee19968d7aa825035cb318d328ce877ea489aac8f0ba43579370c01368e3690c783a1387a1682859176b44c360b80004ce24fc722182cff061153e47bb260329d7fb48420068339345c2427c18454f91eec980ca76e0d1c4b7db2c76b0015c9a491e4b848823c11416840a9130d82e0226c732044c6c99a0c6733d757260f45800a5ff478b0b6074c8cc4a65a35f0797aa8250349aac8f0ba435760c5a4dc391e80ce877ea4801368e469b4863c1d09c3d65475e86665082b63966c2d22f35a071623d04008163b9b90400c359170a03b0b030ccf6ae71d203941ba6b4661d0287aae7ac15401a51c126e411c8ac00c3592bd0c5c2805818b77fa7032d2,
  0x1169d8ead467c68824d4494dc6560b16c9aaf8cd4e90341c8ae8e360052986b22e830cd568f0ba496090c9001268e45a00c02658046db95375b152009d82757ac9e5b80093b78e8d8dd4cf2cbe0f2f62922178024d248b4018160dd4cf2cbe0f2f5504a06c9eae4f56802431680300992417c9eb3256dd58027609d4e547937b68462a03b76cf23aa89ce000a2475bcba4b1d08840180a19c03089281e43770984d4278b38aab327a9c015a8f3b1b06d2d14824ae0aa056883731401d3c19155673f949b024d8411adf6ee133c7071f22bb44469529281a4f32c76ab22e4c0052ff9aced74e6129581ee99ca15d45b5fc4aa15cd9bae7a9179ce062b40e275f22b364d480b11ea5830300402004d7472551659418bce8112382c7737208b4ec937d1049a8929858b64d5794d7000a4c0986c059110760c332d0a00e40054aab341b98d8129e0c8d6fb9fca5e24b6c08824036ac901e49004e9dad6421a0a410113ede24b35048240334b301e49761163c2e90ab4daa7004ea38d6278a82065174855b1f22c74ca4e06bb5984b529a0246d599501c515a2002a83731ada0535c1355f3c2dd20694bae4458c8575188235cd9bae7a6765ce0622b364d480300402004fb489950c2f3a0448e0b1d8e8143d57394ae1802535861527970cd37208b4ed471b0e4560061ac82c0c2dd22302d806c22f2f70091c733a70d6a35e8dd50014ca5c41f4ea7205ab82066e35971d79b89e96a400543f8c429e6775228c9d06b529509db3e139c2382e8fab0980d2aae49eb0a5178971f5606d5f095d48dbc236dca9bad8a9004ec132fe8aaf5990d5cf2dc932b87c0b209f5f4281a025f2eb199fd0dca4dbe12818ad8e5fa926ca3d2e8c48a24b6841b9ec26483ab5126fa67c6956c0a6b0c864e45951ca570c0102a4f0030d645d1e8595cbb9e63cb00f34b3caeba004ee3cd82d1384c12a949da8229d1e5af2842056798f40ad0d2b10056a3cd841168a24e1304a4eba9d1e4ac0f42208b2bb7709a798f78e0cd2b128038015a8f3b1b05a2a1489c260950b1a855b33040540732e3af32f144b0f4b50680a1fdc94d71481a074b9471b002b54ca52b4bc2065c759b207a5aab8370fee6b2bd29ae0ada1a40d2971f8cc497c1e5eaa02a4fa6b0d83160e971581b55b028e360056a4ef857178ba4b8fec5c7af8b0b6a35e8dd50014b93c61f05e0a47c0e27218af780e0184494ee9c3c59c6c091a54a4aa94edca800aa0d6a6b591481c512c215c81a02bdaea1f2eaba4adf34c76aa24034885e2134495b6dae19d8267957074c54e5bd46bc555cc6e264f5552868c00f526a701a42fe251882af63e756a33e3413240dcf6d9478a4d6c53b8b810313a8b4ed13a13e850fd4951c6c00933e1c8c3552287e3d0b2b894ee9c040066cbe03c8626038ace51f56483104c0680275236c2f89c4a1404aa4ac8f5f0980d25a94d01236ce276e5400550ae47b5d55d2541ad4d6b277928a40e0800ca2580790c34ae1301dbed963b58566f09921b28f0054235006731154792a1387a280e2b844d794356493c193b04d3f68bc59c009d3b9b06d9c441a4215d421a3895606c00de672b955258834842ba8434712ac,
  0x159269248822100772516c66911797c0052e01240e8ce5974205505773fe6a860b3984a8b40bae7b07a73a6723604ce1e312a80d4f4333e0e8143e058f518434c27776960c12018d17f255f04750245ec3915802bb368d38974b24da491044203e104d994bb84d3e193c7073d7347c8a820abb444815a1a5633b5d14dea50321581ef58ea15d45b5fb28415b1cd7366cd85a45e73818ad0382b364d480b11e8c010080135d1c59418bce8112382c763a050f518960c17580957c2aa4a9a4f8b4ec937d33e345f2813d6151af37dc92769d28cce32b224a6162dcdc82756a0e4560061ac95c0c411a1b5c310018f2d9129a401266f9d1c8ac8f57c980d25a94d01236ce276e54005506b535ac8a40e289610ae40d015ed750e98a9c35a6b0cb81030b083e5d00541dcd857978a84e15038bae59d4e100153604906b535ac8a40e289610ae40d015ed750e98a9c35a6b0cb81030b083e5d5727cd2a525035df3f26ab23c2e6f9a63b551201a442f109a24adb6d70cec13909c8f26f005424cd867268e85e2a13857674f18020484f97580d1c4aaa4a006f3395c9a2f27c40cb8eb371af413bcdc4800aa0d6a853c94a853ba93b67c27384705d1f563de0c4c06a88344b5428606bc0f2b036bf892ad811816d6c725c93c5da6d947a45125b4204c903c050eeceaf84aea46de6c486aec18b1d5a8cf8d13d60555cc6ea951af0e45600a5cda4ee261ac910d30b22d0287758d812f8df0ccf83ed509b2e353d0bce876099e5b8db955480357acabe12ba91b79b0756a33e3400a5c9dc4c3440eecf27280e906b52950a775276cf84e708e0ba3eac2603496a85e0797f128c0b62ed3ad8e5b28f48a24b68409921831690d5c01509b49e34e2591d0b854270f64eee4332a082a8eaae0f4525036002984cb89aa981d31c8245f07a65a37fd1dc32f5ec44f2dc60c59b72aa9006af59004da4f1a8bb88e84e1eb4c143d438ec766608828046364824806563cd06312c04e67b04153ab9307a2c005323ac40e995200ccb4757acb062d2669bfe8ebd88c585b1b98c265ce412386654c1ad458a6008174cd4faec66a7481a4dc825f2838cac162d8e457471b00294c359030ccba9d088ac0f42ba8b6bfae6cdd8459c0c4566c9a90060080400a3cd36ba38b283179d02247058ec740a1ea312c184abe135629b9045a7649be89aaf29ae0929e57b0a2c2d8dcc5c82470cca9835a8b14c0102e998be50a7d75c6560b16e3353a40d0722ba38d8014a9330d640c698184a69109a1bd896d70da09f3cc10ead449be99f1a0049986ae4d17091620aa056883731401d3c19155673f949b024d8411adf6ee131a54af1a01281b201713ccb1daabb4452217ced75258a9581ebe49a15d45b5fa302f5b1cd73669179ce062b40e0acd935202c47a300402004d74723d1059418bce8112382c773720802a1268f45d645c29130762c0634c44696600274ed6b210a410110ba3f5690ab6482f27036471425aa1781e5fb4df2eb4305916f0840aa0f45805824ed88eb39bf235dc255c1b56978526b89d9ab639170228a957ea492e8c48a2462751e028766681d2583138d0b62f2f82cb1c02472eda9ac355b008a9c,
  0x116020ead7189e1b4236307dbf236ec898b1b67d8da1bba2c092ef94e06532f7494951253209342c665d8e276ba2b03e22c67ac750aea2dafcc41165082b639ae6cdd73d33b2d9b0b48bce70315a0726a40588f410027da45ae8e32a18b283179d02247058ec740a1e89dc7332fb129c35a6b0d56c022a702a4f9b905865b8dd52a35e1c8ac014b59268ba0c13c99b167786f09eb02aae6a35e0052e4d1c67268e85e15840d6577257030040053297107d3a82c143307d8ad5639e0ec1318020ea6d169a800c23c0b84e5da3c585afe14c662503a640792be0f4cb46c18b4985f23d01e4de2a22c96acbd5447b064a06bc1f64d531a8246d68cf864ed114f5cc535aa082a815a1a72a50c607ad4db342b03620032be12253393d611baa002b54b9d3d1d4d65daa9085a080e04ef58ebcdc4ca102002acd9020d6b5c1b94a85595ea14f2ed24958713ba9038071f388448828691e0ccf78328834a181b6cd0ac0da259420032be124952094ce27352eac82c04346362f3bb10ba414156c73454ab651e9746245125b420c4ea13244dc82c32d93d60555c91538ab6000296b24d1747a0c13844c6c932b1e683189602733d820a9d5c983d1600297fd1e12f08b0b514168cc4a074c43bad7c1e9968df11f60c597aa8930bc940d92d589aac8f0e0aebdac0de47a0ae9ac9eb08dd50bec4a70d69ac3a8d78ce875606d56c00056a97366d2b910782e8f44c660898d926563cd06312c04e67b04153ab9307a2c0052ffa3c25e11616a282d198940e988775af83d32d1be23ec18b2f55126179281b25ab135591e1c15d7b581bd74d723d022594db340800c27332be124952094ceba842b0bad38e1e5acc60f93d611baa17d894e1ad358751af19d0e4141002b54b9b311849a2e8f4ba3829038a2b13463e775227ac0aab909921b28f9eaecb00f2da10014b8f2b8ac3d130e1d6f81421b4efb7605ca6373dbf5240044974903d651fc6409437286a7d0b9346e7b00268ba411ea082263649958f3418c4b01399ec1054eae4c1e8b0014bfe8f09784585a8a0b4662503a621dd6be0f4cb46c18b3e23ebd544985e4a06c96ac4d5647b1e27334f5cd23d02082adb342056820031a72a50c62be12253387ad4ba8413d611baa17d894e1ad358751af04c905b4219d0ed947a15d4f58eb2840cd90002bb5aa5cd95a883c1747a6b06935584b8fc785cf975c86ae866549b871d381d4da4f5846ea85f625386b4d61d46bcaf84b6cd02003094ce00ad52e6cbb3c1747a2733129dc5d0800c1e431301c576793b6053c23ab5db4236fc8dbb225dc25a0215706d9fa827ac0aab955b00bec4a70d69ac3a8d782648189d5b28fa2a54014b69311589a2e9007a5d253b8ba100183c8626038a4d62bb38b810d9478c4ea13240f0143b92a6df15c303daea1d315386b4d61915385c082ee1261612b9052769d46bd1baa155724f58528cce32b224a65f281049a162db3e34937d1d5a82d3b4dc82391580186b20616c5b19a445e5f0014b804903a33965d0815415dc860b22d0236048ccf83e05bfe6a434db984b4419c1e9ce99cd060112a8260329d7cbae7a960c4e1e3434a25516353d245ec00aecda34e2,
  0x13ab5cf2d66d08d8c1f6fc8dbb2262c6d9f636859176a422a5891c01f02dc424209f5ca572193868090c010667f0a9486e7b4ba328a9500541c0c2439d87a1651e89f4282f6bc877d7cbac667f0a949176b430f42e5671091cb318d0b62f115e0724c2f8cd4dfa9270cca9835a7d740150a4cda4922820f4f3a221939176b7d0a0bdaf0c0120aee7cbac2a52430f42e5671091cb31930be342d91c522f115e1e24b568cd4dfa9270cca9835a7d740150a4cda3ec24d1707a78b344a0a894022de105773e5d63404c22ee86b60ccf83e1fa4dee1728260325e082754261611210aaec4ae61ed010b4e38c60fc9eb2df95b15aacf90d58027609b6b4153ac1d5b5220e466a6373dbf524e1995306b4faec96ac79690a4e2313a802a1499b47d84bc4d1707a78d110c9c8bb5be8505ed78600905773e5d615292187a172b38848e513c1c3903a64cb472617c66a66743bf524e1995306b4fae802a1499b49244bc1e8705b1b8745dfe6743bf524c18b4beb55200d5eb2009b49e4518430f42c3d649882334189958f399ec4b00ea35c10551b98c265d32d1c985e009b492450672af0cc27bdc5e8e192bbf852e4124068ae39699d0efd49386654c1ad3eba00a85266d07810f439a221df4bdaf0b958667f0a949c42443059cb2e45bc2102a83d1600297fd1dc32f8b0b633125f07983165eaa24c2f250364b5626ab23c4044c35f42882d35f341880b226c732044c6c99a0c6733d8acea0737750f6461c7ea48ce871e02876022e89ea35e8dd50aab927ac26e416196c722b0052d649a06009b67609c905e796949eae29224805c1001c74e0753683c86261d04c90313a802a1228f309645c2a1387a40529a31e4a06cf5a04d531a8753ba904c905b423651e00a8479645c2a1387a261d334d43a7709a775278d01da491390e402e0700e3e710891050d23c0723b5527ac0aab9a8d782648189d4b6846ca3c014b91b09649a2e0f4382f93d5e4adb900b8ed7e8e9c04d5234b3e743a8fab0d6a626034963b0992062752da11b28fad8e5228900542451a75309645c2a1387a3d1d1481c51589a07b5b1ca451200a84e9646a2e1507a3a9c1b024ef46b651e00ad542746a341707a3d24bb04c0ec13c70627bf47eac776dc90d6ef46af550695284c90313a802b55091469d4c22e138963d1dade276644a01cb2e82bb86809845dd0d6c199f1c3321f0fe983549bde9ec40b94130192f0413aa130b08908557625730f68085a71c6307e4f596fcad8ad567c86ac013b04db5a0a9d60eadaa8d786e7b7ea48014b91b0934782e0f438a14e06490854cbdd5d895cc3da02149061a71c4bbf18c1f6fcad8ad567c86ac013b04db5a0a9d60eada911acf26f151164b565eaa23d8325035e0fb26a98d41236b467c329eb9904157688902b434ac676ba29bd4a0642b03deb1d42ba8b6bf65082b639ae6cdd73d66c2d22f39c0c5681c9a901623d04009ae8e4aa2cb2830891c163b9b905865b27ac23754a8d78ba270052d649a1d83005478b0b5fc298cc4a074c80f257c1e9968d8316930bc012491469d4bc358756f075ca8d541b230315ec224a795b08002e8c2441c01c4e6a159ae4ed88eb3853c2,
  0x17a2302e9144a3de55d9033040cb8516d09471b00236b3361707a165a848d6d034b327832761ba7ee7004e90a6c291baaf201749b2d1d55af5504a0693d1b32b0c66244d54af96b39a8c38010d864ed7456079657d5a1bd65e88c0ba45128f7957640cc1032e145b420023d16599707a1646840bec430f169c35a6cc9c18172cbaa35e8dd521185a50d111cba4d4e03488c2d6733d890b22b3a752401a3c88d05f0287d8f9fa929dae8ac0f2cafab437aec81982065c2ab2f44605d1ef248a24b684a38d8011e8b2f9665c1e8596a0d26abc96a8a40d1781ea5d5183138d0b49e8da38d8013a8f4622cbe59a40b8165ab7a67967fd1d7b110049a2eeb51840bec130f15599ca69843591429b8a6b876cf9ca79a40d2382ea5ac242ad36a9def1e66081970aa38d8013a8f46166902e13c2c8d944f064d6c74fdce009d3b10a6c291ba1d1a16cbe2f17b42f03cbf8ac905f271e92d14171dcdc820d1e305552156c66a7481a52d61471b00244c2592690c5c279307a3b62d40766008414dc5f28034780091309649a2e0f42e3be2b976c600852d725f609501cacce534c2512c06b228573cf8653d6814d646a091b4e73b5d1581e595f5686f5d903de3d597a330408c0bb2e148f792c883361ec6624be0f3062d2617c96ad1e17034785b4224512d9479a54abd544755600914810c5c2612c7a16456450ae70d9627c322803a7ad029ac8d41234a94940d2aae49eb0a51e4da7326aa643575f07a4d969dae97b112b03e2c2d2cafa3348ad0dd8319800a6bb20acbd264de81cdd98204605dd49065c291ef2591ba373184bc2a2c524a79c82445058c0107195912532f9401a3c2da1122896ca3d0eee70cb1ff440048a0ac24d1707a1737048d6d034ac678322803a7ee72aad909910d984a6b8a66da9034a38d8014a9d461cab3481b0f22e8eaae3f3f25035dd3827a9c013a90360da4c39c56481c5f1cd7b118b0b4ee6e8f9e23353a40d296029b9041a3ca38d801509146a10c2592690c5c240f4dd3172092342d7195a2f110b0f5781c930be463f69c718c1f3cb4a4adb62b54526e8cd4c627570cca9835a7d740150a4cd9849a431dcb83d370fc7f6c49bdc2e504c064bc104ea84c2c2242155d895cc3da0216fcad9f21ab005b5a0a9d606e7b0048da49a431e0b83d1fd9a250544a0116f07cbac6809845dd0d6c199f07c3f49bdc2e504c064bc104ea84c2c2242155d895cc3da02169c719f216307db5c362b54f2d23b5f8524413608200307925d82677a34d2a525035bf2b93d5de34027ab6ac01900baa7588ed557b143ab6a443b26abe33530992062751b9edfa92ad8e5228970cca9835a7d763e78a40d296026196e6e41a38d80150822c9345c1e830768a448ed7f153bb6e48799b905865b26abe3353ad8e5228970cca9835a7d740150a4c8a3d04591707a0c1d8b62e738dcc6132e24a79c82430041c6562f9402c8a005423d188238184be59220ec5c1ea2ae2d1454585b1b98b92d709782282c8751c4eccfd49002a11e8c411c0c25f2c910762e0f42c8a1d9281b1b8993d54c0e4bae7b3818cd59262089958f1286c02ca6743bf52400ad5426d2282309125c260f47613,
  0x1ae2b102582917f161bce2002af7da2171c83cc9b6e4ed9f12d511cb02f16ad747575e24d5794d70c189c685b19a9d2069471b00295389345a00ac1daf4b321ab802b94a93a28ba3b0f164b8ac0d8700aaf8486cb0ba3b1401c26d5954b22f3a1355e535c52068ab6051c6c00ae52a4f2045174761e2c9d84c595dc2438055706c379c56da9ea6c42ad85e7429ae290346dcaaa401abd65eebd55b028e3600572952790228ba551d878b26c9db95982040055971d41b8cdab342ad800f56d228ba55290ecd8765dc244dac5706cd2cf40ba15b039d235eae35006905b451c185e742ca0ca6b8a40d28e36005729527903dd543b5eb68e8e4910bdbd8992b6d5ec2686fced7330040bac393ec699b68b0b63353a40d296bd4ec0a8833a0a647c0b2f940824d219f82c040adb9f34131b1916ed880b1f9cc89d3a034571cb512ef830aa0abca8cd2373184cb832571a9e92a8b7da468694aebc62ac832a1a8e36004e1ca3b5e181edbd0e98a9c35a6b0d56c02e5ccef862aae52a8b4ec0a8833a0a647c0b20936869400572a14b803e0c4421d85d7a1645a0512531b0242c04199f02a4c1f6a84cbd6dca89aa9a90057c1eabd66435760c58f2dc932f17b118b0b63348802ee242c88d350eee1a9eabaf18ab20ca860c95e132e8dcc4013882b9476bc308680b4cdb074b34b5ca156c1f2d15357471b002b9208c394983b132f51b3b67a082a68d6205d0f52f94cb25941802b94a9021076260e9679062b7ccf2ceb51af622009c49a2f1489c2178ed7e72d141644e150eee890b2234d004e2290882c0176ed451f9f9cc2102d1253209342dc5300402a5582da4bbc1700906a7a7da44014c8b45200e471178903e1dade9b04154405909ca44ede6364cd0630796cde78e2123ad46ffa3b865e009c49a2f14720c676e612cd062e99b4de790014bad46ffa3c5ac2be0f40e92c189ccf2c009c49a36bc5acaaa4016d6e2af593cb7001275d0b84e761747c8b21ab8acd91d3849b86300409b2e756a0b4ecc20f9e5b2c58db1df8de4fb4042960c26d40cf7ea4dee460626336d38812548ba8417f8cacce074beafe386b16f47414568800aa0d1aed11214dcf78f5764011238bce85941a5516d747115394d6180274da66a28d85d290ecd80f2baf4b6bcac0de7c32adba67ae60057274832c2346131a5ccf2d00922f55127abb06264ab9480e71a169b0dd19a99355e84c8d2068532cd2ebc1cbad42feae0d86f38ad84345fcbb52275429ae51234eab601711a175aced7456079657d5a1bc485911a0a1dd7597a45674f8142302eea483f524d947a45125b420dcf60d1e23de4fb1f3de3d5d9033040cb854e6a32f701e8287f6fc38010d8651c6c008b2cc7a0098c685ae41246690e1964039704b338cac8929802711689bf02eb50817d8861e2d386b4d9938302e597546bd08c2d286888e5d26a701a44605b1b5a9b670ef9fc791b39a8c38010d863651f121645674ea480347911a0be050fd493ec7d3b5d1581e595f5686f597a2302e9144a3de55d9033040cb8516d09471b0022cb32e0f42c8d0817d8261e2ab3394d3086b22853714d71481a52ea8e598bde3d3b5d1581e595f5686f59,
  0x173155673c194fda26c091a54a4a0694d704d57a15d44f328acde782e8bce8c32dacd20eb9e834851d381adf6f125848060f218448ed7474ed74560796d7f5cd9ce00a5941802923b1386b543f2609b5614d793552e2122f83ce197af623162c36e555200d5eb321abb062c796e4983551af155734a0297d1ae55e575e3471b002703b0286d56c056c20b8105da90c29e242dc7e5861e5d5f75139c1ee608e0b83a628fab29c35260369b3225aa1c0245e07a034871cc17f128c0b45e74aebc62ac832a19cabc2fa349eb02aae63754a8d7a94053cb71831690d5e4c1a004e22c3b2c300b8105506cc23856c21763122a5800c2571787e3b2c3f12c186307d26f762c6d319f6864892a44aa2c8a964ec0a8833a0a66869400309763f1d8c43ec36a31636747231df8d010b793e960c33dfa937ba6d4098cf918183e5bb4e2049522ea10ac0daad80454e17034afbabdcc01d315386b4d993804901a438e611816c5c629545d0d295d78c55906543395785f46955731baa546bd4a0280271261d868ba26d4b0ec4798226d40937b91818fce62633e454b224a63e5b85b8a494f180202f3a3ed23434a17d1b05b4c0690152aabeeaf730155735d78874c54e1ad3664e01238e611816c5c6315641950d1baa3957951af5280a009c498b83b0d0b6366c8b8c64e058cd4e90348ab20ca8672af28e360052a703b02e65041576b3096a542ad8d1ac2a6ac4e1a4097d5a0590d5cb283aebc49aaf29ae29f5da40d28e360052a71271d81448e19938f5f4c1ad458a600817580aa0d85498af848fb54ba3b0bce8e55e17d1a796e36e555200d5eb200a74e24eac1d89c342470cc9c7afa66e6a2630f0142a4c0d9607daa280384dab2a965021a0e972baf172af0be8d26abca6b8a40d0f2dc90d5db72aa9006af59a38d8014a9c49d5a3b02b8d04157a5a90ab60f96800ad40154b209199f06e811f70514592e040c2c5a80d43e5aa6984a80e0d62ca2b41a9eabaf18ab20ca8672af0be8d29ae29f5da40d092a45d421ef06510694303a38d8014a9c49d5a811d86812333e0dd023ee0a28d85c0836cd061628800d501a925482533d34c2ba8406b16ac2fbd1d0800abdf6885c720f3254d5bb67c27384705d1fab4855b24179381a6db948e284b542f16a353d16506d747575e315641950ce55e17d1a4d5794d714faed2069471b00295389346c766c0aa171c83ccbb67d1c1747ead2156c905e4e069b6e5238a12d50bc5ac685b1718c9d8e812f94d704d57d20694b46c6691005dab582474e96506d747575e315641950ce55e51c6c009c17c768d5493356be0f09d1b21abb062d2618af6231616c6ea8555cd75e315641950ce55e11d3b19a440177471b00297382f8ed1a2a82aee0f2d84e05c42470cca9835a8d7a3754a52f62ac832a19cabca7b1001388017c76bb5ec5c632763a04be535c520685941d75e315641950ce55e11d3aad60d1c6c00a54e2005f1daf732820abb5984b52a156c68d6153562746c86ae4d5794d71481a51c6c00ae52a4e80230ed8e0c22a5892a41f6a97476179d0f2dc6dcaaa401abd640127230ec4e8dce0680af7da07cb41d2fa0d1a54073d1d13b729456800,
  0x14e3976d4d61aee12ae0daad80adb507f18510a215d55b1ca45ecb34803484eb9ebd63aca10336415cd9ce00ac189c685b19a9d20694b25d1c6c008b1747c3b0b91a54da11b7e46dd9133f50d0ddd16049cd2224a64126c4e7216d83a04b17a3b9dbafe149e82903a61fdc332184c630be364beb55200c079357acb062d2634c8cc4bb84ab836e5db2b4bd4d61aad80454e170b32123366533e194f5cc820aa0568fb48c458c620899d96654356c72917b2cd200d213ae7a4d57c66a6ed1114d71481a52c96d747215d41123ced74560796d7f5cd9ce00a5941d1c6c00288f87614e210816412685b61178892d50bc0f3ed2311631882267659950cad2f56c72917b2cd200d213976d4d61970b319a9c0792c18b498d2eb9ec8cc52123366533e194f5cc820aa05684d57bb444535c520694b25b5d1c85750448f3b5d1581e5b5fd7367380296507471b0017c511f0ecd9c42102c824d0b6c22f6880f2496ab60aaa382e276d63f565fc54eedb920bdf69188b18c41133b2cca86783ecd41236b44d2b15697ab63948bd9669006909d73d72eda9ac32e16633539198a42466cca67c329eb99041540ad09aaf76888a6b8a40d2964b6ba390aea0891e76ba2b03cb6bfae6ce70052ca0e8e3600498a23e1d9a45f276c495b6df919d826cf909d5ae009136d74783187983135fe1e342d8bcbdc0247195a134f0b25e29c124a8538194dbf932f768085241869c712efc6307d8ad567c84ec136d70cf26f99d6e4f5915116ac018f0baa7588ed557b143ab692a8b6196d669075cf41a4276888a6b86ba390aea0891e76ba2b03cb6bfae6ce70052ca0dcbb6a6b0cb8598cd4e9034a592e8e360048e403e1d98b40db2c1e4de2a32c76ab22301381a4b2c8448ed7474ed74560796d7f5cd9ce00a59419355f481a52c97471b002405c1f0ecb21030b14be50a80d42db0a6cca2f2f70169cb318d17203c97da45d73d88b18c41133b2e700532a1a9f5d60aa89c0d26abe9034a38d8014a91170943b30456486b5f5a17b118b0b63353a40d28e360052a451a75128b9b08bd1c2e567f0a5c42481d25cb317da45d73d88b18c41133b2e700532a18011b80380765abdbf68751628649d1416180204205c4e725f281049ae81285b6117a3b9e6afe14c079303a4b9662c18b468d72617c8f40db2c1e4de2a22c96ad1e1747556bd543ed233720acd200d213ae7b11631882267659950ced1114d71481a52c96d747215d41123ced74560796d7f5cd9ce00a5941d1c6c0090170963e1d965424842a7032aec4ae61e9b7f265eed010a4830d38e25df8c60fb15aadf349d826240333e42756b884d09545b0cb6b3483ae7a0d214e00a006d9e0b83b2c4718c1f690858ad567c84ec136d680eada3c9be446b151164b565eaa23d8325035e0fb26a98d41236b467c329eb99041540ad0d2b176888a06429bd5a2fe2e92d3402a8d7a375427ac022476ba390aea6196eb63948bd9669006909d73d9dae8ac0f2dafcb2837ac75942066c82b9b39c014014b1f0ec960b21a60824d240302c66a6b0c8a9c0a93df69188b18c41133b2cca8623a81340259a401a4275cf670050052cba3e1d92d68800a9401c83,
  0x18dd52a35e1b8628a3133889fa2c0682878050052e3ce12a1384c324a8f00a00a28c5243c02801fa2c478f00a006c8ad183c028012e2a448f00a00488950e3c02800ce22420f00a002d868f63c028006e183a8f00a0018850903c0280026111e0f00a00068281439158ec0a001e0145b1797c6690e0124005303a33965cff9ac2054e612c15dce99ca182d12d238cac89299049a163346ea94a0c535865c0d41f3a9d8122d0344198d813414c9152c333e054983e0a4458c917b18822b34857366eb9e99d960d214e00b434a3ed2265430d4f4001d815f6f1a01a86320191a54a4a0c3b444535c520681123b5d1c85754ed74560796d7f5cd9ce00a5941d1c6c00a50ec306f15194f0188ed56442c2703422476ba3a76ba2b03cb6bfae6ce70052ca0c9aafa40d28e3600528943b0c0b227398ad3dd025840a9cf3582cb1fc297016a074980f26345c75cf60f9d45a046c09199f07c141a9e9f69188b18c41133b2e700532a1982aa270349aafa40d28e360052a444a1d8b059139cc569ee812c2054e79ac1658fe14b80b501e4c0e92c18b468d72617c8c3079378a88b25ab4785d1d55af5501123bae7b07cea2d0236048ccf83e0a0d4f4fb48c458c620899d9738029950c00903b0963b1906536fe4cbdda02149061a71c4bbf18c1f62b559f213b04db5a03ab692a8b6196d669075cf41a429c0153b02a20ce82991f05286940048cf03b0c2cca80e36048a231001a8d0521d8c4246d599a54a54071281a535c1355f481a52cc851189adf6f1a013d5b200d35d1c857556c72917b2cd200d213ae7b3b5d1581e5b5f96506f58eb2840cd90573673802d1c6c002e0ec34329eb9a7ed141054d81240ad0d2b142baa76ba2b03cb6bfae6ce70052ca0c006a288ec635ea83d694342908a921a761144c07159bcf038149c63c2e8ed5644310891dae8e42baab63948bd9669006909d73d9dae8ac0f2dafcb2837ac75942066c82b9b39c0168e3600480b83b0d681b6580048cf05c1d8e25f16d8380b501e4b062d1a35c985f25ab4785d1d55af5504a233ed2311631882267659950ce52b86008172817820611c2ec62c32dacd20eb9e8348538029152c15260f8280091480b83b188b633308ba4dc4248fab17ea970cc8980da619aa35e8dd509eb0a5181f69188b18c41133b2cca864605d1e88ad8e522f6ae6cdca570c0102e502f040c2385d8c5865b59a41d73d0690a700522a582a4c1f05001222e12876462c9748d210a0007c3b0a6c02e468bcbdc05a80f2582aa8d1709c0d259a5cbb6a6b0df69175cf622c631044cecb9c014ca8626abe3353a40d2964b9198a4214a38d8005d1f0ec8db00b91a2f2f7016a03c960c5a346b930be4b568f0ba3aab5eaa1f69175cf622c631044cecb9c014ca869198a421472eda9ac38cd4e9034a592e8e3600174963e1d9a42469529adf64a06bc6804f56b5d1d3b5d1581e5b5fd73673802965064d579b566540714428535c520694b25d1c6c00908f87614319e5acda11b183f233137644c58dc8648d0ddc068a9c0cc1854df91a66009b50425e0cfd4500664606416588a3f51536494c380484205b8cac41268d4f5434a30cb64d578549e45,
  0x167ea156c022a70b81030b16a035a7d7663185697a90345f07ab6396196e975460c4d66008d0b69b328bcbdc02472820824d2f941c656a28c52e2aa38d922250682878050046178170401e4f5968bfaac014d1e2a7582eb0e441ca66da9034a58466e416196d660e92d589aac8f0ba3aab34a9494087fd1e2c2da8cd237311e0168e360682a420300461cae25e0200f2217c9c22d17f268040d0500297247f395c4bc590468b0613c0053236d40e987493ccb471b98d4669372093d60555c974709a01064ae67110f00a0d050029727923f9cae25e2c8221540ad10a6e28038a6b22aae4d412a51e4da739dae8ac0f41ba4b2bead0debb20acbd198204605d970a47bc922256c8ae42032d868011872accd04c072fab4372c03eb2f4aeba8aeba4605d09919d1e51ef20d984a6b85910699b6a40d26c27a5ac0daa783d149c0d800a6475892c549aa981d32a4015f07a65a3abd65831693021ff478b0b637312d86922250682a8e3633888011872af094081747cf11daa97587222e5336d481a52c049b044dc82c32dbac78b31d46e63519a484063c02d1c6c0d050024d1872af094082047eac555c93d612435d28b9230397470d17f064af1b98d4668c32dacc743c028341400933a9cabc4d928111c690858c1f67c858ad56d70cec133cb4852718f0ba3b553ab69865b598e862149080c1a0a0049a46d0038859f2169c71b5c36307cf2d2629dc52441702020033a9b45a6a0790da2fe130c934022aae69434a4abe3eac2603496076196d663a93d5c9ead1885026110682a8e360048407b67210a9ac32e040be500b0103216208fc2a468cd4e903430b0a96025762536fe68085a71c910bd8c1f67c864adb629ddbee46d70cec1317174ea6d3cb484c0714910200307925d8265eaa0d2a5159c9865b598ea4f57a38d81a0a188502611004849607a54b860fe22cc696be0f40248c189c685b1797b804933cb1355eeb1e38cac16020642c411fc66a7481a52c04bd540548c9b7f34042cf90b6b86d38e3183ec53b8b8bb2217c95b676099d4da26038ace479690a488100183c92ec131a54ac32dacc7527ab83414310a04c23471b00242e4259083cc189afc851a16c5e5ee01238cac1682c4ecd05773e5d6860b2250034048ccf83e05b94ae8b2a10c9d33cb0dc30fd160024d185e10032163fa187e320497504353e8f00a370c00246d24d1e0823f1fa1ca45d278f00a0091b4934780a91acd12ca4165908c3b8048e32b224a6fd1600265167f3a9c8bf0b916cd12c9c15dcf975a182c89400d012333e0f8168b2a10c9cfd160dc3000994597e400c9085b1b5ac5d47399e8024d1875af078b8a40d0a4aea58c8aab31390cd8120700e3f3f35b34224a770989ead78d02b639598ea4f57a38d8b61a09845b22b488940121761a04ca38b001d4901e0141a0a00499663a1238e66e52bd386a181c535869a011707551af384640d050f00a00a5c79645427098640b21a60824d240302c0422a702a4f23a807e99a00ce8701a28c4009b2e8607016439fd16541902430041a9f42e4d2002c7e9921a62803324032870123a808a9c44d9534022e0ea6e4180d2166008c0b62f2f82cb02a55,
  0x10009800148f804011c0155a48010047c022f9380646020049002076880e4e010048c044e0c010840b0a9488209430324b158cc497c1160c587e029b804012700a668002000fc0415a180801400140534020050c04fe4d00800d101809660000268041659800013700cce9c12710929ac372838b80334a94940d91d609aa98cd22a4015f046002943baeaf5960c59ff4770cbe07377c04e4c3a8b001d4177d8f800b3000c89e0fa5018aa10004796426028007805004596600450f00b210185c100091218b84c2580c054a0303414005926804900682800ea5985c820d050026eb20b0d6a2120053a981219d146200a15002a2e9080c011e8e05050fd16001f4f8098797a11003017c110693c1e00261281a040b82000180a010234a030017a11af5280c00a8849734a03000aa10585280c002783d2e5c081254861e2aea105f60d34c2ac2f86b22800ab94f285371b4e73b5d1581e83749657c3fb65686e8775d7641597a3e050cc102302efb1f32e148f792c80d19a994d704d57d206817042444ad915c84065b0d0dc30fd1651c6c00a50180ce52b984a21802054a48606498284104c9424bd09cdc824d57c66a7481a05c100d0551c6c00a52c80c9824214840b57625730f6fb90ba4f1f931a0073ab682804910bc32160b82001269246178400a28490854e064bbca57625730f4dbf9bee46801ceada910be4e0c4cc010e7fa00cc6409a1a686a7d0b8207805a28c46e18004da4918208241a4b5593d551c173003d1fab2fe2b21018024abc2604a555200b683757ac8026d278c218180d278ec968a91e80f2d96f62536fe680724e1b2ee9d0e126d9a0400657c2492a41299d740c26abe3353a40d1865b9b906b6395e84c78050b82242031b86122250682a8e3600529c8b2301000d6b4504a0aee199fc2e080056a94e45da1cc012ac54803221ed5eb3260e3461eb80eadd44440611d3a494c178204205a1ca45d278fc981402064284d57c66a63c0285c1000a4cd984bc5d180800c0f30554bf8a9381b241792d15230385c1121018f00a009334178862e13039a0910f4f2dc1e0142e08004da4f186d21836236ec89bf236dca9a16467d8ea40122a5aaf591f02e4c162193a8a314b8a80118612f174400c850c6da11b7644796b3183ec58db7e46d0b233ec6bb091152c3e05904fa612890c9c8bb58d0121802415dc333f854a4868739662c1554685a4e06cbe2f238a45e224b541355f19a9d2068c32dcdc835b1cd1462971505c10370c0f00a911283415471b00294bd5904cbcac0dd3586ab60170205fd2abe124952104fa34048dc3000ad529768a300c824633cb59b4236307dbb2262c6dbf236859177095706d9fa855b008a9c2e040c2c55697aa035a6cc9c02472cc6342da7d763353a40d29611ad8e5865b5980247148bc45780871958be50209368a314b8aa8e36488941a0a1e0140017041c04c328e0ba3eac26034aab927ac096a8598022f119080c78050052d7a1138098651c1747ead2417c8c0ed17f26804b31d15573278b13d554a1a3003d49a9afe25180451c6c0d0548406005e05c114a7f1165c30758f2679693b60ead76d08dbb226fc8da1645dc255c1b,
  0x1384700426000000005598023e01]

theorem accepted : checkW ([2 * (3 * 0 + 0 + 1)] :: [2 * (3 * 18 + 1 + 1)] :: cnfC 3 58 E0) fk 9 words = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_27687

open PEqualNP.Outside.L_lib_27687 PEqualNP.Outside.L_lib_27687.Chk in
theorem PEqualNP.Outside.L_lib_27687 :
    ∀ (E : List (ℕ × ℕ)),
  E = [(0, 18), (0, 26), (0, 33), (0, 44), (1, 9), (1, 29), (1, 51), (2, 6), (2, 9), (2, 39), (3, 10), (3, 15), (3, 22), (3, 37), (4, 13), (4, 28), (4, 40), (4, 55), (5, 18), (5, 26), (5, 30), (5, 36), (6, 7), (6, 19), (6, 47), (7, 9), (7, 32), (8, 9), (8, 10), (8, 22), (9, 14), (9, 16), (9, 23), (9, 24), (9, 35), (9, 41), (9, 53), (10, 11), (10, 53), (11, 15), (11, 25), (11, 30), (12, 17), (12, 31), (12, 47), (12, 54), (13, 17), (13, 21), (13, 54), (14, 52), (14, 57), (15, 28), (15, 55), (16, 45), (16, 51), (17, 39), (17, 52), (18, 20), (18, 56), (19, 32), (19, 36), (19, 48), (20, 38), (20, 44), (20, 50), (21, 40), (21, 52), (21, 57), (22, 41), (22, 43), (23, 29), (23, 57), (24, 25), (24, 32), (25, 34), (25, 53), (26, 28), (26, 40), (27, 30), (27, 49), (28, 30), (29, 33), (29, 44), (30, 34), (30, 49), (31, 46), (31, 48), (31, 50), (32, 34), (33, 40), (33, 57), (34, 36), (35, 39), (35, 52), (36, 56), (37, 43), (37, 46), (37, 55), (38, 42), (38, 45), (38, 51), (39, 47), (41, 45), (42, 43), (42, 46), (42, 50), (43, 45), (44, 51), (46, 54), (47, 48), (48, 56), (50, 56), (54, 55)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE
  subst hE
  rintro ⟨col, hcol⟩
  exact checkW_sound _ fk 9 words accepted (col_sat3 58 E0 0 18 (by decide) col hcol)
