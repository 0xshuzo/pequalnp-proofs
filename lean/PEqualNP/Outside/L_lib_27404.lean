import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27404.Chk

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

end PEqualNP.Outside.L_lib_27404.Chk

namespace PEqualNP.Outside.L_lib_27404
open PEqualNP.Outside.L_lib_27404.Chk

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

def E0 : List (ℕ × ℕ) := [(0, 6), (0, 10), (0, 19), (0, 22), (1, 4), (1, 21), (1, 24), (2, 25), (2, 26), (2, 30), (3, 15), (3, 18), (3, 29), (3, 33), (4, 8), (4, 14), (5, 12), (5, 18), (5, 30), (6, 26), (6, 30), (7, 11), (7, 27), (7, 28), (7, 31), (8, 10), (8, 21), (8, 28), (9, 10), (9, 12), (9, 19), (9, 23), (10, 13), (11, 14), (11, 27), (11, 32), (12, 13), (12, 17), (13, 15), (13, 18), (14, 24), (14, 28), (15, 25), (15, 26), (16, 23), (16, 25), (16, 30), (17, 23), (17, 30), (18, 20), (19, 29), (19, 33), (20, 29), (20, 30), (21, 32), (22, 29), (22, 30), (23, 33), (24, 32), (25, 33), (26, 27), (26, 31), (26, 32), (27, 31), (28, 31)]

def fk : List ℕ := [1,  2,  3,  4,  5,  6,  7,  8,  9,  10,  11,  12,  13,  14,  15,  16,  17,  18,  19,  20,  21,  22,  23,  24,  25,  26,  27,  28,  29,  30,  31,  32,  33,  34,  35,  36,  37,  38,  39,  40,  41,  42,  43,  44,  45,  46,  47,  48,  49,  50,  51,  52,  53,  54,  55,  56,  57,  58,  59,  60,  61,  62,  63,  64,  65,  66,  67,  68,  69,  70,  71,  72,  73,  74,  75,  76,  77,  78,  79,  80,  81,  82,  83,  84,  85,  86,  87,  88,  89,  90,  91,  92,  93,  94,  95,  96,  97,  98,  99,  100,  101,  102,  103,  104,  105,  106,  107,  108,  109,  110,  111,  112,  113,  114,  115,  116,  117,  118,  119,  120,  121,  122,  123,  124,  125,  126,  127,  128,  129,  130,  131,  132,  133,  134,  135,  136,  137,  138,  139,  140,  141,  142,  143,  144,  145,  146,  147,  148,  149,  150,  151,  152,  153,  154,  155,  156,  157,  158,  159,  160,  161,  162,  163,  164,  165,  166,  167,  168,  169,  170,  171,  172,  173,  174,  175,  176,  177,  178,  179,  180,  181,  182,  183,  184,  185,  186,  187,  188,  189,  190,  191,  192,  193,  194,  195,  196,  197,  198,  199,  200,  201,  202,  203,  204,  205,  206,  207,  208,  209,  210,  211,  212,  213,  214,  215,  216,  217,  218,  219,  220,  221,  222,  223,  224,  225,  226,  227,  228,  229]

def words : List ℕ := [
  0x1c0a82ff3e0be1fa61bbd6aa56400c0a82df264a41b2c07a7892f6200a84730f161440b2c07478c2f6b498a3166c420be1fa8edc3dcbdd900c6c09ff00c4d924b526a1120056db4255aba1eb7ec7db62356701273994f908b2d540d060053950523b93e5e0f2806100261a52b5d133c00b0a36e685c50260e02ef010d360b2f093196181c048015939a1b4f85721f4e560e360895d183c5336d599e3574c4203eeaac1cc3dc275b5b87ab679e1a480b2c07a1d747892f65a61ba5ef45e5afe4a9e1a3db316cc7e600c1b06e685c380e02e5010b32092e82151a0485721f4e3608356e40e9b81eb75e26ee0d369618959b1d50580e93d081c45596bb3f579d33735b87c220600f1202aa1c480bc5dd5fa4295c113bad684762a01a2e079fd62d64c7e6316ca3dbafe445e500c1b0a56e685c380e02ef1db5c9b3bf8a167c1487ca7bc17fb7b61e7212b9e9892c719841830400520d072451822a063eea00bab06e685438282602ee64a41b2c07a7892f62460b45e5a9e1316cc0e6498d00c7b06e685c380e02e6dfbc1fa41bbfdaa7d7a01a9feda96630e6a3de00c7c0b06e685c380e02e6e0be1fa61bbdd9a5d600c0a89fedea3f6d320835300b359418939a1b4f560e5b9f3775275bae1c9e1aade3a1dabe1fbd6aab672c0759862f62460b45e6498d85c697d2a3de00c7c0b06e685c38300e02e60c4d924b526a1120056db4255aba1eb7ecb95f28068b2d2b2406007db6235605267012400a7399438454eb4fea00b06e683e382602ea1db3c8b5c088167e1487ca7bc100b7b08a7cec147fc07db6b41d7012b3c873578816240587ca7bc12158b61ebbb46c116b922353b95f4c0c28064b8e8b2d2b24500d06005383052640eb4fea00b06e68543e382602eb1db5c9b3bf8a167c1487ca7bc1b61ebb607fb72a067212892c292371980400520d072751e8b9e9420a4fea00b06e6854403e382602eb147dbf7fb7b21d7212b5c971568a16220587ca7bc12158b61ebb602a06892c292304000727420ab9b341776a113a096d933d7b255400b06e684f3e382602ea0109310d3080151e0483711d4d0084351a0a305424054ee62356701273b77e147dbfb21db5c98a16892c040007242a0687ca7bc1275e2158b61eb9e9416e340833e709349218959b1d505596bb3f580e600f12025b9f37755fa4295c113bae1ca01aabe29fd9bc1fbf6bad682e0757852d6185c697d2a3de00c7c0b06e685c4538300e02e6052557215272124a0c71984d8f520d51e84f936c116bb3235900b96e68544038e9093b7a3d784c0c420a4b8e3f8200514e4038e8010b320d3082151e0481701b4c0084331c08e7093b7a3d784c0c420a4b8e3f82500d4126539804007012072473572a062405275e215800b76e544e38282202e665a61b2e07a9e1316c2d61a58800c145e5,
  0x1199ba199375e0f0e0261a5133c00a39c5c10681db5c9b3b98a167613872b752800b0887803646e40e8342ea01a500da3a55596600f9f3a0e025fa111389a1999a9621067ae133f00bb9c645c524e38503696180c2e959b1d50580e360893d081c4579d3373c220aa1cc78d5b87ad68480b2e0747f1afe4316cc01fbddf45882d64a41ba962a7d7bfdac5dd00a1342e1273997144540d160351941540006e5d5218e70d518e53834a0c400a4f7b43783c0955ef39934d926a116db4255aba1eb76ab9cb88168bc9b41db3b93b7d7613872b75283f25028c79bd91cf00cdb06e688c0d518e53834a0c400a4f7b43783c093993559972124d5371b6226a7cec00b7b0908a6e683e3a6a116bb06d938e174e0c8d7f4b790090684c39931aa15ca33c28ee1202275e0f3db61eb9e639324183520d5599bbe5721265aa113871449a1916039fa399a0519415405c8c194b79bd91cf9dd500cdb06e68028c3696180c2e959b1d50580e360893d081c4579d3373c220aa1cc78d5b87ad68480b2e0747f1afe4316cc01fbddf45882d64a41ba962356e40e6b81ebbe5c5ddbfdaa7d7a01aa3a55596600f65aa5fa19a19b73d9f3a99370e8c79bd91cf9dd500cdb06e685c028ce9393200b9786e68544002e6178fb08da66a1162106db467ae00bb906864e500052907277613420a757c3f76007840390232010b32092e82151a0485721f4e0080371c0c2e010d36092e0b3296181a048215959b1d5085721f4e580e360893d081c4579d3373c220aa1cc78d5b87ad68480b2e0747f1afe4316cc01fbddf45882d64a41ba962c5ddbfdaa7d7a01a9f5ba33c26061202295f113eb81eb76a2353356e4c0c400abbb44f938b2d43272b246c1106006bb005298e1776138d7f757c4b793f76387179bd91cf00cdb06e685c0e028c1fbd62c1e100bea9346212735771b624057cec215800b7b08a6e226a34921808e7959b1d5097d285c6580e3208c6205b9f3775c38b5785ae1c440bc5ddad684762a01a2e07abe29fd92d6a3166498aa3d800bda9346262460b2e07498a3166a81b458ba5df2d6ac220bc1fc5ddbfdaa7d7a01aa3719ff0c1e5c7e600b06e685c380e02710109340d330b2f921884151c04979c1f5181701b4c5a0e3208599e357495d183c5ac1cc420abe2c38b5785bc1f440bbfe04789a61ba54d376f420a41773a093d7b4e0c4b8e3f82500d55ef4d926a116db4255aba1eb75e26eaaf69496330072ff32df25395b93e5e0f1002a9d861a5133cc7e6c1e500b0a36e685c380e0271010d33092e84151a0483711d4d34080b359418979c1f515a0e579d337393d081c4aa1cc220ade3c58c5986be1f460bbddf458800c6c0aea548364d052356215270124a0c73994f90006e554c24ef8250ef3eea00b0a36e685c38260e02eadfbc1fa41bbf6ba76500,
  0x1f3c7dec1dba9d8a21aa15c9f3a28060e022b60133fba1eb959220525544e0c4d8f520d5584376f2722420a0232ad74416e79bd215551976e083f764b79110465a78e178d7f91cf9dd500cdb6393520e2bc1faa1cbfe0ad74a61b3401a54d376f420a3f7638093d7b4e0c4b9168e5ba1eb73d0e0265aa1138af6949634d8f41839a19300752e799a02df22ff35c0fc7dec1dba9d861a5133ca220b9c27c147fb772123b7d71445f41761316037bbe75b81546b008194b79bd91cf9dd500cd6e083594180a30939a1b4f560e5986460b97d285c6498ac6f0a8f2c1e45b9fae1cad743431ab6745612c65c3dca5d69e1aa15c28062b240600336d03253e0a4183520d518e4a0c4f7b43783c0939934d53220569b2275e2158b62091cf05293b7d761375b879bd255755997212714416031546b008194b00cda26e208f520d4c0c51e84b914f7b68e53c0965aa39329a1903229937416e26060e02342e295c113ba01a9f202b60133fba1e91cf9dd53b7d761375b879bd5599b9c27c147fb77212714416031546194b7bbeb00800cdb6a26e203594180a30939a1b4f560e5986460b97d285c6498ac6f0a8f2c1e45b9fae1cad743431336d3e0a4183520d518e4a0c4d924f7b43786a113c0969af397f8c178fa76404ab67456110022c65c3dca5d60f3a91cf9dd53b7d761375b879bd5599133f6db4ba1eb9c27c147fb77212714416031546194b7bbeb00800cdb69f6e2000072403642a0689cb295fb81ebb3f1202275b0f3a9e15a308110405297613757c384e65a78e17b7b28daf688c79bd91cf9dd500cdb06e082ea01a356200b6b0a29e7839156f420a36014183356252e79fed5c68c7dec1dba9d8194b79bd3f76384e110465a78e178daf91cfb7b2688c9dd500cdb0a36e081067ae63a9ba1e9819b93e9b3800b69c6411040109340d330b2f921884151c0495d183c5979c1f51c4205a0ec38b5785440b599e4789ac1ca61bab7381701b4ca54d32084963af6930072ff32df200c6c0a8363401e0be1fa61bbde2a54daa1caf69496330072df22ff3c7dec1dba9d8a21aa15c28062b60ba1eb9cb376f88642722420a0232ad74416e3f7600b6b09e783935620d51e85596416e600f342e5fa4a01a9f36a368036489cb295f113eb81ebb505de7538f4c0c4f7b43783c09194b79bd9dd54b91b7b23b8065a78e178daf688c91cf00cdb06e384e3594180a30939a1b4f560e5986460b97d285c6498ac6f0a8f2c1e45b9fae1cad743431ab6745612c65336d3e0a4126040007242a06c3dca5d6275b009f422802360109310d360b2f801596181c0495d183c5939a1b4fc420560ec78d5b87480b4789a61ba962bfe3599eac1caf7585721f4e360800c2aaa444343231072f6b3166be1fa8edc165a5d6bdd9009f2c6565a61b2e07a9e1316c00c1a42c65,
  0x16b923b7a4c31540d53188fceca21c9bb7345741318037dbf77b9174715405194cd0400b6b378665d38331791b18da66c1162106bb365adb81ebb2069914a0c4f9000b68e7c66554c31b57a146eef7fc3255a00bb7c554c20116db1699190174a0c8da64f54621024056bb365ad2359b81ebbc37e147bb521556e1271984d8f00b68e7c726653189168e64a0c55994d8f721252e76fb57a147dc2b81ebb0891814f7b3c093b7d761375bbc821cb4a714416037fc01948154003253976cd0400b6b5785d403f0e556ee72005538f23534c0c4b9168e5255a65a78e178dcdc821cb4a16031540cd0400bb905d4e18085c2806a01a2b249f300600336d03253e0a410ea30805204318275eb60400cd041999a09b385c0f100261a5133c9dd55f41160315436e08194b0f3db60400cda30831ab674561350b2c65c3dca5d6009f32301db5c9b1b88a167413892c772979bdb347160315436e08194b87cab60400cd0520168bc9892cb41d0400b1b803287413777d3a0939934d8f520d55843d78072779bd91cf5197b347160315436e08194b69b287cab60400cd43180f5da361969e1a540da12e5383356e51975f41160315436e08194b00cda2410e0a3f25437802003c09072d3b7d05298a16761387c775b8b01db5c07e1489cb7dc2b81ebb0e416e3433390479bd7bb5b347160315436e08194b00cdb6041999379baa0e026434133f9dd53904113ba01a9f0b3433a32000cdbbb60e3594180a30939a1b4f560e5986460b97d285c6498ac6f0a8f2c1e45b9fae1cab6745612c65ad74009f350b1eb9c2bb607c142a067fc02923b41d0400b1b803287413777d3a093d780727420a3f6d3231ab6745612c65c3dca5d6275b9e1a4133a12e79bd7bb5b347160315436e08194b3904a32000cdb63433b8b01d7413b5c077297e1404207dc2b81ebb3465aa9a1999a05c0f61a52b5d79bd9dd57bb55f41b347160315436e08194b390400cdb6a320093d7b3b804e0c8e174d538daf4b91220568e5255a91cf21556e0800cdbb6438340c4d534b91220568e5255aba1eb9202b5d65aaa21a9a199fa399a05c0f61964f7b540d3c0953833b77052691cf9dd5215551975f41160315436e08194b390400cdb6a041331687c78b2db01d0600b5c003227e14260689cb7dc2295f7bb5b347160315436e08194b00cdb92a04201687c78b2db01d0600b5c003227e14260689cb7dc2295fb81e2b5dbb5aa21a24059fa323535c0f4c0c61964f90540d5383400a432fa12e3520110465a705298e1776138d7f757c4b793f7679bd91cf9dd5215551977bb55f41b347160315436e08194b00cdb6390401c7dec1dba9d8a21a9f3a0e02133fba1eb959220525544e0c4d8f520d5584376f21555197a12e00b66f4a4334102fe0be1fa61bbde2a54daa1caf69496330072df22f,
  0x179ba1948b41db1671543b3bf6eef8fb07c2061964f9043844d536a11540d22056991518e39792152255a67ae6db4cd0400bbb6524b08bcca217613c9cd797e8c173c0991663b77400a3f65052c883575b8cd0400b6b18e6866504e4c4238674c89cb7dc22359b81ebbe569914a0c295c4d8fa01a520da3a55596600f5f41160315495d0e1948c821b41d65a7cbbcb3b93b7d8e65761351829f30336db1673e0a43789181797e4f7bcd0400b674403d040e1273996f55540d2005538f23534c0c71b64b917c1468e57fc3255aba1eb9cb881665a78b2d8e6506000529761387c77bbe75b80325518200b6b190784e3f670c4d924b796a1138096db13d810091684e3a66178dcd9181c8213c09cbbc3b7d7613792a060039760325cd04008e743f046521c9cdcbd48c179a198f809dab91a83a09663339765c0f3e0a61964384540d5144cd0400b698725e52403c146203174419427012600f6f975d9400725e51144403174419427012600f6f975d94500d5584420a416e342e5fa4a01aa35d2a063f252722009e7252281403612ea01a356ea35d400a2a063f2527220200072d8a1687c7b01db55105297613797e437800b6b29e9c887c74523d281410516e40e8342e500d3915a01a5599a36872125de7b1be6fb571447a1416037fc019484f7b797e00b6b59e9c7c523d141051c0b41d7e14b1c77bb586166e128b2d73570600240505292152032576134a0c3e0a797e4f7b43783c09394c71984d8f418300b6b29e887c74533a28224cbeb01d7a14b5ba7fb77832721203226f4b260625542b5d4e0ca24c4b7941834d8f719800b6b29e7c5339284c21c9bbcb4a7413160379ba1948b41db1c78616892c77290400032226068bcc2b60ba1eb9c27c4eb334520d55843d780727420a3f33295c416e342ea01a15405194cd0400b6a29e665d4f1379ba75bbb41dc821b1becb4a7a1416037fb7194572188f80777d3a09394c4d8f7198b334cd0400b6a29e7c66533c144ebab41d7815b1be7a147fb772126f4b25544e0c4b7900b6b2a29e7c704c394c1ebbc3b9597e1422057bb5215500b67c6f244b0523592554b81e4e0cbbc34b797e1438097bb521553b806e128e18734518037dbf17474d8f719800b6b366533c143418520d7345553118037dbf1747b21db1358f804d7a3a09b5ba3d7e7833892c04000734397603251540519400b6665d403f3318520d73b755317e147dc2b81ebbcc8a1687c77bbe00b6b18e8866504c35b8b01d7413b333b50e3976772904000734032500b678665d403f335322054c0c21554b916e1268e571b665a773457c148e1718087fc3255a8dcd91814f7bba1ec8213c09b9cbcbbc3b7d8816761387c77bbe75b8b01db333b50e8b2d792a3976cd0400b6665d403f07341ebbb4b9ad6c11641069af63a68c1791813c09,
  0x1a8661069b263ac00b78c644c3c523db64f0e0267ab1339113ba01a9fa300a29d5d50e969af397f8c1791a8661065adb81ebb3f120263a90f3798199da2416e600f342e5fa4113bb74da01a6f209f509bd48fce77bc174aca21c9525584a301376fcd0400b05c434d0d538f51974c936e6a91a8661069b263acb61eb9cb88643f25380902003b7d052965aa76139a198bc979ba9da2b41d600fb3475f411652bb0799d375bb07273d78558400c9b05c4352a764108e4d63acb61eb93e10020f3a67ab13399e1a9c1977b9a1a49ba1b21d5e0fb548614218036f205584a301376f154999d3bb0700c9b05c4316527740e93a0969af397f8c1791a8661063a998199d39120265ad113eb81eb74d6f209bd48fce77bc174a3d7855840f3abb1c00cbb09f5c4350178d7f916638093b7a4c0c4b8e4f54500d240553982356701273b77e147dbfb21db51f87ca7bc169b2215807273d78558400b7b08e766e434d0f5f956142520d180351971543006f5c54162000052c0328881674138bc979ba00b58676061f1377bc79baca21b41dc907b11bb3c88816872b7528020005239b38280610028bcc7fc32b60133f0f3a275b5da307275584cd0400bb9f431c21c9d3cb4a981916039da21942600f5f1571b67c147bbe1546cd0400b19a7e5c541b126f977345500d18035395174100705f541415199da29b38600f10025da30f3a9e1aa301a15c2806376f2722420a0232418352155f41160319483f76b41d3809b3b93b7d7613795055903d7b4e20133f2b60154975bb99d300c9bbb007e0be1fa61bbde2a54daa1caf694963ad74300734012df22ff3c7dec1dba9d800a33601aa64109a1963ac9da2b615600f6f975d94500d133f67ae99d338093b7d5f4116031948b41db3b97613795055903d7b4e2075bb154900c9bbb05215e0be1fa61bbde2a54daa1caf694963ad74300734012df22ff3c7dec1dba9d8a21a9f5b376f2606a1a4420a412629235e443f820400500d032b533473458616b7ec180389c87dbf1747b21db5ba072a2b6067ae8bcc00bbb079543c1450345208b7ec7dbfb21db5ba7813777d3a663d8190178fb06a1169914a0c4d2067ae6db48bcc154975bb8dcd00c9bbb04e20e0be1fa61bbde2a54daa1caf694963ad74300734012df22ff3c7dec1dba9d8a21aa1a4376f9f5b5e62420a2606412629230400032b73458616180389c81747b21db5ba3d7e072a78153f763820b7586f552005538f3b7a2353133f255a2b608bcc154999d300c9bbb04e4d20020f3a11389e159a19a3a59da2600f5f415de716031948b41db3b97613154975bb99d300c9b6b0786e52391215a2600f9c505f415de716031948b41d65a7b3b98e1776139181797e3c09154975bb8dcd00c9bbb06e524e3a38207d76133a6675bb9008c8215c0fcb4a5f411603,
  0x1826f20500d3b7a538f430100b89a8e765c544d160e18c8b21d8816b11b8bcc7fc3ba1eb7b268116db1b5ba901778138d18872b752827223b7a6b923f82500d538f00b89a8e766e5c544d0318c9b41d8a16b1be872b7a14023689cb7dc2295fb81ebb3f12020f3a9e1ab758a12e2005356e7fb72557400ab34772443f821603500d154955961942c821600fcbd45fa111389a1c2353538f4301cd0400a29c5c4d1c1db3bfb5487cec1803b61e1543b95f8b2d6e7128360600b1b803287413bbb4797e6c113c0969af397f8c1791270526400a3f6d32309e1aa1a45e0f739961964f90541c8fce77bc174aca21c9d363a90f3798193b7a6b924301cd0400a29c9a5c4d1cc8b21d8816b1be872b7a1402007db6b5ba072a8bcc7fc370127813ba1e6f55b9ad757cb7b22005641038096866250b67a83d8123533b7a00917672624e4d0427c88816b21d872bb11b02008bcc7fc3b5ba072aba1e7813b7b2b9ad757c6811641038096db167a83d8190178d18275b9e1aa12e356e0526400a3f826f20500d3b7a538f6b92430100a29a8e76625c544d161cebb1b803287413797e3c0969af397f008d766e543e3a26181eb9adb7b26410686667a84f54bb5a0091623a250b1791b18d7f6c1138096b923b7a4c275d018f1c69b2b60b3d78004301199d5099a0a301376f9b18005d43010c4f544b8e2405500d2356539570125e0f6f2055842158b60b614273451803174aca21c9271546b04ccd04005c4c4327544e0c24054b8e2356500d701553954d925e0f6a115d5061a26db19c19901799d38dcd5584a301376f1546b04c215869b2b60b9b188f1c00c943271999d39dabc8216610cbce65a763acb60b9b18cd04008f431c447357500d2405538f23534c528dcdc821cbd465aa5fa13d7855841546b04c2158b60bcd04009b43187938094a2f3b806e128e187198520d5144674b5fa19a19994d9d391202350b0f3a9e2773b77e147dc2113eb81e3d78558415467bbeb04cbb1c00b6430b7740e93a0969af397f8c176f208fce174a91a8ca216610c9d363a93d78558465adb81ebb1c5da39e27cd0400b699434d4aca211620c9d35da098199b4b9dab6e12664e7198520d51445fa4a01a3d785584a301376f154673b77e147dc2b81ebb1c7bbeb04ccd0400b69e43272226060200295c052ca01a88169f1c8bcc2b600727a301376f87c7b04c00bb431c4b25546e124e0c71984d8f520d514473b74b797e1438097dc23b80b81e8e17bbae91a83d78558415467bbeb04c5fa18dcdc821cbd4cd0400b69b67434b126f4b7345255418034e0c17474b79b24c38093b808e1789cb7dc2235991a8b81e664fb752bb078dcd75bbc821cbd465aa9a199d50295c71984d8fa01a520d9fa399a0519415405c4d3d785584a301376fcd0400b0434c093b8039938e1791,
  0x182500d539870126f20ca21c91f4d1855274301cd04009c7238021f1db334b13567a890178f80892c522f51443a0904005fa1b5ba3d7e072a9a19781399d38dcd75bb15494d18774cb71f00c99c7238021faa9a19645299d38dcdc821cb203d7e7813754e6e127198520d51823e0a41260400b51f074d87ca4d185527774ccd04430100b79c72021fa098195c209bd4174a00cb9c6f5420a098195c209bd41747ca21b21dc9bbb1b8cd0400b49c756f544e4314036e12174a194871b6ca21b41d7cecb3c8c9bbb1b8881674138b2d792a87cacd0400b77672074d1aa15ca33c28061202275e0f3db60e9f303c09336d39323e0a4183520d51445fa111389a1999d375bb1549792a2b24c8210600cbbc3b7d052955274301cd04009c7772024c00032505293e0a07247613416e2a06797e342e295c3c52a01a8dcd75bba33cc8211202cbd465aa11389a199fa399a05c4c87ca275e0f3db627699139794a0c61964f904d184301cd04009c7255270319481543b41d6e71b3c8b1b8881674138b2d792a06000523284b034277bcca21c9d39819a1a49ba117415e0fcd04009c8668605c38260e4c5da21a2a069f36430100a02826024b093d7e3b777813400a75283f2543010076380342199ba199d35e0fc8215d27cbbc7613797e3c093b77400a75283f250242619639794a0c4f904d18cd04430100b69c7255271a9f36a368295f113eb81ebb08a1a453955e0f5d4261964a0c4f904d18430100b69c72550242a8663390173e0a8f8041833a09522f3d7e781377278dcd75bbc821cbd45fa19a1999a0154039794a0c4d184301cd0400b69c725d4e02425189cb7dc2295fb81e5383bbe5400e91663c09b3b93b7d0529397969914a0c4d1815409fa3113865aa75bbc821cbd49a1999a0cd0400b69c775d4e27b57a146ee77fc01948b41db1c786168b2d0600b3b905297613792f036189cb7dc2295fb81eb727bb1c75bbc821cbd45fa1113873999a19540d9fa399a0519415405c18538f3b7a2353cd04009c4d1826406204003d7e072a00b69879725e5214022f7e78133c097729397604003e0a0724416e03612a06342e295ca01aa33c1202275e0f3d430100b79e7472523a141027b670127c146f557bbe2005b0077fc3255a00c9bb72221c13797e75283c09022f397f8c179127054273994f9054188fce77bcca21c9d363a90f3798191741b93e9b385e0f106861a52b5da21c3b7acd04009c5c4d181375b8792ab02f060000b88e7672625c4e4d160e04022faf8c17681191816db43c09ba1e3976b75e3e0a2606412629233b7a6b92430100b88e4d2a05421db3bfb5487cec1803b61e1543bbb46e716c1169af397f8b2d8c17060091276b9200b8b08e7672625c4e4d160e04022f178daf918168713c09b1b8397c7413792a060003180526400a3f,
  0x155298bcc7fc3872b5383400a3f25b5ba781377207528611f430100bb031a1aa35d9f3a2a060e02295f113e2722a12e356e400a3f251319430100b90306147bbe7db6b01d7012b3c86f55881620058bcc7fc3255a872bb5ba78137528739923534c0c4f904b793842772000bb55032953221c4c0c73994f90541571b67c147bbe4b08b0077fc3ba1eb724b95f28062b5da21a9f201549c821cbbc27225383a12e356e400a3f25cd044301007703200f5d945f15500d611f0070545214150f5d945f15500d7156559022054e66250b90178fa7641069b263ac21583b77538315498dcd611f671800c9b74124157156559022054e66250b90178fa7641069b263ac2158b620b01db54818031741b93e9b385e0f10025da30f3a3b775383b3b915498dcdc821cbbc6718611f1319cd04009f774120904e0c4d53541b4b08221c7fc3ba1e7345180317415e0f1549611f00c9b8b6b19a5c5220ab9c18006718a29c1800611f399c180013191db5c9b1be8a167a1489cb7dc2b81eb7523d7bbb3f4e0c12024b8e0f3a500d9e345383400a872b3f25022465aa1138b3479a19160399d38dcd1549c821cb207fb755991945721f4d184301cd04009c180a41833f6d520d3230518e9e1a4a0ca15ca33c4f7b280612023c52275e0f3db6322b24060005297613792f4d185599721f75bb8dcd113865aa9a1999d3c821cb204301cd04009c02241ebb3fb95f120228360f3a9e34400e75bb11389a1999d3c821cb20792f4301cd0400b69c0232093d0e393205293b7d761300b6787440020e685d94a21a500da12e5383356e5599721f11389a1999d3c821cb20cd04009e9c41341ebbccb9c28a167c1487c77bbe892cb01db7520400b5ba3d7e072a4d187fb78dcdb347160315491945721f65aa9a1999d3c821cb20cd04009c79022fa5a21a600fa13b5f951002520d9f30133f5182336dba1e3e0ab9ad417764103a0967a83d7b90174e0cb7b28daf4b916871397c03287413792763a90f37b1465d40981914036f209bd48fce77bc174a4d1819455599721f430100cb9c203f1202ba1e113bb9ada01a6410a3a567a8600f90175f958daf520d6871518239763e0a9f364126292304000327b7c17a1489c87dbfb21db5ba072a55997fb7430100b08e7976736e625c0e271065ad67a8b81e9017bbcc8d7f8a163842872b00b68e8876620327ba7813b42f77bcca21c9277528021fcd04009c721fa19a195e4499d31549500d5383400a3f25021f5527430100c99c7227c8b21d8816b11b8bcc7fc3ba1eb9ad641063a967a8981990179bd48fce872b5d94b75820052554235670126f978d7f38093d7b4e0c4b8e500d538355274d183b77400a3f25021f430100cbb49c722f00072a05267813400a757c3f76381f774c4301009c72021f093d7b3b774e0c400a4b8e3f,
  0x135b7028904b003671851018f004d050000803a00008f007a3a00004d050939053d00003a007e7800003d00823e01005101763e010039050e750b0305b70241000078000a43014100003e0126040000410000030507060004002d8a0600070616870f8904008a06cbb8040089041eb702bb0400b804c37e0400bb04147b0d7d04007e0453221c4c0c73994f90c8214b085415cb065383400e792a0600052c88168bccba1eb9c271b6cd04b70215070305750b870f007d04c7b00300870fbeb003007b0db8b00300750b46b0030015071eb9c2bb087c314a0c4d0b8fceca21c9074f90540d53955e0f5d3351823e0a4103b7026718cd04611f430100b0031ebbb4b9ad6c11641069af63a68c1791813c096b923b7a39763e0a41038fceca21c907b7026718cd04430100b04d0b318f804d7a3a097dc23d7eb81e780ebb0775bb3976540d53955e0f5d3351823e0a4103b702671803054301611f00c9b007e75c0f6fb55f417a1416037fc01948b41d7dc2b3b9b81e7613bb0775bb1549c821cb06792a060053830526611fb702cd04030500b04103924c0c6a114b086db4ba1eb9ad641069af63a68c1791814f7b3c09397c74138fce77bc3b775383792a06000526b7026718030500cb4106716f435d401403174a1948ca21b41dc9bbb1b8397c7406b3c888168b2d06000523284ba13b100287ca69b2275e0f3d0305cd04131900b70221c924cbbc400a76133f658fa7641063ac792a06000523284ba13b10020f3d275ecd04430103051319671800b7740646b027721214156f975d947156500d22055590250b4e6690178fa7641069b263ac21580f3db61ebb1ab9068d7f38427813772053833b77400a75283f2567184301000305a19a1b5e0fb01d5d94b3c8500d8816]

theorem accepted : checkW (cnfC 3 34 E0) fk 8 words = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_27404

open PEqualNP.Outside.L_lib_27404 PEqualNP.Outside.L_lib_27404.Chk in
theorem PEqualNP.Outside.L_lib_27404 :
    ∀ (E : List (ℕ × ℕ)),
  E = [(0, 6), (0, 10), (0, 19), (0, 22), (1, 4), (1, 21), (1, 24), (2, 25), (2, 26), (2, 30), (3, 15), (3, 18), (3, 29), (3, 33), (4, 8), (4, 14), (5, 12), (5, 18), (5, 30), (6, 26), (6, 30), (7, 11), (7, 27), (7, 28), (7, 31), (8, 10), (8, 21), (8, 28), (9, 10), (9, 12), (9, 19), (9, 23), (10, 13), (11, 14), (11, 27), (11, 32), (12, 13), (12, 17), (13, 15), (13, 18), (14, 24), (14, 28), (15, 25), (15, 26), (16, 23), (16, 25), (16, 30), (17, 23), (17, 30), (18, 20), (19, 29), (19, 33), (20, 29), (20, 30), (21, 32), (22, 29), (22, 30), (23, 33), (24, 32), (25, 33), (26, 27), (26, 31), (26, 32), (27, 31), (28, 31)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE
  subst hE
  rintro ⟨col, hcol⟩
  exact checkW_sound _ fk 8 words accepted (col_sat 3 34 (by decide) E0 col hcol)
