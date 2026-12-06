import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27667.Chk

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

end PEqualNP.Outside.L_lib_27667.Chk

namespace PEqualNP.Outside.L_lib_27667
open PEqualNP.Outside.L_lib_27667.Chk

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

def E0 : List (ℕ × ℕ) := [(0, 20), (0, 37), (0, 45), (1, 2), (1, 11), (1, 35), (1, 43), (1, 52), (2, 20), (2, 41), (3, 31), (3, 38), (3, 42), (3, 50), (4, 20), (4, 46), (4, 48), (5, 12), (5, 25), (5, 50), (6, 32), (6, 39), (6, 51), (6, 55), (7, 10), (7, 20), (7, 41), (8, 9), (8, 19), (8, 26), (8, 42), (9, 20), (9, 24), (10, 26), (10, 38), (10, 52), (11, 20), (11, 37), (12, 13), (12, 15), (12, 16), (12, 42), (13, 19), (13, 21), (13, 39), (13, 47), (14, 17), (14, 27), (14, 30), (14, 34), (15, 16), (15, 25), (16, 38), (16, 50), (17, 42), (17, 44), (17, 52), (18, 35), (18, 44), (18, 46), (18, 52), (19, 24), (19, 27), (20, 22), (20, 26), (20, 29), (20, 30), (20, 32), (20, 34), (20, 36), (20, 40), (20, 55), (21, 27), (21, 29), (21, 34), (22, 45), (22, 47), (23, 37), (23, 45), (23, 51), (23, 53), (24, 32), (24, 39), (25, 31), (27, 42), (28, 43), (28, 52), (29, 32), (29, 47), (30, 44), (31, 42), (33, 35), (33, 43), (33, 46), (33, 48), (35, 41), (36, 44), (36, 46), (37, 43), (38, 50), (39, 54), (40, 48), (40, 49), (41, 52), (43, 53), (45, 54), (47, 54), (48, 53), (49, 51), (49, 53), (49, 55), (51, 54)]

def fk : List ℕ := [1,  2,  3,  4,  5,  6,  7,  8,  9,  10,  11,  12,  13,  14,  15,  16,  17,  18,  19,  20,  21,  22,  23,  24,  25,  26,  27,  28,  0,  29,  30,  31,  32,  33,  34,  35,  36,  37,  38,  39,  40,  41,  42,  43,  44,  45,  46,  47,  48,  49,  50,  51,  52,  53,  54,  55,  56,  57,  58,  59,  60,  61,  62,  63,  64,  65,  66,  67,  68,  69,  70,  71,  72,  73,  74,  75,  76,  77,  78,  79,  80,  81,  82,  83,  84,  85,  86,  87,  88,  89,  90,  91,  92,  93,  94,  95,  96,  97,  98,  99,  100,  101,  102,  103,  104,  105,  106,  107,  108,  109,  110,  111,  112,  113,  114,  115,  116,  117,  118,  119,  120,  121,  122,  123,  124,  125,  126,  127,  128,  129,  130,  131,  132,  133,  134,  135,  136,  137,  138,  139,  140,  141,  142,  143,  144,  145,  146,  147,  148,  149,  150,  151,  152,  153,  154,  155,  156,  157,  158,  159,  160,  161,  162,  163,  164,  165,  166,  167,  168,  169,  170,  171,  172,  173,  174,  175,  176,  177,  178,  179,  180,  181,  182,  183,  184,  185,  186,  187,  188,  189,  190,  191,  192,  193,  194,  195,  196,  197,  198,  199,  200,  201,  202,  203,  204,  205,  206,  207,  208,  209,  210,  211,  212,  213,  214,  215,  216,  217,  218,  219,  220,  221,  222,  223,  224,  225,  226,  227,  228,  229,  230,  231,  232,  233,  234,  235,  236,  237,  238,  239,  240,  241,  242,  243,  244,  245,  246,  247,  248,  249,  250,  251,  252,  253,  254,  255,  256,  257,  258,  259,  260,  261,  262,  263,  264,  265,  266,  267,  268,  269,  270,  271,  272,  273,  274,  275,  276,  277,  278,  279,  280,  281,  282,  283,  284,  285,  286,  287,  288,  289,  290,  291,  292,  293,  294,  295,  296,  297,  298,  299,  300,  301,  302,  303,  304,  305,  306,  307,  308,  309,  310,  0,  0,  0,  0,  0,  0,  311,  312,  313,  314,  315,  316,  317,  318,  319,  320,  321,  322,  323,  324,  325,  326,  327,  328,  329,  330,  331,  332,  333,  334,  335,  336,  0,  337,  338,  339,  340,  341,  342,  343,  344,  345,  346,  347,  348,  349,  350,  351,  352,  353,  354,  355,  356,  357,  358,  359,  360,  361,  362,  363,  364,  365,  366,  367,  368,  369,  370,  371,  372,  373,  374,  375,  376,  377,  378,  379,  380,  381,  382,  383,  384]

def words : List ℕ := [
  0x16c088dcac6a91810010692e102a829a816b19fe288aa35bbf59f036dc18d6da53cd0829e7415c010680bbdc8d664210f6b3038bd0c3140be85042053e6ca3f503f4a93a19848053d26844820f278b504009f1ec800b58848e2ec39b9278336c08a764c6a918013e6b1b812ac723604472c335e86ca10324e2d52302002cda3834970815414d40b26c6eab3c19b78473b6fb76a26808c33126b6116306a40da9cdf3f301d704a99a9b5b6374986cc2394a11546b77eb3e06db8314d789597002490681bbdc8843d980081f34874cb2617c605b23a5c5e900092469921a38834a2b82aadd00153c04d07103bbc800a7421d0a46f0591d4e4922b88480c00b86ac09248020ae422028d449820a8100184d1c164766081ad8a64d2e442f939a43c0465d243a658c0b637558bba1bc2337049bb5138b9a19892c60d481b53aace6ed21a881a4e0d9856efd67c0db70636b6d5335004fe490681bbd087b3060cb2c25206cd41154cd4dadb810a6025774a78800a7fe154eab21a04600717a19f4287cd94d2df1fa8274339fe29fa540900a7a4d6b91c2241050059345049241a45820a8900b83d5c8ea771091c31e4605e136a48ca41e4f16a088aa367c0c014577b911c843d970329b68a74de5e078900a5d56084d44a061859e4f5899820656b88ce299984c062bc0f4ccc0c12b860072fac98da6152c3984aebc5afe804d5985cb80080ba0ae194db45326d2f03c400530ab84a6c27030bacd25abcc41032b5c46714ecca60316007a5e5e5e954280399d6cced50c9682e5c26acd7f4000405d78b089adb46960c0052560740e6a5b632a036a5c196712ffc2c370ca7559cdda6d7090d44b77eb3e06db830027eef6b321087bc50ae1f3e85b71741d3404572c835b08010c5b1b0b389993003c9c0ca6cdcbf2b265a02202858065c07884e0192d1855c25364b862ea1293819316bba5a85f671356064c24cf10e74e8f814414da8034a3480db02bd9f92d64152d8e5289f7b801feef421ec858512bacb4e9ad06007301885f092f6b188206758938184d5697b0b33c4001ccbc3212829842cba04a1601baeb6193000266e60a6219a62081701e67589855c4e06134d622c2801ccbc321789414c2889b3446ab89982037049974938ba401196b320e5871032e92cda24605ad81146eab1774355c4de119b824dda89c5cc0086b69acc83961b0a655817d5a2335b9d3a4c060f814bd9f92d64152d90536fe14a80350349a8d2036c11d026795b93d56540694570800ac066883881dde4394a27dee535e2565c0077a9d087b212acb2e81285806ebad864c132c2801ccbc321784414c2b40b80f4c064c2cf4e9bccc1012014c6d6109c25c3198d693731740957c1e7596982570c00c2f84004c9ccbc321784414c2840c6d633b565c3175096625f749640132731902f8410b462cd3662082a5a072061e57620019ca54216306091ea6476894b060680849bb8668b00250ea381b6082a838820570a60d9401aa9799556e78099d5dc920c25d323c049dd183b448d010a5998cd22535e2565c007fbbd08381b604329d6926cdc60078880a99981755821352f03c4a06306824f5a00206be2f1304980,
  0x135b76182b85e413ef75bbf4e2e987d49bc236ed51b70654c44b2cb68085a71767c0c96a93aad4013a8ca14f651c8270840a510687e9d50a3dcc5a1a0217b3f19a442a5b1ba35fc293c04e03343bbc94c1b52b10ac0e81b6cb6c336044d6e020a8678339fbb4e41237b94d2dc25aa4eab5004ea16a84f1c0b051c8629098429afe3c2e8edba431da30d51416a4db11319890b222ae8a9ba1b516e08dbf5572d619b470692e3471840aa4b7283da51f28018dc366143bd162fa6dc1a0b450052a873476324f788c1a903659c4aa66a6d6dc0853019929cdeff681d56a50069557af0133bf1cb77eb3e0600924320cec72331087b29033098f04004d2dc05ac6142b9fb861ede20a78d8cf7415cd6da0d98401248640598a6421ec19320082d6209c7cfd44420510536a00d28d2036040d51876360fd3ae62d2f67ea5999a5b24b590cd22152d86cc29f7b802490c7fb31087b2a14818d0194defd39935206a900bd1ed68d90802953488a395c329bdfa7326a40d52017a3dad1b1e880b1c024898f9c63b0052a6914722380a70123863ce31da302e040024646071f8022ae447008dcf35406cf013539bceab52803400a4421d8a852364c9801e4e0657e564cb41366e0b00cb80f11014325a30ab84a6c109c1d425270325c3198b5dd2d42fb389ab099e20c98400399784a0a169bc6c08c38566b7042dcb3c199ba613b260027d2486330d01a04e3dbc6c08c38566b7042dcb3c199ba613b26020020b5890536a00d4fd44a34810b0a36c09a5b2fe14c05a3033006cc2394a27dee00924320cef72331087b06639bc6c08c38566b7042dcb3c199ba613b26020020b5890536a00d436a33f5128d20dc118349642c28db02696cb7eaacda542054fe14c68e305a2c05a303303216725b941ed3421a514b8e5c6217148f9294d7936193b84d39bfc86e115b6bc6bc031b86cc2394a27deeb17d36e0c00a5d0268ec3de34591190c4c7c8c0b81000919001c78008a3951c02c60ae1ede86e18d81139b90d6e06c08a16e59e0cdaf43374c2764c6a9199420040059b470692e102a829a816b120a6d401a9fa894690216146d8134b65fcb30d984729422a8d3ef76dc1a0f6992dc8014377b9190843dacc5d1f9d4757cb20e1401ab58a1557400902c10a52c50a6066080ace0f6992dc801437f3bdc8c8421ed674965082302d649c637556f08dbb51860ae2ee885b94dd3087b78d81135b8278339d930100166d1c1a4b840aa0a6a05ac4829b5006a7ea251a4085851b604d2d97f0a602d1819824b7283da68434a29710b14728f1681c03001673a028fa3c2e890b23b6e88dac06370d984729422a8d3ef758be9b7060051e81208a3bd1c7ba0081927165d0e36ea6b2b0e41238bb278339d930013e92330dc1a04cc1c6d6561c02408009bdca0b58c28573f70c3dbc6c67c36a2dc1183496dfaa9cdd50815468e305a2b2166414f3a0aea79a1adb41b30b6e0c009241a02ef72210f6d1632a0365a07297065760967126808addfacf8180218a6421ecd86a67d1e102a660820a6a65d0c16476b2cc8aa30041a02ef72321087b59b19501b2d0394b832bb04b38934044dade870ae1b8639b9216e5,
  0x19f0ce7aec6bb8ce01237e60013a8c4219072056640209248349104153604507a335e86ca10336951a16c5dd0d5710023108641bc159817476dd218ed186a8a0b526d8898c802951e89a1b2e1542c5d030f69085481b68b2d4ec50033950822ce581035490cd1700149d027039a9e5e6a80da9d8a586abfdb2682f2961e37ca2002a835c9dd6c4d5514b271fc8215530fa937846ddaa1c5d31816c6ccc1e02074d0e3ab82c952417c185527b9c26d49194d106943c448e9717a44168a031b86cc2394a21de8b17d2ddfadb8325e814bc6802813476325847bc4275cc5a1f0297b3f25ac82a5b21a71fc295106a029250a3c680819a2ce8133cbcd501b53b14b19581978835b4fbdc6f941ca50010e52258f676381a0980a2f275cc5a1f0297b3f25ac82a5b21a71fc295106a029250a3c6995004093c963b1a0b0401c6542679799d516a8698c81037ca00204963b1a0b0381a6543093772553074098e81279468f514004b1d87037ca055071340ae1641c280356b3b2ab02402e8ee4c014a8f3b160842964c4cefaebc57b481a9501b47b71457c00a5475d852c9891c31e72e31181747c8a242c88dae2b1aa30d51416a4dbd131c0052a3ee24821805909123a811216456348a0b226391e17476dd11b5c8677461aad03949aeace6eee133103ef197b1e58877a2c5f400a5501d8c24b9ee809d731687c0a5ecfc96b20a96c869c7f0a5441a80a49428f1a34c835b81978d2d526aa8a40d28aa52f2c6307cb2cb62cdda02159071a7175ac5153112aae872944fbdd62fa5bbf59f0338ba61f526f08dbb546dc18011961214f60a54bc4e9915206cd81153cd0d6da800a5fed300409509634160703469b84d8119f0ccd6d49db61fa871801e7aa117a001e4f16a08010e3d9c0d0410556c04112984c84fa1403002f9b282498009dbf01c0a6c26074094a0607a8a49bb86c083a6486691003fd50961c0d1a672990c449805f95a62d72fb382c033217e5f590a961cc1075a7c840a20a005c0718a1df8287d94c20020990818017cd947ea00493274d435044c6af25030dadb27ad0325d0793c5a820043a067b381a0980a2f00c2a5e0b9665c3174096621099b4c00ea7318830100eae67abb64c30565a0742db857608021cb634961aa1239bb4dee59f0ce142b9eb821add004ea1c7035b51aaea1299820e9ad195ae0098b98c4106a3a04a64083aeb6676c00266e63134da46007a70325d66a64da62080800a676c094e49b98cc862be0f4bcbcbd2a8500731ad05cb2e812b9cbe655817d5a233593018c1a093d68192ec0852ffc9405b46a089b7223547a8034eb4fa8d384205105002e038c50efc143eca6100104c840c00be6ca696f8fd4009264eb20755a92d520f278b5049f7baa6225965b4042d38bb3e06008ca14f651052a463336c4c4be6608058072fac98da6152c001ce640c17c2677791e51aa60d8d810a5998cd22007faa0e834c902066911ba35fc293c04e03343bbc94c1b52b10ac0e81b6cb6c3002a0e86d2c0d3229c21029441a1fa75428f7316868085ecfc66910a96c6e8d20a85fc293c04e783380cd0eef29fb8606db5306cd81152b10d2c12b038b6c95d075733d,
  0x16207d8f2c4b0628f5c49cb44e76018dc8aa361c029b0ca1dca5b647b09deb6079c24012576a50f60ad5e1a198e72d60e6e46c089aa46040041a4b840aa0f466bd0d942064ea99b4d930bdb706004fa4922823bd087b3402b1c1135b80dade9e0ce1c2b9dbae16e537048e2e36b089b24806004138f86d45b8236fd54e6ea8d1c5ab420d985b706004fa48cc649ecd00ad524464087f0a46e908095d441a74a79429b004093c411a6a4226d6d9ad85021496306ff9980200ce52a10d1a894d106890c850ed2e3abc18550535397188f914485911b5c5635461aa282d49b7a26391ec9a155318d3c2750031b91546877a2c5f453d1b271097a052f1ac3800028134762a0f60ad3e121b8642e28e6e490c75b0224505a4b4c83d19af436a919131965080100189669cb5866d1c1a4b018dd0ef458be9b70629e8d93884bd02978d61c0001409a425d87b056a253441a2432143b4b8eaf0615414d4e5c623e451216446d7158d5186a8a0b526de898e47b26858bb4842d1659634a031b91546877a2c5f4cf8194f46c9c425e814bc6b0e0000a04d23108762a0f60ad3e9869a51ca513ef75bbf483a216a081e4f0046210c854258f65805695ce72ccc39ab3b6f9a34c008c42190b64f258b0401c0d415a6699a5ab036dc3dce6cd21cb333bd28e528b77e8023108642a12c7b2c0d015a5458c81074d28dd26655817d5a2335c09a64cce1a5be394a2ddfa41d10b5040f2780277188432150963d960680ad2a807c0a9d690869c36b6d441a81655428f3ba300118843216c9e4b1a0b0401c0d415a60ca64da9b988800abe0f094e4bd2aa75a53218850066007cc6b4172ccbdac5d66ba04a62083ad3e42050fd413ad239cbec1a0864ba6dc8c09a6008c42190b654258e86832178b0401c0d0440ad2e74e599004ea3108642d8d858056933273ceced406d6d8f81502ca9074459d09a74119cf90d38a20d40524a1478d33c0bcdc273513cbc7d7e835c9dd6c4d5500c6e0f278b504394a11546877a27deeb77eb3e0600a550268c861258f653d1bb67c333966676d87ea1c60079ea845e800046210c8208b01c0ad101c628717a01f8d82002a74331fa767aec73168e05e5ecfc96b20a96d4af17f0a4e8139fb861ede81cd4f2f336045519635b081e4f16a099f03004012c823d9d8d0592610815a1cb1633aa99a9b5b672ccc08533b6fbfdb2008c42200ce642d90469056826aa8cb40852586abfdb2682f2961f0fa92002ade11a1552ddaa1c5d2b77eb3e06db83002330061259047b3b130159f2f1a5ab0fa929706de11a1552ddaa1c5d318cc9cf3b3bce1b72259cb2a5e678099d516320403c9e2d412ddfacf81b6e0c37ca0e52800843218496411ecec4c1a02b3ce035046783334b567eed87b9c013a5b1ccd858ce9c84980990c57e5698b5cbece0b00cc85f97d642a5873041d69f21028c6af20a00940c1701c9eb40c97462878134df8d834b7c7ea0004ed50962c130703416038159c16454dd115723e3ee212386ace554410544805c1c944722002953489420880b0166c5915374455c8f945086945b5396b000a550269128480b342065d199b44830a9b02282925aa46040041a4e,
  0x11a9826aa8cb40852586abfdb2b77eb3e060087401047b34acc44d97235c8e7209028026f7582498009db50e00c55b90e4126c088deeb6b91e74330556e7aa1200287e9d731697b3f34b6496b20a96c013e873fda87b38108c036a7deea27e950c0540694dd04e799a0ca737fa50d68f6b880b26f2589c891c5c8aaae5b647b09deb6092182935d149dde709a6c3000ef421ecb806159f84e79a80da6832a7dee6f759cc9a54304805e537746c9e8034a2971cb8c018de9b0c149de877296d91ec277ad82486079c262aab003bd1c843d97076040038b0a071f80c6e008abbd087b558d6976da3d72298c76345c8b3479800637a4d74012477a10f660ac42054e43041d56cda6c985f23b8c16d1401a516f32c184aef74e1b544fc2a034a6e8273ccd06539bfd286b47b5c405915c2d0e513792c4e44e38fd3618293bd26ba00923bd1e843d982b8ecc9d186b1fc852eda919180c6e877a2c5f4535e526ba008abbdc4843de17271fc838c774bb68100114c624640071e39166031ba1de8b17d14d7800923bdd88e421eda234a0dc686b3910bd927193d36374a661828a5c0d984012477b911c843dacc6941b8d0d6722c732755053502d6241400b80f3f510c50242c29a5b2fe14c05a3033041d562d411154600a2491dee466210f6609aaa0370214a9707019916712ffc2a9d566d7090d440d274fb4f0da8b7046dfaac68e2c81032e8c1b30addfacf81b6e0c009241ddecc421ed56931b60a04293a1be03345333cd6e036b7a7833870ae76df85b71fed9346a8729429af12b2e0592a1b516e08dbf558d1c5902065d1836616dc18013e9241ddecc421ef4ebc29629dc2690dc1e35ea56866ba758be800ec429ec15a1b55106908d2d06e2c9a5c885f27b0bd84f43bc3d6c72a184b6f9501b497414f3e8a00d29ba09cf2f384d3618a988c65525965b4042d38bb3e062b3aa5e58c60fb166eb20e2d628b17d30e00009abb10a7b0569c591591c455c900ba3e4b36194e6ed2c184aec6f413bdec32617c94d01c0207ccd1a16c5e90c8d0ca6ef23b8a364f40d386cc2f384aa6231954b0e0113cbc7e74b20e2d628b17d21de800a54d1d8853d82b422c8a9ba22ae47c966c329cdda583095d8de8277bd864c2f92d31942072d619b4784694063779c2553118caa4b2cb68085a71767c0d2f2c6307d8b3761c0227978fce9641c5ac5162fa43bd0014a9a4a244c8429ec15a1d29672ca988a132653cf4268ecc10326911616c67591f9d20e26b20e52ebcb59c25e58f0133183eef3bb14e8b17d30e00cf81b2e991b33078081d3406cc20092bb0f629056813842d09a740a20d1634d01492851e34cf1dd6c4d550e5289f7baddfac38033e0641d10b5040f27802310864259047b2982b3c133cbccea8b5406c640853cd06a921be52019f3bad89aaa52c3ca593400550aa91ca512f2ca5d79e026779dd07138fce9641c5ace18c1f629d1870058be80119761ec520ad664ca7a38fe412f4064e22978d018dd0ef458be987000050268ec71241087ba00aa0f57829a9c42472e31c31e8adb51817a50d6136a48ca6937e47c9688349b0ca83779add2503095dee9c36a89fa727b150185274,
  0x150a3d7b3f25ac82a5b1a6b1fc292c65606db20d6cd81134acd0713590716b384ba658c1f1e0258b2b3bbbc76984a6ac17b51ca513ef758be9870035b74e2e687cf9741d5ccf56efd004961b0076a38f6b3bfd286b3819526d9373d4485828034d64911908af608c0bbbe5c9194a5031441a25d3341b40f01304150ed1309a38d352cc1040db6c9a11b022d4559a5bf3a19901633fdac54dce554034844805848053d26c1c94472204482031b83c9e394a115469f7bb0e00273b24e5b47ae1adba717332e9943b90024b0d803b51c7b05ed46d513f53ef62a034a860293a4a6eec40fd0068c79c516d4b40e42054b389c168a8259b230c68089cdda6d70ac5f4c38036e0d4d861adbb0f9f2e83ab99eaddfb43b94b6c8f613bd6c0f384b5c8f07250027f2586c00f62605ed40209981bdd00d25cfddb1616c205472c34669307a335e86ca1033765053511546c938c6eaade11b76a2db8306cc20092435c88e3d82b68329bdd67326950c1201794ddd1b2700506692c476cf1d41b8b8eaf2217c185527a6c268f053500248e466a38880ad960d481b2ce25533536b6d6efd67c0c010c81a99087bd8861272d4acadd8266207de278639d400ee6125857b013bd6c6f7b0ca8612617ca6ef23b8802832c923cb5e329add27326940c1201795de11f280050e6d2c466b9545237933387545ce86632044f5c035d7a98366a08aa66a6d6dc0b2aa5c1905b085d74fc9c0f278b5049f7bb3e0637ca0e528004b1ecec682c034159c6c3f50f3a198c00f3d508bd000f278b504009f1ec820a6c1a249aa0e0119b4a0f99a35af646954c1b0d986124b9f938ee8c1ba294ba842eb92e991e02476891ca519f0380a4a33b0002a0f6682c0d41a0ad7844d6d436b6e76a0816547c0a20d6e1f526f08dbb5438ba5b7063ba312e991e02476891ca50869c51069428f4fbdc01193d9a0b035056c0de75c114d5495959333ec40fc605ac72f45e90394a30e008388002350064a9d2c843d9d86c0ad79a249aa0e0119b4a0f99a342d8bd2191a52cb2da0218caa5a71754c44366161c019f038492e7e4e002590a7b3403415aed53204125d5b369aec1349b4ef197c24973f2738d4e46059248a4551801dcca4ba50f6680682b5af354658f01341c4cea8b5907064085ace06e8a6307c780962caceeef1da60729458be9870067c0c00953d96469acbf4d865481acd6494bb6a302f14c624640e4c723f0b2bbdd386d41b8d44fd393dc885e2a034975747ae09cec293a3b04cc40fbc65ec79600c6e4551b0e014d860024d08773892e943d82b4e34a2ca687694805e0c2a46c7a0a6a70090014084391c48e2202b1c3096de65374a20d26832a1ca26f2500502712a47e151632041d0de3547a9836a00d2a66aa34e14d5502ca908144c2f106b60b20840041321031563f501a5ab3a6a165846a68c3ea4de11b76a87174c605b17a4356840f27a7deeb77eb6e0ca587a002a8389ac838b59c2c5f437ca25e58394a00234c963a10f6762f044db9134b54b39654bccf0133aa2c64081a9816efd67c0c010e6a208f676381a86cd1303f8533f70c0db66c089a566434e2883501492851e9f7b8021cd4411ece06a,
  0x1c44d4f226030a4fb4e1b546f939bb30e014d86002952d893b1927b156daed2cd7ce06540c44defd353cd206b4baf0980d47b73c04c2bd84705cef2e48676858a3b65ab40e24830b39ba5656293a2c5f4c3803ce12009247992c54b1ef38da35346019f41ae49aaa2969a1f5276eadbc234acad0aa96ed50e2e96207e302d921c58fb60d98587006dc186f941ca51ab428bd20011e8d3252c7b3b02953b664362374a003358e7b3b029b0236fd49bb548767231a52ce5953b920b627e4e0600413b74fbdd9f036dc190713590716b3858be86f944bcb0729484d1c00cd6431cf676053613ae62d0f814bd9f92d64152d90d38fe14a883501492851e34040cd167409c0e6a7979801529e3b1006db9689ada90f739cb3319db9c5c6d6114ec98d5233668909a38019ac8411ecec36050276fa642e85db2d490612aef29ad8011e4b1ecee0ad6698a6b676cb4ec5e490610b114aeb151962c354d0111a980d6d436b861f529f0cdbc239daadbb5438ba6302d8bd21ab428d99990200f011974c0e9a249af66d1e815b846e67a4d8392836615bbf59f036dc19e70989e5d0ef4159d52f2c41c4d641c5ace162fa0052a591e7231d1e7b0602cc0b3a1eba5b7ca80da9e7d1401a6f7e139e690359a2ba8f6b46c86202c8a9b80637a6c30014a893911c7b152bb5d2dbe50869501b516534f3ecdcf4900b8a00c8fada3648273cd06d134cdc1054031bd3619072539550480591c8845518029512841ec540bdcd79e026a564dde5c58be8011e76210f652d357a959378098a6b676cb4ec5e490610b114aeb151962c3546a6034044d6d436b861f529f0cdbc239daadbb5438ba6302d8bd21ab42640819b470690a102a0900a7a4d839282241052ce36660f011974c0e9a249af82da28034a2ca5201746e563f3a41c4d641c5ace12f2c6307e6e7a779dd8a740793c366143bd162fa5bbf5870067c0db70679c240142964511c7b14accb4bd9f92d64152db9d3afe148f81503d890d38a762c3566a20d1634d01492851e34040cd167409a1574795b9501a41d114f3d19dc4268ecc103276c37ca1ddde94d594576ecd003c9e2d410e5289f7baddfa979620e26b20e2d670c60fb14e8c3802c5f4cba646ccc1e02074d01b308024a8e3d8a414b34e8f814e62d10d38bd9f92d64152da8834fe14c0524a147c0e6a34d62a32c58ce105b13f270300209dbc3ea4de11b76a89f7bb3e06db8320e26b20e2d670b17d0df287777a5e58394a00232c74a9ec15b86a9a338b77e8021c963d9d8b00d05671a86a68cec98d5231c5d30fa937846ddaa36e0c008ca08f6761b0276ea98c0b5085e8bd2187000046992c73d9d815b61a5165343d72402e8dcac54dc8fadd075f2dbe5406d1f9d53cfb373d2c83828032d6702bd83183eef9731656940c25d323c048ed1234d4c0db66c089a5bf3a19901633f76b955072c3120173d26c1c94d72391c88031b8e5284551a1de89f7bac5f4c3803ce134d8609cec93969adbac938c6eaade11b76a2db8306cc20092435da7b05ed6ff4acbce06512164d64911908026d1e8a2350d9515426d505ab51068e01250e50e38f80281067223eb60a21a707e9d51069cc5a,
  0x1355fa90359b0ca976d9ac92298c4605e727b47ca05406a10d28f5c139da8b737609a4da778cbc0637149d12b2b779710b145a071673758be923200050210e5713152e7b0568d620a00cfd444205025b041cdc373e3f4eb98b4bd9fa96664b59054b6fe14c0f3c1b30b5e8725a6328400080331907b0667de6a80d9e026a7cd9d70437481dd18a20d0d352a14d8e5289f7ba5656c40fb1d66c38000204c8521ec839b361dd18535f9557a34d4c7954f01310162edda828020923350453f76b65c872c327deedb833bcb8858a2d038b39bb103ec759b0e00b17d35e8725a60021b0265b21487b0667c020b268248d3c19b50453f76b65c93b6f9cb0c68d443362a40da9f3675c12a66a37498e528cf81b6e0c9595a1628b40e2ce6ec40fb1d66c3802c5f40081c01acc83d8333d2d49061d8aa4bbc23ebf3c04ca46f3bbc92b2b42c51681c59cdd881f63acd870058be800c8539ece99b6c3f85241d486cc29f7b802490c81401987b1a0272b3253cd001248640598843d832640a1fa7486a27316a7d8f5ecfcd2d925ac82a5b0049218ff6610034096c67e319e05e6e134766082033465d314c1b926bd52f3a068cf0139a9e54b0f3ae084c06400546f9496e852f2f159e106b93bad89aaa89e5de0262969a97a2018dc729422a8d0ef479c2452744acadde5c42c51681c59cdd881f63acd870058be8011e76320f6aa5723eb6e5ac5075f08cac969919a4c1e8cca10335b077d602f1b2dd0c4f2f4bd13b5671f9d2c838b59c25e582b3aa1de8b17d3ce12006431cf6b3a0217434193b8c760bcda302e0400426b0919001c78e45723e4b36194d4f226030a4fb4e1b546f939bb00c6e4551d36194bd10025b12761ec55a1c5210b8535e3b84d21b83c6bcb17d00296ec3de8aff3819528c13792a3b1b1f9d2c838b59c2c5f40d2104804112083c9ee55412016472211547353c8980c29d10acea00963b18e7b05e355d13cbd2f1b41d9a1de8009a4b23cec72238f62ac6ab91e6089e5e5b7ca5d7aa0367809a9e7d779dd0ef4a6c3056758fce9641c5ace162fa069082402089041e4f72aa0900b239108aa3003b18e7b1482f444a830a814d884d1d982065d3249af82da280b396df2a0363bbbe9e7d4a060500649cb44e7679c269b0c159d52f2c00479dac8639ed67a28cee0166e140184e76159d5281849cb52f2c005023ced6431cf6b337451668fadb95504805c1c94472200c6e4551802811e3d8a4166e37451668fadb96b108cac1e8cca10335b0031b8a00c273b0acea7777a50309396a5e5800a047a30ed6431cf60ad1694b39654ee483a20793c5a824fbdd9f0341c4d641c5ace162fa1be512f2c1ca500118843218e7b3b02b2baea12cd1b9543bd26e7a96df2a036a79f69b0c0047a288e3d8a5666e72d622995840a919ae83da51f28a10d283af96df2a036a79f66e7a140184e76766d856756307d8b9ca2dce4c2f929a038040f99a34a991d2e0b45018dc366143bd1870079c269b0c0047992963d9d814a9ba4d31128185075f2ddb44f2f4baf3c04cef2e21742877a30e012bb1bd04ef7b0c985f23a5bce120092479d8c93d8a815b6903915c900ba3e4a8d93cd86540,
  0x17a09def6472e3259b347c8a242c88dae2b1aa0620aabda30d51416539be6a797809a97a2a4dbd131c29afc4c0676cb4eaee8f2a457b0490612e6a779710b145a0716737149d1881f63aa92a82018dc8aa343bd162fa61c01e7096416c1a4f001ec146a099dde475c129b623749c0b2b0199436a2dc11b7eaacda5468e325d58d512ec130e812f1979e5e03d4c86cc2394a36e0cc82d820020d27a5504ef2e21628b40e2ce6ec40fb1d54c3802c5f4004b9ec146a8a210d4b40e2ce6ec40fb1d540b2084004132103c9eb17d30e00003d8349e931b60a04293a04e03343bbc94ccf36b7a1c2b86d45b8236fd54d6e08d1c6783392eae76df85b71fed976098d1ad78cbcf2f04b1a9de5c0d98472946dc1a7e4e65d0dac226c921ab426416d2a82059042002099081e4f00210f60d35378d989870acb00e85b70aec1346aa1bb492d81e8272db31ef646908659b368c591f25410566c3240ae2732672c80a00d48640a6bf8f2a681882aaf66a797809a97a213019db2d15ec12418018dd0ef45bbf59f0379c25905b9f939c6a72302c924522a8d2a82149d1881f63aa816410800826420793d8700669a9de5c00259087b069a95277d6320b6008f258f60a54aa4efac8fce9641c5ace12f2c58be9905b0031cf60a554e9641c8f2a56b384ba658c1f1e0258b2b3bbbc76981ca5162fa61c01905b00254f60a4107d8fb862cad286a8c0b6374a61c022f486416c16410800826420793c00ee669ec1a6a549df591fc82464d38194de4a8ed9d0311353c8980c29d052f442bd83b75697d380c6e877a30e01092582c82100104c840f27b8d4e46059248a4551c9e9b2db23d84ef5b0490e31ba5320b61b30bce120077335287b069a84ef5b03dec924d94b3668f92d006936195165339933964090c84d4f31e5552f4426033b65a2bd82483097d3d0ed2e3ab82c950635030b727a6c268ecca03bcb8858a2d038b39ba5656293a3103ec75980c6e4551a1de8b17d30e00f384801907b2db3d4f3435b6a005b86e18e6ed36b867cb120e0dae470567db70642c51681c59cdd881f63acd870058be800c83d830b62981e79fe5a73a747c0a20e0c86811801c5e867d0a1f34e6a089ae476cd1199407e950240208904159f0793c5a8200401907b0616cb4bd9f92d64152d801fee62d67a02578166dd29e6b91d4b830567c00c83d9041983d4404ae696fba53d3a19901633fd196306cf81a1628b40e2ce6ec40fb1d66c3802c5f4d723cf49a0064294f60bc1e1a198939bb4dae15bbf5b706004fdacc83d96746277ad81ef64926ca59b347c9680349b0ca8b299cc99cb20486426a798f2aa97a213019db2d15ec124184be9e876971d5e0c2a829241001018dc8aa343bd1e709149d12b2b779710b145a07167376207d8eb361c0162fa84d1e4f4d6650000c83d830159f008248c0b58b50453f76b65c872c31053d0c993a0af00cf834d525a641e8cd7a1b2840db8321628b40e2ce6ec40fb1d66c3802c5f40066320f7403ccd28026033b65a2bd82483097d1a4640e435506d0e35382c83041511816100142496492284c840f2791546c3800a4e89595bbcb8858a2d038b39bac5f40083314f60d,
  0x12f995605f5688cd64c0630682192e80206ea01865326d4dcc440055f0793ad2129c97a553003e64310a00e5ed62eb36635a0b964c41074095ce5f32ac0bead119ac980c75a7c840a1fa8274339fa0983410c974829b810a5401a7fa453e8e80b68645b35044d271369b8ea6a1a97062841ea5946f95dbfda7056fc227a4d7c9481c02089042651003b19894401fca80c05958e424c04c862bf2b4c5ae5f6705806642fcbeb2152c39820635792818192e93d680081ba8980c038bd0c2d3fbe8503e053f6ce43510027ef8200c1040a1f9fc829b1601d401a17a193e8e7d0a064087ed9c86a21ba4e7c338117a76df18a1146f99e935f25207008224109944007f348d016719e42856b60ec34c2b9644e86658304fdc30f6f00278de6933174803a1b4680c37099e32f77af12c182903526ee28ad400ec4a1d4a86aa4c605aca1045ea71b7532684da119c824d455b76a271731bdd6009dc35bccc061862c820ab40428588b3d94a8c89581c5b61801a4803a1b4b0343036a005b3504400ec69251006c3415078322d81c5a7f17a187c0a7d0a0829e7ed9c86a27415e7c33800a676df7fb64013c813e0d2302f034a6bc28ad5dc263a04de32f3cbc12c1849a5c70093ba307689003b128541e0d4b82168c599eca41054ac0e42c44b6c65413cb2c2350440100763492880361a0a83c1916c530349bff2436040d51876099d56a500694d78ee133c65e79782589e00803b1509434160a83c1913d263604409a635448e812394ba4830005425928682c0f0644fd0c4f2f2cc6d2f44ed3b0980c29278aceac60fc7e74c59bac838b58a2106e0a3530e00b17d21de8003d8def92cd7d406d403753cfaf384d36180a3547e74b20e2d628841bac5f52534070081f334685b1927c5e90c82d86cc2003d8a49e1134b54d6d436b861f529f0cdbc239daadbb5438ba56efd6dc19ab426416c1a4f9e934146a2cb2da02169c5d083767c0c01193d93c6129bbcb6c9401a3d84f43b93d6c1242f4aef74e1b544fc2a0309cec293a3b04cc40fbc65ec7962586eef2e30e00f384d361945b5420550725028d505a2b20b600421ec6e133bbc8eb82536c46e938117a033286ed41a4f66d11b0226b91c146a6ad09905b3cbc1d82678cbdde5c1aa252a981d0247a994b0dc729400491087b2f02886a21fa767cb17316883a97f0a53ef7051a80102801ec685ed7c94d14037070091f9d07cccb20e4b6f91a2f2d671501b3183e7777d3cfac53a25030280324e5a273b3b06e2bd806cc2b17d30e00f384d3618c82d828d4ef2e0012c843d8dda237ca20d72775b14b271fc82464ce38fce0648ed9cd4f26b6a0980d0fa90a4e8de11ced5737bab103eddaa1c5d32a1831f1b1816ca6ef2db246ccd401a3d84e1e0250ee4f5b0074d1243052f44031b86cc2394a21de8b17d36e0cf384b568517a40349f45b5420550725028d505a2b20b62bd83bcb8c380001d896421ec6e606307e5ba1472b98b9c89e5e3ebf296121b516e08dbf558d1c4366143bd1b7060693e0e4a72aa0900b239108aa366d11b0226b91c146a6ad09905b15ec1de5c61c0297a200491d896421ecc02981ec603327fb421bb466eca4b60,
  0x19db7dfed93425146f969c1401419f491047f3b0c814944fba8064205408523f1b80200fe5110064a3040d5243746c00527809bfe667578a9036a988a102a818ac0db6ce109b022d165a9d8a6b61160bd0b432edfed3829c4e0cda6c985f23b8c16d000a0cfa48823f9d8d03205250550925c1e8c0c00b284009c7c367ac9a406cc8b80ec58b2b79e2edfedf841c4e0cda6c985f23b8c16d000a0cfa490b3f9a01486154249707a303002ca100271f0d9eb26901b322e03b162cade790a2f1c4e069374fcda5965b4042cf8aa961e800aa14be515dbb04cf1979e5e105b43369b2617c8ee2bb7fb4e0adf8400283247725d047f051c840cba3326850615350450925b64900c00824993a19cf5d8d7718027d04661c41470b34f066fa35cedbe009f290fe7834960dc1b53bc953353b04e04293aa2dfe5a190ddce9d80b687c0a350448258349adf6530800a764c07900100136b8486a206938265118a1146f9004fd487f3c160146d0510d3e3f1bba8063345c08527409c0668777929836a963104b05a074edbeff6c95d82314228df2007d290fe7834960d69f21029d4032096204299db7dfed93417a16597dd3ce2e36b08a2f486ad09902065d1a0c2a9f93a124b6c9201801049547e3780cd0b2c55306d4af119a2ce8133bad8a40d54c44aaba82da19b4d930be477118a1146f95dbfdbf080050648853f9e0a00a2f838aec72db0d6c1d36045733d35b76182b87974013e852e8e0682c178673b75cf5c06e091a82273739b5bc009f43ce0682e8b633548dba9b82339049b75037b94011685b78e059089a5b26b703f8533c19c0c073f513ad3e4205104b06d2abeca610014ec980f2004ca231420024900661fcb03e0495450fdb3be50b3e198b00f3d508bd00009d3e882302c24c6c08810a46a8f7f969401a73a753e9a00401443f190dc287b1b800fc7c0a0b633548dba9b82339049b75037b962e64850ac358f86cf5701d38bb16ec734b0678332b03a7ee187b78b6c35dbfdbf089d9300124661fcda580495638880b4785c878c486e11016528e1131f01000031d38048e31282c3d1d9ca0624b00e2ce6e9595b103ec7812d5f88b7b1254a071cc5646e5901f828900b9f61a8f92d386d3619534f9353cbb4ecc339ce6ed51be1ec6e0096c11988c138c4020d258248708151101707ab91d4e008238c900a129867433860167ee136064860c2bb299c2168c594f10410550aba3cadca8560692df252840a81c029e9360e4a0890426515dbfda7056fc2001047633128803f82c3c1135b08d25e2c03a07352db19501b52840668e8095d3c1a74a79429b2020a7c339d83c628451be4013c7c298fe78361588419040dd263546408527609bfe66757880200a53c0c820081ba4c6a8c810a4ec137fccceaf15206d52c619a38b40e4f06a02da2cb09429b35044800a34b7c7ea0004ed4ca23c1b0ac420786d4b3354b19fc292d03a02da2cb08d41136816060386984d2df9d0ce7ea275a7d76ff6fc20013c66298fe5621830181d5bcf172c8850acb00e87b78b6c300431746d2b014329936a6e622002af83c9d69094e4bd2a9801f3218850072f6b1759b31ad05cb262083a04ae7,
  0x12202c924506345272d76099e2bd2a2d0a6b953c4001469045a08ee6e33170a0462210678230e85c1005011aa4c9d344100100459b8cc5c29940923c0e85c1006029a22c89c8a223d4705c040048c800e3c00451ca8c02349349e678f8144150cf16474099dd1834040dda24340bf4a8120103c8008008cda0009d459b8cc5c29940923c0e85c1006029a33e870ad741d85d416ec76d08cac0e6fd54b6c62cb0a342d5406cd4118cba61ae652840d2b138338da618095e7aa174a78800a1fa693c1a81a4d469019b40013a8b37198b8532812478210e86e0c688a1f7667ca1678331601e7ea218a04013a7e10c5c810c255de974c9d8263c049d516394400124781d0cda01b5284153b980a48ee8c1a02000a64f1e080361933c1c576396d8cb60eaa036bb9f294210e6a405b459611a8226958c0d2636040cd1038048f532960c255de35461d82675591b4c2009e4ea2cdc662e14ca0491e0e03a06339a93b599c5d31816c6eaade11b6ea10a15c3e7cba0eadd8e560716d8ca80da94210d6ec05b459611a8226958c0d2636040cd1038048f532960c24e5a95778d518ec131d826f15e9e56e545a1d564a78814d728257c855d15551b4c2e5ac0349708154f49b0725014703b4aa25eaa17c2e5fcdd838028d16823b998c4461f416cd5f4705c5006c7d5a00a3481dc54292d284c81035156cba49c5d2009dc65980c59d0990206a2ae74d465d24e2e98c0b637556f08db750850ae1f3e5d0756ec72b03a1add2cb08d41134ac607352db19501b52bc4668b36984013c8b37198b853280ea0c592693c1a1f029469020a786c0821a89d0571aa4a7c33800a676df7fb64013c81280d232588ba3b398fab5618a2aae80146903b90a52582b4aaba8f0b908158ece50312580716aa959bec01469e4822cee66311047d062bd52939533e2ac20fa002ac79c21628009e45998c45aa08fa0c548b2276c88c6290354305a977045c74014690c5110ae133c6bced5dd286a5006d26de535f8028d1f771515a2471c7dc23a4705c040048c8c0e3f00455c88c022aa84d455b20413a6a32e927174c605b1baab7846dba8428570f9f2e83ab7639581d0d6e965846a089a5285b6634842b97f346086d30b760e009e4599ccc49208fa0c54d0990206a2ad974938ba6302d8dd55bc619d0ce7ee187b78013c8b371986d06184570ba8434c2da11802770e6f371980c30a6478094b06072884abbc64083b6e46e90510693e9a1f028829e7415c6a92800a6073521a8951969f0ccb00e9db7dfed92bb04769550be0b6cc69085a304004f19c92411f4d29417486e11d8dd286a860b526d8898cc48591591c447a900b808008f8f81476e212396b0e153420544405c1c944722028bf1f9d20e26b20e2c66c93953083ec7812d5f88b7b1254a071ca364f05b40028d41923b9887f390859f1568b2d00152c1ad0a5f52bc4a2b53a04cf28d340446c0835b686a92800dc7c0a20961f6530800a764c07900100136b8486a20693a7c9419a2070093bbbc76984a0612e720994462841ea5946f969c140141923b924823f828be2167c55a2cb40054b06e4297d4af128ad4e8133ca346c081aa4a00a320a867833,
  0x16ec1da3045cbf966fb50be112f523a90769517a0c3a62089400a383e050fe72a3df668329b9e9de77629d05006138c59b4d0f9a64c2f91dc60b6846c9e7376005065b241535c226b6b8027d1e8234170b2462210470361a08c0a0235c12394b8f514920c0d9389577c00527609bfe667578a9036a7629601d036d96d8600542812c78369587c3a7e8a6033481b6d4cd136045272a34b05841f2b3f58f385a07162b07f969ce9d90ab87c0a8aaa8868172aa1fa542402c240235b8082a19d9308a430790278f4040040a38089405e831da548ea444bd542f859bed72fe68c11bb070051a2cee6631118823e9e0180a7a2fca4b08f0b908158ece503120051a40ee58a09600e2cb14b6cc53345a42149ca99f156107d001563ce10b1400459b8d06631170b550208f0561d0b8200c053f42269609b5b65607408525b664066859cb34842a60db3e2aa587a002a858a2d038b19cbfcb51c1739d3b21570f815155510d02e5543f4a84805848046b704ec98452183c813c7a020020d7d105ef1f56aa5e6555b8dd1ab37db4608836a82d9add83ae5fca17c225ea47520ed2a2f41844a0051c0028d16823b998c4461f4f2f70716d8659629b022a60d9adaea5999a5b2fe1495d950301b3842eb4fb4e2e420540538840a8fcfe81890b00eb00e0c50eb59dbf05120173ee9f1d8db5844860b356848b8d32041146932e8ce4123854cf9291c4e1061538c4a4405838053f2742496d9241248a13210023d046833170b2542811888411188036170401a0a023e994ce109581cd38b9658a840aa9836818929666b00e3f852b59dc0db65b61c805c6c08c76366b6ba182c713822e3514691a5bee4123854d3a19b8c4a4405cfc9c4922831e9012bcf542e94f2cdf6d18220daa0b66b760eb97f285f0897a91d483b4a8bd06112801470a979c7d5a555b8028d16823b998c4461f4f2417bb5e1e5d004fa3d04682e1648c44208e06b3411814046baa1c8aa2402e28ae2290e40af040040a3823a9112f50051a791677331888c411f4180a7a46e382e4305a433b45c69681c8a349631272091c2a640055c6252202d0b1724915a421060059eca04930acd69d350011e87411a0b8592311082381ac8c0a0235dac6a08c3cba696fce8b0400510d3eea019b5b70214c05383f3f8b00e3143bf050fba7be4a4d6111c4e00e01356853f27364901321320400c00b2e8c0921c18544405c26b0495439154ff9995d89145729037205a2a5e6555b8dd1a786aa9e20535c8028d16823b9b8cc5c281188841918742e0802808d54e28834420527d1c414f0c810e82b8d5240080a807c364e0756f3c5db26142b2d03a1add2cb08010e5c1acacd60eaed92b79e1681d0a15c35ba596115d890f2e9a822a40d9a5bea99a9b5b73a2c40b5240050fcfe434e0b00ea20d0c50e9f473f05032043ee9ef9290dd14d6111c4e00e010f012d5a14fc9cd92404c84394bb20400c00a4830cba3024869797a55de3546418544405bc04c7609c26b049543b576755ab91545006c515c5560481aa535ca9e2000a345a08ee6e33170a0462210678230e85c1005011aa2e8fdbe3b1ba40d50c16a5db5171a8a349c82470a99c625,
  0x12736490006b2e94ca23c1c8ac0d8606d52c652cccb40e7f0a602da2cb0a060335045d69f34b7c840f004ed4ca23c1b0ac0f080cda0a40da4e5aa7883b04c820abc57a855d1e56e54992062ace10b4d98a9631681c5763c05b459612d83a6a08aee7c6d6f438570ba83684721573760ed1822e5fcb37da25ea3b4a9f0287f83314e8280309e62696fce8673d76435cc70091bdc4d4114fc9cd92403218dfaa9cdd51a168147719a4b5e86e21232840e1ab3268a0924c120739bb396411591a402e8f9450869416bd16f200a34b6491677331182a81c51681c42055633941ae6382e292d23ead0051a40ee59200a9321ad26fd4baf4d864f0134d4f2ed3b0028d387709e625640c48aabd58071e0265abf1da763f0504c0659cdd2b2b3ec045274624267a4d0500401468b451dcde660a81808024318e56072d83a5b632ee7ca80dc3856a508435bb016d165846a089a56303498d810336824e5a35463b04c7609bc57a795b9d564545a29e20535cc2ea082579b4c2da11c855cdd83ae5fca17c225ea3b4a9f0287f830028d3c8b451dcde66310180484c023f3a44c65641c890b16336888f5841f010018f025abf116f6038e401468a310fe04831558a74140181a4b138c6102a83da5cb208ac8d201747ca28434a0b5e8b790051a5b248b411dccc460aa06091da6072884a06064084bbc06e8d3c3e9f653080081e400400416442302c8aa670091c63b02000063d880b22719444023f3a41c4d641c58cd9272a6107d8f025abf116f624a947a96099440e393f050faf81aa3d40550051a49168a411dce466311180c2a97a1659389c0d26b9f9b4b2cb52bd176ff69c15bf080045a08fa7733124823f9e014fa1d81000e21200c7ae153440584405c4e324722222000a7d47e7483899e51ab20e0d810b19b24e543f4d0cd1cc20fa7834c7812d5f8a37ca2dec495281c727e0a1f52a35448e8aa00a34922d14823b9c8cc62281180c2accd48cb7f28cb05520962029c7d94c6e8d08008f0fa9d9301e400400416442302c8aa670091c63b02000063d880b22719444023f3a41c4d641c58cd87e9a49a5c66886107d3c1a1c025a70563c096afc51be516f624a947a9618a102651038e4fc143eb5401469245a29047739198c450230740c2a9c0e0599f9b614fa2cb2d4af469c15bf080045a08ee66249047f3c0f8180a7d46e382e4305a42ae0051a3d1445222005e349ace2709fa88840a20961f6530800a764c0790010010994462845dbfc010a82331487f3c1607c0c053ea22a80da102aa762a062ace10b45960069291045965899e32f76aed2c1828034aaba4abbca6b642054ec1340c3ceaf1003b94a92411e1e8f441b54f2f705b35bb075cbf912f523a905e83089400a380051a2d047733188a0461f4740c6a84ceaf13bbbd481b4a0614f3449a5e00291c02606931ea286cfa2096276df7fb64d0d736bf4aeca670852f2c69c5d53116307d081561cd903121f9fd601c1601d6b3b18a1e402e7e0a23f6f8ec6df74fa40d50c166b08a976d45c69ab428a349902072091974670a99f252389c20c2a71894880b0700a7e4e8492db248249142642063d0f2f741b5416cd8b9903404,
  0x100ace6e0924b103f0418b0ce626030a4eeee133b6b4f15ea1574795b86cc81328ad5f8bb7fb1e04d3828369d0da8b7046df8436ea6d7a1b2840c9a41bdd11681a402e8f9441ed3421a505af45bcce6ec0096c91988c3f954540c984fcda080082c88596591816a57a1154c8389b8048b20e38c76b19b01280c20fbbceec53a0a00c939689cece590456464952ad5f8c78134e0a009c491dacc489fcf06e15068195a984fcda080082c8846059154ce01216596e31da95e804a01e5e0835cbbceec53a2583052068a00c939694576273b3b2b2e590456461b321254ad3828369d0da8b7046df8436ea6d7a1b2840c9a41bdd11681a402e8f9441ed3421a505af45bcce6ec0096c919894461fca82aac8612f2f49ca9e0266107dde77629d0500613d658f02004b5d8cc4a230fe5415032b31258071005659cdc12496207e0831619cd6afc63c08012d76331288c3f9504e0cace44ea6a1a97153112aae9081541c59a02167b28ac0536676764f2cb21701d5bcf0d2dc850ae1ee73934d0312769d9601c1301967374acac5274625000a3b71091c356820aa124b72c822b231ea596afc5dbfda705004e219066b244fe6e150369d411913e02da2aadd52c635044f00f2d038da052bb299c2168c594f10414fc7ea01ea5946f95dbfda705004ee18ec4a200fe682c13e18795b95d94542e338423469b462ca78820a7f3a19cf5d870090f52ca37caedfed382cfc9c00863b1ac94401fce46e06b4cc06c089667e6ba72a62275350d4b8555d2102a3d4b2edfed3829a5be009dc31d89441200ff3f278ce83016d165843d4b28df23f501a5be555d2a622009dbb128853f9ae9c9f21029d40320a6e042950069fe914fa380100510f867413d0a00d361909ce735beb083f468331e04009c451887f15012800a21a7c829b7500d401a810a53e8e80b68645b35044da602ccfcd2df1fa8274339ebb21ae67fe48e01254c44dee242055a82241b4e7e4e6c92018561a970ea6a2acf503125807167374acace6ea6207e342d69c158f025dbfd6afc51be47a968cd25af433f05194203ec359345049269c36820c69a7c619cc4c06149ea6c329adf5db5ca340e7376a8df0012d92459988c1540c14434f90536ea01a80350214a7d1d016d0c8b66a089b4c0599fbff24a988a102a83699a5be3f504e8673d76435cc70091bdc4d4114fc9cd924030ac352e1d4d4559ea0624b00e1cdd4b39bc685ac48334e0abb7fad5f8a37c8f52c051dc6692d7a19f828e212328407d86b86acc9a2824934e1b410634d3e3b4ec26032565c293bbba0751be396411591a402e8f9450869416bd16f200a34b649166623055030295d946c08b3b2c6b6100218ba54208d0599fb4e06032cb09d69f35044840a20a6cda05500693e8e1ca20640854bcd2ef01ba34f10c2bb299c2168c594f1086b987ea034b7e74339ebb0e01237b89a8226c9227e4e00359a4ba5120ce43406b4cac0a00801d8cc4a200fe5406020ad5186015b86136065f252218301c029e9342241050041b0c2bb299c2168c594f10410550aba3cadc265151be576ff69c1401166b331007f39154113d07ce8666d02cf5d90d731c0246f71350453f,
  0x14a0a51ce36b34ce01239b9e1c2b8593e1b518c995b8230e011b7530d990de718b2383e636fc21b2488492c01247632128803f834146a71b59a670091cdcf0e15c2c9f0da8c64cadc1187008dba986cc86f38c591d0925b64900c00b268a092487cc6df84002490576251007f05171c6d6699c0247373c38570b27c36a31932b70461c0236ea61b324591c6f38c2496d92403002c9a282493042d82cac81892c038b39ba5656c40fb7e10c7812d5f8495287cc67e0a1f61b4e1b534f8ed3b30ce626030a4f536194d648e18f2301907b4d0869416bd46f945bcce6ec0096c90540cc89d4d4352e2a622555d2102a838b34042cf651580a6cd24ec9e59642e03ab79e1a5b83d4b2edfed382802310c85c21d8c84a200fe0a27b9a18d338048e6606bd0d942066a08de718492db248059583e63004922cec64251007f06a38081b33874cb2217c605b27a6c6e9400924599a1e410be466793d343404660803a6565d0e31986b089aae20049210d8641bc3c0a38891cb5871896102a0041a08e024028b73d2a1599b4406921b0226ab88dc12399822f536d08dbb5138b9a185b049001c026b91c2241099443e636fc20012476251007f059585f27a6c8ccecc1006808cba4874cac9a14605ad41146dd4d97200249166b1cc3c608b34042829fb3d953a199580b3f709b0b6bb7fb4e0b3d2680218ec4a200fe0b2da8a7c3321066760f2bb299c2168c594f10410550aba3cadca85b51be5a7059e935f25207008224109944010c76251007f3602cb61921a89f2529f0cc1c029e9342241051c6760f36814aeca67085a31653c41041542ae8f2b72a1821b516e08db75337ba10312769da2c2d580704c068c99567374acac52740e01189406fc21a7055dbfd6afc51be43e6309944fc143ec280a3b7a09dc42479d7c366770d581249910be082a93d36374a84d1d980c8ac8dcb204805def649cdd91f2883da68434a0b5e8b79004b6488c1503022696e1ada90a159c5c70f73b5a9c72cc83002c9a2cec1ea37c9b40a576533842d18b34e0abb7f9e56ea7882082a855d150c0ed3b0980c293a256560924a0624b00e2ce6ec4a001476e212386ad0415396411591ad5f8009c462190883244fe6e15028e24f9d350b389350456f3c34b72142b87b9ce41238b8dad4e06004165b36980ea6a1a9707a965dbfda705004e219067625122803f9b8a82a041803ab9642dd8e58301580a008634974803a1b46860414f866414dcec9ea00d165849f471a822322d8c508a37cb4e0b3d269a4e2352e0f52cf92903804112084ca200863b128803f9b0a80b2d8be475f939a5e4270f011eb0a0e988f8143f83036648b40def64004b648cc460a8186d2cb2d4af43ca346c081aa4a00a37fb6082587d94c20029f4c2764c079001001059108c0b22a99071370091641c718ed633649a5c668802501841f1c025df2e62cac76984a564aa0c06d3a1b516e08dbf0869c158f025abf146f924a947a9618a1026519cdda0f6972c822b234805d1f28a10d282d7a2de4366437ba1b7536bd0d942064d222d03004b648cc461fc540c0c9b40a430615d94ce10b462ca7883e4a4820a8380481894f49a1120ac0380a,
  0x17acd4f31d9cac038b59c3183ec339b1602b37d801c88f3e89d222d8ce1e2ee839b90dcac6c089aa46004fa34d6640250e2169c5d9eca42054ac0e41c40b2c55306d52f33c04cee8c1a0214b3319a45fc2980a707e7f1601c62877e0a1f7669e34e06db2db0cd94e34a7df252070082642089405e8350be1a30400439007d3a0d81a7f6b1a82257a72e5fcd1820021c803e9d0d8681b53806eb4fc08524205405383f3f8b00e3143bf050fbb3105433c19cedbeff6c8bd06a17c4fc9cf929038041321044a0003e9a46c0d4f8550b1741c41a421533619eca0034100743615c6d4e0aa162e838834842a66c33d94566b43e7e6a089a5911b33078081b33c885f2781b268b0415425ae6d69d05373d26c1c94d723cb418051c074c4897aae5fcd1823760ef5851f0287f3e80269248e200e8361502daf538b0b5b4238ce1dbf5239b9c011a87b71acc89fd4a1cc86f08db7538b0b6338739bb67c339db7dae479e934011a6e320d20b640c2577894d8a84347909e8b737bd8401409649de903040cd2235463f8527609c0e6a7979c05b4a80d9a822a5621a58200531d0d8571b3601033488d518fe149d827039a9e5e6a80da9e20820aa162ed210b3d94a562159ad016d1a822696443ea4de11b6ea71616c66931b33328401e02326961b33c885f27b0bd84ef3b14a0612bbc5086945b53368f2d06074c4b97f34608dd83bd6146d69cf49a7c0a1fcfa00a049212803a0d8540b6b885a71767b2908152b03907102cb154c1b54bccf0133ba30680852ccc66917f0a6029c1fa8274339fb8606db2db0d42f868c10013c401f4e86d1b34dda72c34f8670c15cedbf0b6e35c8f3d268021cda641a416c8174855d1fc851ed6878c44058031d52efe919345554e0124e064e5ac4de4b139138e3f081523b6705b42364e00a0cd2591c83220089b9bb103eb20e30ce6b1890980c802b0a51c953e82936ed6431e04b57e002487f151f63ee21223b66e5ac4d6fb0815518e505b45006945b9c985f23afbc84f43bc3d6c72a184a6f54c1b53cfa280309ce6c20fbbe5cc595cb418c7813de17518741c94e15311016472202936495280248953f8a8fa2f93dce475fa20d1e427a1de1eb63950c2537aa097e983641c4e9e7d59070500658cd84e7349a5d841f1c025df2e62cac76984a26e5a0c1ea596afc63c09ef0ba8c39dac800490fe2a0526c5f27b9c8ebf441a3c84f43bc3d6c72a184a6f54c1b504e54f3ebbceec53a0a00d47ae09ced2d063de17518700248ed3f8a991124013e83778ece6503058072577b59cde9c366207e9a7c9a9e5867313018528e968316afc63c0aa30e00491d8943f8a8149b8c2182d101622639131f4785c0400486e115b680c754a64380b70727c14b8071c9254a8b7b002813492471d894401fc144f15c2c9f0da8b70470f73b6ea672ccc59051932b30401c02326961b33c885f27b9c26d5441a50ed2cba307cc6df844ec9808008353600a04920eec4a200fe0a278fa259a02000063a7016e102a038e492a50052a813483410fe0a645ce8834930be876991d2e0c2a641aa124b829700140923b128803f834149b0c25e5e93953c04cc20fbbceec53a001d8c6,
  0x194a3eb7441a5071b07250028d42923b9c88c3e82f1e640d0122ccd0f9a59b47930be102a91dc60b680e9898b01839280146a0c91dc8c3e82f1a34a0da28b294805e082547c7dc42470a98880b24914180100509c88c23028118c1ad2eff49b64e06512164d64911908028d368a237137fa50d67032a4db26b24890b118d2888f40400038f001469b451ca041e0ba3f6f8ec6e90354305a976d45c68014690455111a0510d024150bf4a93c19848053b2603c8011280bd06009f1f47c09c4044d2d935b09fc292c03a07352db19501b53b310b145a07163366107d8f2c80a492c181a0214af149bb8668b3a608aec75b075773e36b7966fb5cbf98b0168c10f8143f9f4012487a506c2ac10859f1569b3100152d03907102cb1400d053a10accc381c2c33f27031ab05b42364f4081c985f23accb4183b4aa85f0c580bd61517a9b6846dfa93760e7c0a1fcfa00a34921eee660d8540ac240e8368930be087091d659b4a8d0b632e9385867e4e0600417830490c880b84d6092a8968308ea47ac2a2f536d08dbf526ec1cf8143f9f4012487b946c2ac1d66442f66d2a4f038d4fe836864d16082a83929ae4796831bb077ac28f8143f9f4012487c20540bc1d66442f66d2a4f038d4fe836864d16082a84d61c8aa8a2ba4132a3df51b249a35e0e4a6b91c15828ece5031258070aabd5ace1e0266307ddb2d61ca9248c968300a381da5512f559bed8b016ec1deb0a3e050fe7d779dc500613d68012487a50e8361560a0741b44985f043848eb2cda54685b19749c2c33f27030020921910164954393052d0611d48f58545ea6da11b7ea4dd839f0287f3e802490f7724c6c2a0560a072617d06d123acc104acda5388491a16b854d19749101670b09248a0cc023eef2d0611d48f58545ea6da11b7ea4dd839f0287f3e802490f7739126361502b048c1a020ec1319b40f2f04b0600094491d07436465f68cd59a6cd1b27a040e4c2f91d659bb296830769550be18b017ac2a2f536d08dbf526ec1e0a4972aa0900b2290c100123a90f8143f9f4012487bb91c2a0602b013290aba8f6b880b22aaa46c79c02489c89c71f028e112f52aaf5e02676cb50312580716b386307d872a62c0566fb003b9c893479f6efb247a45caa82402c8a43040041b6138ba6302d8dd29995a8bd4db4236fd4a1cac05b5c6e8a1e0263b3940c48eaee1ca5d601c490616b384bcb18c1f9a9e586731da548ea459bed8b016ec1cf8143f9f401244a0a84f5a2e9a53f3f270021e7d380d81b61381c0ba694fcfc9c0c0082486440592550e448a3b6705b4502072617c8eb32d0611d48f5851f0287f3ecd4f2009243d98361509c155a9fb5e871b33328401e02326961b33874c4dd83802470f661f6b34b6427236660f0103667910be4f0366eca83b347a45caa82402c8a43040041a7f968303a6223a91eb0a05b5e3b3940c49601c5ace18c1f619cd8b0159becf8143f9f66a79004921c741b0a84eac6e4285668a74370c6d70b6ea73e43c585a73723604519a4b5e86ca103548c008d43998c8401f4e83604a705d215747f2147b5a1e311016455554bbfa464c8d8f00c753819380493792c4e44e38f8147089,
  0x11c225ea00a14d2391083331948c401f4a82ac1844dac335b5a1f3f34b20b40e2bb2a36662cb2d9c210f011a71764d2c366742056442f40c4a4f0358072829b7ac29bb0768c1172fe59bed12f50e9880a383e050fe7d96831ae478392801349247168a4410a817825a9d1ae504f51ab40a2ac8676ef97250ae009b4916a92460a8aa3c7263e2b1a028e112f53e050fe7d77cb92857a1eba5a0c0051a6d2490230540bad2e100d72827a6b7d8edb9df2e1ba34f0133bbbd28570051e49203a0a816d700824860d3f910170fc192550e4554505913912382e919320570755ace064504f4d6fb11b5d18aa37ad0147047521f0287f3ebbe5c942bc8676009b4916a92460a814554eb98b43ec43f8533f70c0db66c2ac3eee69c8c0668a60da961e80992a5e6555b9e02675c102318e51e45634051c11d48897aacdf6d1821f0287f3e9dddeef97250af43d74b418858a4867600a34da48b5460d8540a2aa75cc5a1f621fc299fb8606db361561f7734e4602921a0214af119a2da3043e050fe7d77cb928570051a85248a39118843a8d85409c1319501b2d0394ecc2bb1cb2c25b074d4115dcf8dade5cbf9a3040043d48843e9a2eec65406cb40e53b30aec75b074b2c25dcf8d41187154d2b19ea84800a36b8486a29f620118c728f22b1aa3a787e9a52bc4a2b54f06866d03a04e069351a40f28d028e0769523a9112f550be172fe68c10f8143f9f4eeef77cb92857a1eba5a0c42c52433b004da48b5492306e2a055681a535f9557b1e173c04d1db73b6b800a3c81dc504f319501b2d0394ecc2bb1d6c1d2cb09773e350461c5552840d2b18095e7aa174a78800a36b8486a29f620118c05e3e87ae46e25ca3c8ac6a433b42c51681ca3d71633676239841f63cb12c181fa69269719a213c1a1c026069351a40f28d1ea286d779b9e9de77140184f5a968300a381da548ea444bd542f859bed72fe62c05a3043e050fe7d00491282a2b99a34c80f011934b0d99e442f93c0e838d3453a8f7d46c90dad39a35e7a4d055dceaee490612f2c6307e3b3961cd90312580716b9287e0a5a0c0e98966fb62c05bb077ac28f8143f9f5de77140184f5a004912836155dccd1a4e07808c9a586ccf2217c9e074193a3326cdd923eeee554120164521820032d06074c447523d6140d3f9d5dc7c0a1fcfa555ebc04ced96bbcee009243926801b0a8520abbaba4132a3df668329cc9920178aaa80a3844bd566fb779de6e7a003911c8c401f4a829c9a75cc5a1f621fc299fb8606db36154d39104630178fa1eb91b89728f22b1a80a48680852bc4668b3a2328f5c49ca9d88e6107e433b63ce10b14968300a381da548ea444bd58b0168c10f8143f9f5de779b9e8500613d6a1f82004916a941b0ab2571a00d2442fa2daa4e69846903c0464d2036648b1559b446c08a32e96bb8d6ec738350acd62cb08d4110e98972fe62c05aa4682926764c06908240207900118c05e3c8ea4089400146a1492290e77391187d361a0ab355406e042953b31fed92bb040100682910869c8844d2c136b6caccc810a54ccf7f96882a173a753e9a9e0cc7d8868c1202921a022764c004f9087d3c1a86c3204e402e91,
  0x166eca1f8072aa11f282402e84282290c100106d4a36660f011934b0d99c6e8d910bcf01393c0d02b83aad6832748c98a09e46156703290cee6e7a5a070500658cd9272a139ce236b9adf65a0c3bbbc0a380e9888ea459bedeb0a3e050fe7d2aaf52f2f78099df2e4a15e4a8076d700147618a814559fb5dc70e429c1fadd8380234ec64259007d2a036a400028f8063a890b1c0248ac8dcb2071895201782da11b2747c9680349b0ca8b799cdda583095dee9c36a69f04c0694d8852747909d881fa8c39ef0b63c0892a5038e4fc143ed4987365820287727ad82236b9adf40147928a814801b534f951be0980d2cd98a4f48f91500693619448594594ce64d1591a40500800834fe97963183f4f86b1602475201470edae446d735beb2e9943b920624c39b2c10000a3c94fa2a0554914363f8f01275770e52e920c2565cee133c57a5442c3e7f1ba533040c9a135044d7719c1fad9240ed2add83801d8ca4b200fa0d3fd861c7f1ba2878093abb87297490612b2e77099e2bd2a1747695003b12c803e9c01afd0aa1622835caa0365206a95e2515a9d0267777a5030a79a24d2f00148e012ff6cc0d2679468f514682e8dac30e428ed2b3f270012c803e9c0a80d2e844d2d936bf4d6d67f0a4aeca80cd19c215306da71754c45081541ae4a40d52bc4a2b53a04ceeef4a0607e9a49a5d3c1a1c026069351a40f28d1ea286c851da5542f85cbf9a304004392c803e9501a85089b5866b6b1681c576516596ce10b4e2e840aa0d725206a95e2515a9a53e743fae5fcd1820021c803e9506c0d428819b4a64d0a342d6a08a2f538cba5aee36d08ce1616fd4a1c7f6c9201801048a06e8d3c04d232640ae0eab53bbbe703228279288e9b9e9de77140184e736107e433b63ce1681c6ec1d8b0159bec8ea4028e0f8143f81ddb5c88dae6b7d65d3287720051e4ab015029002a84daa0f57a20d1c424a0c9dc31e460a1caa82402e0a492290c0142882408c09020a0591391455548e0b80220e448230082801044a60f203e8500800bf6ce0d274fb2af9428b00f3d508bd004051c052434040dd1a787a3fe66a4c94168ad5a13232833440e0123b4c2511cef3b8a00c939509ce6c20fb166e8389c5cc8b20e06808c7812d5f8a37c8f52c314207cc61328874d0cba60024aec581fc540a03e4e165938b8dac226c92018010493274336fc20013e9e459dcd449208fe3205656951a16b30e119749c3253fca96596d3828022d0452208fe320564b250b2cb7e10009f45948823f9c0659205104b03f1bbeca701490400434044ec980f200dd1a08009e0da43510349c13288c508a37c8027ea43f960640aca9b4b2cb52bd0f28d1b0206a92800dc7c0a20961f74f9d931ad8704004e6ed21a881a4e9f64e165938ba6302d8dd29982018a1146f969c15bf0800459dcca64249047f1902b28c235044b05e34b7e74339ea84dadb2028e042980a4868081ba34f0f47fccd499251be576ff004fa14ee49208fe701964d2500518d01041508dd1b3c199e0dd3b6fbfdb2682f16596a37caedfed3828027d0a52208fe70196480c29c989c628f914b1371216500691555516d4e5ac4205505a2b204005,
  0x1789e0545576d71028e5abf00147821fc169e1747e7521602c8385406ac624515c476dc535e3b84cf13c0a8aaedae0028eb440a380c293a09c62c4a04e6ed15554b3668d93a3e3e051dd0068e212516d4e5ac3368908153604505a2b5684c84db854d43b911017243e9254a7e0a1f51d072535c8e4722028aaedae4d6fa00a38a8aaed9f200e587a0da2302d820aa374a84d1d982065d322e640d0103a68921f43e6300419d8d6641fc549b5ca0b045206a95e2515a9d1fb0f9f9a5911b3307808555eb26961b33bc04d2217bbe5d2781d0536942bcb419254f25e58c60fb0e6c81892c038b5473d614dd83b1602b37da25ea1d3101470edae476dd35beb5c8f07254f49a0a2a8028e7d152393d0f9f9a5911ba533040c9a2c105509b551069414dcb6f837455406c7577534f8920c0980c95970a4eeee133c57a546bd0ee4cba63b6b91db74d6fad723c1c953d26828aa051c0ed2a897ab760f4f86a062497963183ec39b2c038b5472cdf6c5808028f253e8a93c1136b0cd6d62d038aeca2cb2d9c2169c5d081541ae4a40d52bc4a2b53a3f61f3f34b2193426a08a374a6cd1198d76b91e7a4d0515572fe68c11bb0740c492f2c6307d8736580716a8e59bed8b010051e4a7d2a0a9ae9e1ba287695004f21c96401f4e8687edaa8834840aa832782d15198364082236b8edba6b7d83928145540c49601c5aa3966fb65d3287720051e4acc3e95054d70c255de934b9d82638049e51a3d450012c741d0dd154e36b4c013c87200fa74340d93d4e34b221f3f8dd29982064d16082a84daa883436b4e877265d306e8da0a6e48d73c04e5b7640ae0eab53bbbe703228279288e9b9e9de77140184e736107e433b63ce1db5c8edba6b7d6b91e0e4a9e9341455028e112f562c05bb070051d6a7d1523a24b00e200feb59c25e58b37d801d8ca639f41a9cc9a0e2633442c8383804ac66c93950ed30c20fa511cef3bb14e8280309cf94c1b42cb34fbd9c5d32a184605b2dbcca6c51ba545cc9441a3c84ecc100680943b93d6c0cba6074d1243ed461cf785b7e10c7812d5f83d4b07cc600a04f9d8c83f8a9015966d2a442f8d54a4f0364d0a829b6a08a0f466bb8e1c85651fce0fd6c920189c40c49601c5ace18c1f619552f2f2aaf5e0267ac2966fb44bd40a3877cb98b2b3e05128573f9f65a0c92a01db5c8edba6b7d0051c540a2aa721f8064d2e442f93c0e83b347c98100188dae6b7d96831df2e4a15deb0a3e050fe7d92a00014715030149c10b3d94d38b959ac840a9a822835c9a5b852069b5c30a159456b3e43c3558744e35e86ca102e5fcd1821557af0133be5cedae20624b00e2d670c60fb0caac595a50aeb37db548ccdd939550480591486475246ccc1e0206ccf2217c9e0741d9a3e4d11b5cd6faf5854b4181d311f0287f3ec950000a3c39902a050253923480a2282ca1ca22722028e08ea4004411e7d04c9b0cdba99cdc91616b604519a4b5e86008d435a8cb642b24c90144e06543944dcf48ed90a00ccc4e09d5837469e02711b5cd6fa77778147081892c038b59c3183ec32ab1656942bacdf6e55412016452191d487c0a1fcfb25400028f1a87320e82a05025389c,
  0x17c0016a9e411f4ac404f6ce5b7ca063aa03647a469a7c9a9e69f0d72aa0900b23a900108711f48827052382269c89b5c2a578c05253ec81d11834040dd20a20d27d343e0510d02fd2a048053b2603c8008009adc0415082c9b3c4f036a433682162879782d038960c2c66c93953083ed18231602b37da85f03b4a8bd0611281f0287f472565cee133c4f0c73a8a8aaedae0028e55091cdda7171cf866d6114ec98d523020020b254185509a3b6688cc1032e992417c9cd21e02326906f7406cc9164f074c523afbc84ef7b24b06129bd5306d4f86d44fd2bbacd865393d8a8ab35bebd6147c0a1fd1d05a0036a400a3cf13c2a8392a13470500598b30493274d438ba6302d8dd55bc236dd42142b86b74d41136dae1e9e34ac6076753c41056150be1bb0719b40f2f04b0612b2e77099e27876d71272a6107d8b01639d454551da54f8143fa3a0b4006d4801479e4593c4a050060c2a0493213479d0cd98619fb85bb073e050fe8e82d001b520051e791636dade2a40d9d118a99a8dd2695973b84cf13c3b6b83b4aa4e54c20fb16027c0a1fd1cc73a8a8aa00a3c0d4d67089b5c26b6a4f8673b2602002717482c950f4f4605b06151a5291ba54268ecf8ab3152800aa4e54858a2d038b19b3083ec580b1cea2a2aacdf67c0a1fd1d05a0036a400a3cf22c82b085d1b2748c82803472092876971d5dc2a6830a8880b8492c924547c948ea4a2de6583094dea9836a7c34f8143fa3aa27e95dd66c329c9ec54559adf60b400051c1b52091c5cc6f7143056d41143eeed9241a582a50803152566640668838829a813da742ea0da11b7eab1a169ccc119a4b5e871732328401a023369a1f34c985f2597d06d0c9a2824921d3134608dd83a1628b40e2c66cb37d8cda079782583095973b84cf13c3b6b893953083ec580b1cea3b4ac8ebef213bdec92c184a6f54c1b53e1b513f4aeeb36194e4f62a2acd6faf5851f0287f470028f05a01c6124b6c920dc1206004e2ec05934013d92320e41e04538673b75cfdc26e091b02271731adbb0c15c3d3c69a01ccc0d7a1c2ea0da11b7eab1a16c6692ca103369ac9a2c5cc81a0207cd32617c965f41b448ebef213bdec92c184a6f54c1b53e1b513f4aeeb36194e4f62a2acd6faf585074c4dd839f0287f470028f3c82a9a80b23a2301a4e1ba4e7c33812c676df50be172fe6ec1c66d03cbc12c184acb9dc26789e1db5c49ca9841f62c058e7515154769566d362e640d0103e690e988f8143fa3801479e49d4c69a036a001035045497742c51681c58cd966fb19b40f2f04b0612b2e77099e27876d71272a6107d8b01639d454551da54f8143fa38dade0051e1e684f1724b2fa0da2089e40a39ef0b5abf12b2e77099e27876d7257759b0ca727b151566b7d0051cfe8e2b028b80092415d894401fcb83096de65362a20d1e427a1dc9eb600050255257b4bc6129b14b6f2f213d1068f5b050ed32427c18b74193b863c8c0ba45aee31282d3d11b5c76dc95973b84cf13c3b6b88f92caeeb36194e4f62a2acd6fa071c9254af785a051cb57e0028f043fa7800051f00c751216380491591b9640008838922066bd1e102a6607a0e4a4acb9dc26,
  0x1773562aaa4fa691b1e1f029c02421a05caa87e950900b090098b0150be112f523a90769517a0c2250028e082a135b801e402290e764c66d001001059368e55004f62d04711f41976089a7226d70c05253ec80d0107978295e23345a1714960c1d118b19b24e543b4ab4608009030d287d351486c09b7640f2f019a2d0b8a4b060e88c58cd9272a6107d8e75150192b2e29af052777736e42ae8aaa91b1e1ba41c02451069caa84fa68900b1f6204e8e62c0542f844bd48ea41da540a383e050fe899fd01c757830aa134705934d6e02290e8e55004f62d0466826812d49341d82619641e2bd42ae8f2b72a278d6e01da55fe5a73a746e90510693e9a1f62142f8004fa7b20771f44c096db6e042936046033434b054c1b2b27953b941ae4eeb652c3ca4b4404c882a135b8166fb1ba41441a50be28e55004f640fe77278fa54132780c2b3c0a4e8f0133103eed96b0e5492b589ebcef6c95574840aa061ea465960bc6944ca6c4f213a0eb8f5b042cb324415461cf785b7e10d382b1e04bb7f87cc671760027d3d8b3899a7f44a6128181d0252ef01ca20f0f41964c7a96004fa14ee52a49047f385ac612bbdcb6ed4e1b4e2634d3e51caa00a84a1dc27af54a3abea50d4a00da4d74a6bca3954012577b88fe546ca2064a31c02602921da24686b7fb6482a17dd987a9651be4013d92b88fe6944a0a4a6b1aa3d401a51be43e633f050fb404fa68d0111f028dae121a8882a135b81f76684d1c013f9ec59c4cd22500123b4c0e510940c0c81097780dd1a7835bbece93953083ec59bac838b1af20eb83d4b2d5f8c7810024afa711fcd23435b2cb06b52bd1a705003e9dc92411fcf06935b2cb06b52c3d001542e2a43703cbc294354b062935d4acb8a6bc69c15272a6107d8b37590716afc63c0a8e55003e9deb0411fcd36765960d6a57a1e5e0960c255303a048e51032ca02c9afbb30f52cd3828027b16773299092411fcd361184aef72dbb5386d3898d34f826030aebcefaed206a293a52ea4c40fc7672c39b31e0551874a6c4f213bde16f5b020eb9472a8024afa712c4fe69af32cb06b52bd1272d3cbc1d8264b6c1e27869c1400fa77309047f348aebc3095dee5b76a70da7131a69f04c06159e1e02676aeca00d2ab02402e8fdbddf5da40d69752149d1881f8ece5873658071671329ae56afc63c0aa30e94d89e4277bc2deb60a395401257120cff5cbacaa5f36c4d064e8c0ba3e44916bc4859118c2182c898e4785d21b8456da071ca2decf785d1caa00a5c9638e23fd4a5c940c3b96897781556e7867a4e54c20fb1e70b40e2c680a78814d72824f09d1d2157455548d8f38048374839550a20d12016c580acdf6a17c225ea47520ed2a051c02c9a9f4d0f81443511054257609a0226d709adc1472a8027f3d84388fa44a033c66d0002993c923c100743667b3c66d049cb4f2b776098a8b478d79de77a50d45006a4dbc56758f0b98c1f8ece58736a39540120622c54c9e291007436135000c2b3a8a4eec60fbb960c39b2c038b54f2cdf6c580d1caa0090279047d2b1004c9e678cda07979aa03693952961ec20fa002aa76631e70858a0ed2ac580b4608374828834a1,
  0x1ba23f0b28184aec72dbca4652f413d1068f3afd0ed32217c185527a6c268ecc98020020d4e20e2cd010b3d9456029b02341431a5b9393dc28562a3ec36a32534370461c023de16df8434e0abb7fad5f88b7b07cc60b269adc01b3232690dba9c3dcf3f769c8246f74458a8717651caa009ec10fe9c0695574515da102aec3520624b00e14d7eb39ba56571e803120c898c8147d1216456db4a1ad26fd1190cd8648c0bcd6e88fc2ca0612bb1bd04ef3afc885f2dbca465327a6d1068cc1050ed2cba3418550925a2decb57e3de17393d8a8fb472a802812482321047f06829397da50d50c16a4dbd131c8f0ba42c02a034a6b9413e9272d28aecf2f0760992db0789e0555e149d1881f8ece5873658071678077d9e165966a25bf0863c096afc45bd8fc143ea06876965d1a0c2a718967e4e8492c924506150164d38bb1f766a3954013d8b410a97a940c2983696de6a27ea20d05406a0c9e5775149e918d29b0f22b1a909744e5a72091c2a62202e9f0d44bd48ea4028e09245a3954014271328fa7006a0658c60fa58bac39b20624b00e2d67655602cdf6c580802427d38034ba9c6307dda76619cd8b0100328fa270696af92cd9d406d401a534f9353cd0ee42603490ae2b3ab183ec3b7486e14a1ad26ba959714d78293bbb8b43748288349f4d0f8144340bf4a8120153e1ac580a85f02f41844a07c0a516d47f52c20544812c1eae8f8fb8ac13b2603c80080082c9a41509adc1472a8027b1682030a9309fb84366736046442f37b94d2dc93c0e149d96830565a92dca8434a0c9d18d535b81aa4666d028b6a840aa0f570e988769562c05eb0a1ba41441a4fa687c0a21a05fa54090082250079005e839d930100120a8542f83e050fea524095c560059368e55004f62d0477030b41c5a969633676099841f789e18e7559bed8b01004f5dc7d15824b4ac8d99994200f011934b0d99e442f860ae4f0387e125a0ca3954014092429e8ee6a3306c2a0e0293acc2bb054ccf34044f2b736b84a89e9f36e433b42c50d6e01da55a3047f969ce9d1ba41441a4fa687c0a21a05fa54090082250079005e839d93082a150be04e7649cb4013d773b56a7d0496afb4a1aa182d49b7a26391e1748580540694d72827d24e5a515d9e5e0ec1325b60f13c0aabc293a3103f1d9cb0e6cb00e2cf00efb3c2cb2df8431e04b57e22dec7e0a1f6ec71763eecccda0020020b26d1caa009ec5a08e2065804ef3b13d6c128af490fa26033de175187001dc7f150a2bc9749230700900250e83c1d0db06a37fcce029252648680819a2070091da6128184bbc06e8d3c3e9272a6107d8b3741c4c164d20a85f7661ea5946f963c08013d8b411dccc599ff005e9fb84b2cb360454b0f34d9d001541c4d0b8a5907163398e0ba3f1c440590f7d90dc29435a4d74a6bc05934d6e038bb1f76645bd96afc5dbfda705a3954013d85411dee2661fece2f93dce474ba20d19020a1da597468316e8327708e91817010011f22028fa4b5248b5e242c8ec6e2318038e492a58adb4014b8238998873f82afa34a2daa83b3a1dc91e918423a5a319a9e648571301856756307d876e1ba412b2e29af0527790ab9441a,
  0x19fb0e6c818935dc6b00e1c0badd83b1602b37d95580b59d802431a641f41a54458cb2874099e5e0835c9dd6c960c1481b173224e5a515d86808ec4007cc61d3432e9800a04fa4aee64250fe54150289a5e34d84b2cb52dad07135907163366107d272d629d1df5d762005006a40d4567ba5db670328a6266b244605d1f1f139f216597122698368b9929f7b9bdd598200d012552f65d303a68920f92329a20d286a1a8c39ef0b6fc21a70563c0976ff5abf03e633f050fa879f9381801a0da1934504926085438bb0164da3954013d1f034aaba28aed0815761a9031258070a6bf59cdd2b2b8f401890644c640a3e890b22b6da50d6937e41c5a6c3288c85a0219add1181767b2a503047e14ac9c95d8e1b517a09db82379d7db75387b9e727b910be2c9e39538547d64d14180104924164d0f98d16f65abf1a7056fc21ef0b3f050fa8748ca64f7396de68834a1a868368821528e55004f6483e0695574515da102aec3520624b00e14d7eb39ba56571e803120c898c8147d1216456db4a1ad26fd36194d6491190a302e9150a0e2cd010b3d94564e436a2dc11b6ea7164f43dcf393d9ca9c2a3ec96e48f943268a0c0082493042a02c9a1f31a2decb57e34e0adf841f8287d43d1caa00a1cf5420d2aae8a2bb29afd0815761aa3d0040c49131958072242c59cdd2b2b888f58906010000a3b710922b2372c81c35606004164d038e516f65abf10716680859eca2b2721b516e08db7538b279bf0887b9ce54e64d143e6304926085469c14fc143ea1e8e55004f6489150d2594208c0b59a828dba8e54e64d143e633f050fa87049260854004f649164f044d2dc36816142b35b8176ff3f050fa87004f61d0c2b2735d424e23713374ecb6c8f613bcebf2217c9cd21e0206cc91616c6dd472091bf3125a646692ca43c5635212ed3e1af585225ea1d311c5d8c9a2c24960c0082493042a02c9b472a8027a7d43cb9dd314a15c4c06159faa0369cdfe9b7aa50d65030a4dfa5775149ea8e550053a6f2c92277188dc4b9478051c11d49158d484ba0c0082493042a02c9a7176225eb472a802853d9b1f53836a6deaa27e940c0540695dd4527a9b625181796de52329a20d2869c47c7dc48793d344e5a660819345a0da1eb0aa7c362b1a90974180104926085405934e2ec44bd68e55004f5947d43eb91b899b9e85006159faa036a6dea503096d91ec2779d7e442f95de24b72a3954014ea1c9a28f4132706129bd4b6c94c1b3d84f513f3cebe2a034885e293d4aef125b94d8794240b9048e1ab01470f58553e1b158d484ba7176225ea272d03002092482c9b27a6b3040c9a2c10a9472a8027ae2651f50e81a1da59746830a9c6258492c92450600412543e050fe9c05934e2ec004f608540fb1ceac3b70a80c959714d78293bbb9b72157455548d8f38048274738eaf06150dd2109a3a8834cc10395509f4d32e8648058fb10d643914860b269adc0c9a446dd53f769c8246f74458a87176014704752225eaa17c316027c0a1fd39472a8027b04049501a555d14576840abb09e81892c038535fc7636b39ba56571e802182cc48322632051f4485915b6d286b49bf4464336192302f35,
  0x13822e5f2bbad064f361e231a51503814707c0a1fc9b472a8024af672b210b759b0f2552f72092836870d5a2a07028e0f8143f9368e55004960af671320d0ba2a36508157721d030f9fa15484d41d71c68985964e2e98c0b62e640d011ef0b6fc203e630e9a2374a66081974c00495907f26e2518179bdd52329954be8834a0da2082a83d5d1f1fa1dca134766081974c8a81e8e5500495ece364226d693400027d0a77295047f3821d30940c0e81297780e510787a0cb2893403bdb2e312c1492080082c8ed6c39cdda0d270f52c4952c605b1732068081f31874d11ba533040cba615574840aa061ea4268027f2564208fe8512b89b305249556e08009e0da0b23b5b0e73768349d3e2f3b89a59659254abb7fb4e0b0b2c9c5d31816c6e94cc1032e98df8445cc81a0207cc61d340024ac852208fe4d6f9a0bd3a19cf47c009f42974702c178dc682f4fcda797825830954c0e81239440cb280b26a4d003d4b2edff0b2c9c5d31816c6e94cc1032e98df8445cc81a0207cc61d3416596d3828024aee64291047f269b8d05e9f9b4b2cb52bd0f2f04b0612a981d024728819651268005936165938ba6302d8b990340441d71bf0869c1576ff1ea583e633f050fa6a71c7d1c174681ddf5da40d6976d48c8c3a688dd29982065d328e55004962ac803d785678149d1e0266207ddb2d61ca98f02003b9267f405ad48cb49cb4b05e7609a7eed789e0e58734b20544d6b91d76ff69c15bb5485964e2e98c0b5bf088b99034040f98c011a77321047f0e02c9ac336044b40e35b58aeca2cb2d9c2169c5d081541ae4a40d52bc4a2b53a3f52f2c87cfd8c1f34b21ae4761cd9031205005601c04c981a545acecaac0888f6411a01001bb0768c118b015cbf966fb44bd40a38038fe7a3ea3954011a8ab211e7d3530cd8112d038d6d62bb28b2cb67085a7174205506b9290354af128ad4e8fd4bcb18c1f61cd90312580716b3b2ab021f3f34b22411a6ec1da30462c0572fe59bed12f53e050fe4d6b91c1407159ee70329ac903a688dd29982065d31df5d9bdfa9035a5db67a3ea395401258ab211a0765a96d6582f20e273f769a5910b2cac83872c3b76a87174ac66d1816b083f173224e5ac53a06808ec4d8a2bcdf8434e0ac7812edfeb57e07cc6d723c1c94008d3b9907f15070164d36a95e87978258305961255306a088e81269358e51035478cb28a00d24e549f4d3083e3e05314e8412c20eb828af31e04a37c8f52c31421f8287d52118171774125506e093904873769b5c2435138eaefba79c5c73e19c1854d6114ec990524b548c4521820020d03b668909a3b3040cba63bebae18f0acf738194d64937bf5206b4bb6cf47d472a8024b1564234140765a96d6582f42cb27174c605a8389c5cc8b20e068089396b7e10d382aedfeb57e07cc6ec039f828b19c9f5eb1c172223521269a5bf3a19cfc9c1d3446e94cc1032e98efaec7edf41938acf738194d64937bf5206b4bb6d1cab3d1f0024b15642341a0a03e50668841ae47009290362e641da61272d28aec34044a135d8801ea583e633f050fa542ab003a688dd29982065d327e4e005024b2177320540d05136589642b183f0f,
  0x149a8d2100080d918336824e54c20fb1cea2a0309cf8a4451e4fe755a9401a5537d0ee509a3c6e94cc1032e9915038ed2aa17c316027c0a1fc9a293b94d7895974f47c0092bbdc4c837e30164a46c9e0c2aa00d1ca85829a28b797bd92877284d1d982065d308ea43e050fe4d004b64ae264020d17c96266a0360696a9a7ca1dca13478dd29982065d322a07a7c34f8143f935488a3c9fca00d2a9bca6bc00495dee26409cf8fd87cfcd2c86b91c1401048a223214605d2329a20d283b396df11f25a80da6c32a69f26a791301856756307d872a069fd248c4bbc06e8da1dca374a66081974c028e0769523a918b016ec1e9f0d3e050fe4d149dd2b2e9cdfe9435a4d74eab540ae1dabb9e8fa8e5500495dec83c944fe9419b40e2e349ca9ac226107e764c6a9198e75046305406059284e7c46c9e0c2aa60da803472a160a68a8df28b797bd92588a42c45501b53bc8ec13a1dc9b34484d1d982065d30769523a918b01a7c34f8143f93452773aad4a00d2a9bca6bc00495dee264290f08a00824500b64446426808a302e6b6d246530014d1068ffc09b5a6394bd07663745248308f92a5e5936193183f353cb0ce626030ad3c0d4e50ee4d9a24268f1ba533040cba64540e051c0ed2a475231602dd839f0287f268a4ee95974e6ff4a1ad26ba815c21623039aaa036a7791d826755a9401a553794d793d1f51caa0096495dee264290f08a641a0220a009ad8409141601d119096d8c8c0b95db06d69aa03691948dd14a737d106881891d5dd41d9ac038920c23e4ab59c25e5936193183f353cb0ce626030ad3ca54c835392db23d936855d1e56f43b93668909a3c6e94cc1032e991503814703b4a91d48b37db1602dd839f0287f268a4ee535e2565d39bfd286b49aecf47d472a8024aef71320aa6f719c128d6114ec98d523020020b254185505ab38048e51e4deeb2a180cda129bd24e554c1b3083f513f31cea051c0ed2ac580d3e1b472a802591484389b0a4421f4f02b06278612bbaca6f5361e5306ce412544fce1530a80c440589cb4492281470475253e1b472a802591471328fa2806a71fb0f9f9a590d723828020914446428c0ba4653441a507668f92cd865353c8980c2b3aa5d32c60f8f012c3950e52e924e014703b4a91d48c580b760e293bce6ff4a1ad26ba7578a061f3d1f51caa00a14b23514843bdc4c8529f4f00c4c891ca3c70d5a6f75820aa54308392a537a05006983604e22a27e9fb845406360447e9a139ccd2b14f068d6da6107e069351a42001063cb06c8c19b412c18028e0769550be18b01a7c3452774acb8eaf1a39567a3e004b2290877b894a923e9e0189c589a02303499adb436c1c00207578a91283d4c8cda0960c24e54c20fb1cea2a0309d1c6d709c5c73e19b58453b263548c08c62363c455338048e54282c950615414d143b93668909a3b3040cba60ed2a4752285f0c5809f0287f268a4ee95971e56e855d4f47c0092bd9dee26415536d4350461f7734ac607355406d42f836b867c3353c41048b9e8f8013a52210fa7019250226b6a43eee694a24e54c20fb1e70b40e33e2ab1892961e800aacdf6c5809b5c33e19cf47c009d211047d,
  0x10049612cc620681035490dd1b00519e1f4ef6c95574840abfe668187a932505a2c5e90c803a8df27e0a1f4500092be9c4cc492088032050fe0d151b1f8287d1451caa0092b918804180b637558cba5bc2338049b75037b96142b87ddd4a1086b7602da35044d2b181a4ce6e41b231b0223aac9ae4753c4066d00513504a93cbc10b8a5a0712c1858cd9272a6107d8e75150184e31a00d0da61a2da99b470692e105a728fd2b2e29af05277770c242ae8a8a1bb0762c0572fe59bed42f844bd47695a1dc9ab4282d162f486401e7a3ea395401253e8a3672d18a3d23353ca364e00a0c11c8cc3e89c62b134046069335b686c8c80040eaf152250e2e36b089b3446613466d03cbc10b8a5a0712c1858cd9272a36b85841f9f0cd8e759d930540606914118c13a38900b46c788aa670091c7570592a0c2aa1dc9ab4282d162f486401c769523a9142f859bed8b0190ab912f5149dca6bc4acb9dc308a8a1ca3f9e8fa8e5500496107d2d4414cd1412a4225017a0c769550be172fe62c05bb079e8f80116662d5247d3c030144d4e4b6f20c00d1068e3ab82c940921d064f0615110168c69426b0495432e9943b94168ac8038147047520a4eeee18454500092b94fa3f71b58447040b64900c00b8eae0b254185509ac3906c09144447a020024646071fb2e9943b93568505a2b200e051c11d480092c54fa28b542055441a41eaf4193b88488c5550ee505a2b200ee11d00800071f8024b15720106cd566d101a486c00c118c058d9cad246c9e812f7bd92583095dd66c4d139ce42aea1dca0b458bd219007028e0769523a9112f550be166fb62c069f0da395401258a3b8fa306ab36880d243600608c602c6c8dc4b947943b94168b17a43200e051c0ed2a4752285f0c580c855c897ad1caa009b49628ee3e9368f08153319b07254168b17a431603472a801dcc9461f41636184b4d1361b024062739b8cdeef2d4855d4f86b1602b37da25ea4752014707c0a1fc9b1503c268ed9a233040cba650ee5472a8024ac8038aa0e4a82d58158c700911b89728f28e550050a6d14843888c08020d86d4dbd544fd28180a80d2bba8a4f400a74de5826182c6060334045d78b35b6a00105225066d03cadca8b429ae5048b42c51681c58cd9272a6107d8e7636b84e2e39f0cdac229d931aa461da5542f859bed8b019e8fa8e5500481dcd83e82406f13a04d48943bbbc66d04a061272d76099e2bd42ae8f2b72a4c90312580716b384bcb0769559bee8e55004ea40ee639f4e0768920264b00e1557ab59c3c04cc60fbb4ecc339d1caa00903b988b2139cc0c2b3f09e63501b4e6ff4dbd5286b2818526fd2bba8a4f536c4a302e9194d106941b44b6c904153d91307aba3e3f43b94268ecc1032e991503d3e1a7c0a1fc9aef2d51caa0092b8d906f7ea0624757743e7eb00e24830696435c8eb59c25e580a00b183e0d2d30ce626030acfd501b536f528184aeeb36c4a302e9194d106941b4024932db241054f644c1eae8f8fb88de95970a4ef43b94268f1ba533040cba64540eb37db1602dd83d3e1a7c0a1fc9b3d1f51caa0092bbd905a4c835392d34027113f709b0223f4d1a5629e0d1adb503,
  0x171c7d16f65abf1268028aedd826789e0547da39564a07003b91e7f0502840cba4b35051816c5ea71b75368467209376a271734300a6c07ce8666f38cfc9d0925b64900c00b268a0924c104ae26bc4630860b226391e1715d951d9cc8580ce10ac0385406b462cb389a9e20535ca0812071c87cc64952a2deca37cad5f8bb7fb4e0adf8414576ec133c4f02a3e9e4112503cf47c0077244fe0a04aba40b044c65601c890b16737888f58906010000a3b71091c356820aa124b06004124c9d0ce0f699f9b4b2cba10d14af4a097c0e395abf1a70549a00f20872c822b23a2ca68e559e8fa4a07003b922823f828120a2096086a27d94e7c330800a764c0790010010692e118e22a99c024718ec09068ac8dcb204805d1e1e468687e3780a48680819a207009a097d8b2b1da6106b94a060a40d8fab52ef02aadc6e8d0994462841ea5946f949a00a2bb76099e278151f67a3ea39564a07003b8fe7905022bf2217bc84f27b9bd6c7441a4ab0b43943de17393d8a8fb2503802808f3f87a3312162220115b6d286b49bf4d8653592446428b7b4e4f62a3ed1cab25038023c8d3f868b04051ced5701493fe660d270d010a4c94fb2a33440e0123b4c2503097780dd1a781824d00ef6c9543c83ae38eaefba79c5c60b23c1854d6114268ed9a233034a37c8f52c31421f8287d1445e9105a2b5684c803cf47c009281cbd3f3696596a57a2edfed38282c8f0b2c9c5c6d61136688d5a137e1117a420eb893403bdb2550f38eaf06154268ecc0d4168ac8039f8287d140024a781817a7e6d2cb2d4b0f400550aba3cadd76ff69c14164785964e2e36b089b3446ad09bf088bd21075c71d5e0c2a84d1d981a82d1590073f050fa2800494aa1e2f42cb271384fcda5965a961e800aa1574795b951b2ee0f20eb8e3ab82c9506154243505a2c5e90c803aedfed382b7e107e0a1f4500092b3034981d02528181ca212ef0190fcf0fa20961f6530800a764c0790010010687926808bd20265118a107a9605929075c71d5e0c2a8486a0b456401cfc143e8a00125773303c1b54bcd4a8753cd0f0fa8596601411fa81f74f389c065959d0cdac229f939b2486ad0a2f4851be5bf0805929075c71d5e0c2a8486a0b456401d26803f050fa289e8f80125773301a1eaf0a4e8efaed206a2b1852ea4e30f47672b00e2ce6ec40d2d5f87e0a1f451472a8024b09660697e5206c7a00559ea2632737244858515db60440921c447aec0f35c8e4405c546c02000284a475381476d5a14168b17a43200e071c9254a8b7b396b09595a0624b00e2ce6ec40d2d5f87e0a1f451472a8024b0971b303c5308009f4fa07900f2f0040052db049a00164477d748c0ba40d48aa6a5d49c02441d720b458bd2190070994492a50692dcb5861cda3b39580716737620696afc3f050fa28a3954012584b89982b180550aba40c3ca8d9521b5dcfa3cbc12c182cb092a98350447409349ac72881aa3c643f500693e9a1f028825836b8486a27d94e7c330800a764c079001001059108c0b22a99c024718ec083041c4d641c58cd9272a6107e0b458bd2190070994462841ea5892a551be56afc63c08fc143e8a01a4b72d627a3e,
  0x150869ea7c000011219521f00000238512a7c00000760f311f000000e828a07c0000022091c1f0000002820287f00000f800653384256183462ca7882082a855d1e56e540694576ec2782c12818947636b00e2182cb39d226391e0d5064f35923863c8c0538c014a1ad26ba959714d78ee0434e0ab57e22ded2503d1caa003f802a716303684672091bdd6dda89c5cd3a19c300b3f709b012576533842d18b29e20820aa1574795b9501af929145760e013b0acd72384482132887cc6bb7fb4e0adf8414d7895973b81081892c038b39d478348c0538c00b57e4940f3d1f000fe0b04d4e2c606d08ce41237badbb5138b9a7433860167ee136024aeca67085a31653c41041542ae8f2b72a035f25228aec1c0276159ae4708904140040c49601c59cdd8906028ec26510f98d6afc5dbfda7056fc20a6bc4acba2b6da50d6935d770224a079e8fa8e550038cfe003035e867209328407173335050c02c5c506c0495d94ce10b462ca7882082a855d1e56ef9b29501b3a199bce2515dcfc9d0925b6490ec2e3268a0c00c10b61f31aedfed38294d78959741eaee11d00800071c82486440591d4e4952a0624b00e2ce6ec4830147715b6d286b49aebb810b57e4940f3d1f51caa00719fc1400c7424974143030030a2f0249871381a4dd3a19cfcda5965a961e800aa0e26795ba1714b20e1501ab19c9457ccdd94705c0b2247e384605a202d05ab1154c878c38049106bb9640900ba3c14071c9254a8b7b2d5f8bb7fb4e0a535e486e14a1ad26baee044940f3d1f51caa0071230fe0a12396b0e153420544405c1c9447220281505b45003c4952801c48f3f828bd0b431c4e069374fcdabb7fc16d0cda6c985f23b8d003c795b9501a515f16596a587a002a85c514d788389ac838b19cc705d1f8e2202c878c440591391456da8b7b486e14a1ad26baee042d5f8d382c940f472a8011e7f0502ad1400f410548e0bc26b0919039048e30cc4ed88d0d5206b1f56d2ee0556048160b00e2cc1e83053854c4405c1c94472202810071c9254ab57e51caa00771fc102c8ac8e223d4805c040047c7c0a3b00449c68c03064760483388491591b9640900ba3c3c8d0d504e51f9d3166ee153110164722028104952d1cab2503801dcb33f83ea716303684672091bdd6dda89c5cd3a19c300b3f709b01257651e56ece109501ad18b29e20535c87cc6bb7fb4e0adf8414576ec133c4f02a3eb5c8ef929038041120828101328c940f3d1f001dc833f829453e19908333b07a8df33d1f001f0a63f9e0d85604980e50c6bd0d942066a0a2e288492c180164d14124982095c4302bb299c2168c594f10412c242c0a50d5601c43058a8ada4dbd673a44c723c1a70c7918174782922093c8203e6324a9516f651be56afc5dbfda7059281e8e55003b8fe0a04180e50c6bd0d942006005934504926097d66a0a2e2884d61c8240f98d46f95dbfe4a070052dc4e05321cfe782b02860ed396667c339d83cda0586d4632656e08c38046dd4d93480d9903e6351be576ff6fc227a3e0045e10a63f9e0ac0a145f694354305a936f44c723c2e8ece642c058070a80d66d35671329ae64c2f4117e477182da2801e,
  0x1661e4181d8d45213219dbbe5cb40e25030b19b24e54c20fb1cea2a064b207410ac985f2333c5cc81a0237eaa1f3325de1472aa243205043144d3d1f2cc3d2503bd45c1d0500236cc3c830121b0fb0e54c73aa48302a032565c293bbb9ee2718a364e977841492e554120164521b144d472a9f000470a0028316661e412159dc8234b40e45312b1892335c800acdd3a858ba0e212db234842a60dd0868f613b3d94a562506e2f3af959ad22179a82327349a5b81e02428561b3243e7f0d564585ad5231b5c33e19cec98d7a1c669345b54205507a341493472aa2432b30f4940f4f1834450f5172e4481d05374593d1f00234cb642a0120e5ca082a5236206247777ac038942ba162eb59d955802b3db4843208d4e064cf652958914c4cd648566b2335c6a08d0868696e516d50a15c20550d5641e8d1b33328401e021b5c341b8b26961b33cf8672217cdd3b3b2641492d52349c712d1b820020d0eb341d0f9f2e80b4f184f47c1d052e448890cd1caad1144940eb30f000f00a02d7de427910bdef64939a658360f0122b1a0d99242548b0b637556f08db75064d16142b821c232e986b98e0250490274330700a7e4e0990a1f3e5d0159a0e7a8ba4a070e82a8e5544864f8006e8b27a3e088240078068283a36049022b1a0700a425409908180e96d91ec2779d7d934b910be4f4d8dd2a8e554486422093e001ea2e9281c00cd3c0281d115406d089e150194ec552a6452772c039dc032bb0642ae340462a6a13a38d6d4476c8dae1a1da5c75738b8dcaa89f0ce0c2a6b088900b9d9320a496a9188a4304004b6c987cf974056cd1213478dd29934b96d91ec2779d7e442f93d34f800a395512199281e7a3e23851ea2e00334f00c0503a6cc20fac314c73aa113c2a0329532535e0a4eeee01c855d1535326962748d0e50e38fc885e8ed949e9b1ba54268ed9a23303b2d1bb955048059148608008349d3e0291c292503a2433472a9f000c513001747805015591b3343056ca10078090facb26961b33c885f271c42e78b60eb548c08008349d3e02874147c004940eb91200198ba3c0283a1c5a935633649ca9841f639d45406149dddcd58b9904e3146c9c3404a040c3e6982925caa82402c8a43040065a3759878f80062898760fa3955421a0e829ea2e238500127661e0180a1c1922c4d0d011681c66d343e6958cd9272a930bd841f91d7d8e757909c540c7bd90f8000e829661e9281d8a267a8b8012d3c0301437bba1628a5082d03833682c66c93953083ec73a8a8192c81c985f41b448eb3043833695016d46a7e6a08b26850e159b40ad411435ccd7719c04ad92403002696f824993a1995d8f0b9e2d83a7c002cc3c3b07b144d2503bd45cdd164f47cb9120027cba3c0280b69a12060c2a718960b456408197436b1822e640d0119b4d0f9a64c2f91d7de4277bd9258368ac68e41290974deeb24916124b06004124c3e0024a070e829ea2ea39551219004ece00a12e3287ae728f11b899ba748e14a39540a089281e9e30004b2280a040da1a7c000029e30851f000007a8ba0e7c00001ba2c821f00000688a2027c000018a267f1f000005c891f67c00001661e7c1f00000,
  0x17a8ba820396808012705a769e309281e5a02004dc12b72a4c8f01377cb8eeef4a2306e93810a602da7fccd030f3abc4d411525dcdade870ae17506d08e1ae66fd54e0128d0b4e6608cd262e6490ced0b146508034045a0719b4d0f9a5633649caa4c2f6107e475f639d5e42715031ef645987a8e551d83cd2093e001ba2c3782e4a076b80992050e8298a267a8b8012d0137e7409001a413688200c014101d09a805003240ae26a014006f058ce7a3e9f82c013a048aa0e0384824010401889ae026c81400d4029381801004fc164b060040109049201801003640b77870ad4a1086b7602da35044d2b181a4c6c8c85d40eab24acb9b42353c41dd096fd5504a9369862b1a8d01466d08b992433b42c50f21d0d011681c66d343e6958cd9272a930bd841f91d7d8e757909c540c7bd9258013e0027a3e50868760f6e8b17224028218a26a395512190e829661e9281dea2e000300377870ad4a1086b7602da35044d2b181a4c6c8c3aac94f1019b4104a93cbc10b8a5a0712c1858cd9272a6107e4370639d694351515e935d4acb8a6bc7702e8103930bcda6185d4246678b991b4230d011bf5566d283e668d0043a0a7a8ba4a07a3955661e6289972246e8b0760f5086a7a3e3e000012c060057282c11481b3592295e2515aa302e747ea3cd50f9f9a590c9a5c885f2781d041697960aceac60fbbebac39b206251d8da4647481aac038860b4515d4bb82d6768b8e955812004a2432b30f51caac5133d45cdd1635c053d1f1f00125038280200964681801c6a364e7c0051caa0a00c940e00a0bb816640d0122c050f9a59b47930be102a91dc60b68a0018f2f05a0712c1858cd9272a6107d2b2e639d5dd8f1556a87ae728f11b898ac6a6e9d0e82a4a078380d661e62898f800a39541401028211219a78c0012c90468180994a402f441a23eb707018028540722300cce53c4276b338ba504a98c0b67a3e5086972246e8b0760f62898f8000046a2ccc5aa48f00c0292814010041c06470500400d70107d872a639d52418150192b2e149dddc0390aba2a6a13a391db271d5dcaa8830a8900b829248a43040041a0264d2e442f93d36374a84d1db344660392ef03c0158a263e0028e55448664a0723850000a008d812408ac681c029095026428dd29934b96d91ec2779d7e442f93d35980ea3955121908824f8007a8ba4a07000341402a842856da11c3eeedfaaa961f1a16a0265173248676858a3be5c1a022d038940c07cd2b19b24e552617b083f23afb1ceaf2138a818f7b24b02b1974c35cc7012ce866694fcfc9c0c070dd1a555ba5de07802b74587c002cc3d472a874152503b144cf5174f47c00660281c040f99836678d152442f9046a4f038a0d8124007008264264d168368821c0e0259d0ce7e4e060383a0a3e0024a07a395512197a8ba7a3e08824012c660282a0e65081934b910be4e1596876361b0400552f33c0164a0700330180a071922c150d01281030f9a43a0a7a8b8012c93b30f2090aae504af292d22e6490ceddf2e0d011681c4a0603e6958cd9272a930bd841f91d7d8e757909c540c7bd90aab74bbc0f8006289a8e559e8f83a0a5987a4a077a8b8012d,
  0x40c8d00d0406e50050c0400006ba5a029b8251a010050c043c9b8240a08a39562a000039401899b8268e558a800008d00c691219a395642000045400540600592053e00236040048400660f010011b020103a0a0d81c001e0219e44070006c0e2f9281e4e0b004880f03]

theorem accepted : checkW (cnfC 3 56 E0) fk 9 words = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_27667

open PEqualNP.Outside.L_lib_27667 PEqualNP.Outside.L_lib_27667.Chk in
theorem PEqualNP.Outside.L_lib_27667 :
    ∀ (E : List (ℕ × ℕ)),
  E = [(0, 20), (0, 37), (0, 45), (1, 2), (1, 11), (1, 35), (1, 43), (1, 52), (2, 20), (2, 41), (3, 31), (3, 38), (3, 42), (3, 50), (4, 20), (4, 46), (4, 48), (5, 12), (5, 25), (5, 50), (6, 32), (6, 39), (6, 51), (6, 55), (7, 10), (7, 20), (7, 41), (8, 9), (8, 19), (8, 26), (8, 42), (9, 20), (9, 24), (10, 26), (10, 38), (10, 52), (11, 20), (11, 37), (12, 13), (12, 15), (12, 16), (12, 42), (13, 19), (13, 21), (13, 39), (13, 47), (14, 17), (14, 27), (14, 30), (14, 34), (15, 16), (15, 25), (16, 38), (16, 50), (17, 42), (17, 44), (17, 52), (18, 35), (18, 44), (18, 46), (18, 52), (19, 24), (19, 27), (20, 22), (20, 26), (20, 29), (20, 30), (20, 32), (20, 34), (20, 36), (20, 40), (20, 55), (21, 27), (21, 29), (21, 34), (22, 45), (22, 47), (23, 37), (23, 45), (23, 51), (23, 53), (24, 32), (24, 39), (25, 31), (27, 42), (28, 43), (28, 52), (29, 32), (29, 47), (30, 44), (31, 42), (33, 35), (33, 43), (33, 46), (33, 48), (35, 41), (36, 44), (36, 46), (37, 43), (38, 50), (39, 54), (40, 48), (40, 49), (41, 52), (43, 53), (45, 54), (47, 54), (48, 53), (49, 51), (49, 53), (49, 55), (51, 54)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE
  subst hE
  rintro ⟨col, hcol⟩
  exact checkW_sound _ fk 9 words accepted (col_sat 3 56 (by decide) E0 col hcol)
