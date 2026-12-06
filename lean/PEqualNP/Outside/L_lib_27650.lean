import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27650.Chk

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

end PEqualNP.Outside.L_lib_27650.Chk

namespace PEqualNP.Outside.L_lib_27650
open PEqualNP.Outside.L_lib_27650.Chk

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

def E0 : List (ℕ × ℕ) := [(0, 17), (0, 28), (0, 30), (1, 2), (1, 10), (1, 52), (2, 10), (2, 27), (2, 45), (3, 13), (3, 18), (3, 28), (4, 20), (4, 39), (4, 50), (4, 54), (5, 17), (5, 20), (5, 30), (5, 39), (6, 14), (6, 48), (6, 51), (7, 11), (7, 25), (7, 33), (7, 53), (8, 28), (8, 30), (8, 43), (9, 18), (9, 19), (9, 42), (9, 48), (10, 27), (10, 32), (11, 12), (11, 16), (11, 43), (12, 37), (12, 41), (12, 49), (13, 23), (13, 37), (13, 49), (14, 29), (14, 40), (15, 22), (15, 31), (15, 48), (15, 51), (16, 38), (16, 49), (16, 53), (17, 42), (17, 44), (18, 23), (18, 27), (19, 32), (19, 39), (19, 54), (20, 25), (20, 33), (21, 28), (21, 33), (21, 53), (22, 31), (22, 34), (22, 40), (23, 47), (23, 48), (24, 28), (24, 35), (24, 46), (25, 30), (25, 43), (26, 28), (26, 35), (26, 38), (27, 45), (28, 32), (28, 36), (28, 37), (28, 41), (28, 44), (28, 50), (28, 54), (29, 31), (29, 34), (29, 46), (31, 34), (32, 52), (33, 50), (34, 40), (35, 47), (35, 48), (36, 38), (36, 53), (38, 47), (39, 42), (40, 51), (41, 43), (42, 46), (44, 46), (45, 52), (47, 49)]

def fk : List ℕ := [1,  2,  3,  4,  5,  6,  7,  8,  9,  10,  11,  12,  13,  14,  15,  16,  17,  18,  19,  20,  21,  22,  23,  24,  25,  26,  27,  28,  29,  30,  31,  32,  33,  34,  35,  36,  37,  38,  39,  40,  41,  42,  43,  44,  45,  46,  47,  48,  49,  50,  51,  52,  53,  54,  55,  56,  57,  58,  59,  60,  61,  62,  63,  64,  65,  66,  67,  68,  69,  70,  71,  72,  73,  74,  75,  76,  77,  78,  79,  80,  81,  82,  83,  84,  85,  86,  87,  88,  89,  90,  91,  92,  93,  94,  95,  96,  97,  98,  99,  100,  101,  102,  103,  104,  105,  106,  107,  108,  109,  110,  111,  112,  113,  114,  115,  116,  117,  118,  119,  120,  121,  122,  123,  124,  125,  126,  127,  128,  129,  130,  131,  132,  133,  134,  135,  136,  137,  138,  139,  140,  141,  142,  143,  144,  145,  146,  147,  148,  149,  150,  151,  152,  153,  154,  155,  156,  157,  158,  159,  160,  161,  162,  163,  164,  165,  166,  167,  168,  169,  170,  171,  172,  173,  174,  175,  176,  177,  178,  179,  180,  181,  182,  183,  184,  185,  186,  187,  188,  189,  190,  191,  192,  193,  194,  195,  196,  197,  198,  199,  200,  201,  202,  203,  204,  205,  206,  207,  208,  209,  210,  211,  212,  213,  214,  215,  216,  217,  218,  219,  220,  221,  222,  223,  224,  225,  226,  227,  228,  229,  230,  231,  232,  233,  234,  235,  236,  237,  238,  239,  240,  241,  242,  243,  244,  245,  246,  247,  248,  249,  250,  251,  252,  253,  254,  255,  256,  257,  258,  259,  260,  261,  262,  263,  264,  265,  266,  267,  268,  269,  270,  271,  272,  273,  274,  275,  276,  277,  278,  279,  280,  281,  282,  283,  284,  285,  286,  287,  288,  289,  290,  291,  292,  293,  294,  295,  296,  297,  298,  299,  300,  301,  302,  303,  304,  305,  306,  307,  308,  309,  310,  311,  312,  313,  314,  315,  316,  317,  318,  319,  320,  321,  322,  323,  324,  325,  326,  327,  328,  329,  330,  331,  332,  333,  334,  335,  336,  337,  338,  339,  340,  341,  342,  343,  344,  345,  346,  347,  348,  349,  350,  351,  352,  353,  354,  355,  356,  357,  358,  359,  360,  361,  362,  363,  364,  365,  366,  367,  368,  369,  370,  371,  372,  373]

def words : List ℕ := [
  0x180da92b138c63d75818edca117f940c49d8396af522b7004aa4d0a7c3b1c0b44d2491470301548c381900aca732b0384c062cafc527a590766c3358cfe6acd9cd94b6c367088b80f7b5e1a3012fb15101643de4c2c95acf9818600349142a619d050062c0384e792bafa6833580766ece9cd94b6c359dd8bc0f7b5e59f005ebf4bac4003496887300aaf342580762c2e59dda371467c017afd4b0610c164ac4112c56b08cbc0f6ad50baca6cd4e4430900be4b0a8fc1d1c1746e3801268e461689248228e0601c63c123b4d8f52724181c82523849bdbe0093234e038c70309ab025a8df4292202dfb6824aae11885d632338b93e16437427ad2583194aed1ab545e1217337ccc1c32d4fc6c66880a960063a004a9d8e8692ad347a28918718d089a4ce6d1c8800a060008cdc051f2e03cb7c3897126b6d40055034c8f0123b4dc906123651701e5f62a202c878033844d1a02c83affb4ac685161746f146164ad67cc0c30024d18853b1a4ba4d228f438016319724181781f23aa17588d411a182cd7a9226031e17b40451dc033e7ed988ac03a960c2ce869589a4e189f8d98592b59f3030c009348232e8692ad158b089a4ce6d1c8800a060008cdc051f2e03cb7c3897126b6ec30590fb740ed6008dc29d8ba4d1e8058a15406c2ff6cbb84e6808bc4e46d3480204ec35097122b82c620e8f4c06468084ec5c6e8d00421769a19620287f781f4d69c0c8880a998a884da005ba68f424c3bf97c1f440597b4543c019c2268e1800d26022b0cfd5e07d0c165fd19130100345808ac30be3f078ee011c176cd59230b0049e40e84f2330a2f90dd23f07960c51c1794aed1ab528034ab8327dfe13815ddfa02988ee00740929e09b35648c2c7a9c930c24676130185274159ecb00e9c0ce37442db026ece92b2d681d2f03d633c2eb1d781f5fd1967406808a6b6367d38aec1790a1eb847bc1582ff30b18012a853e1d8e8703493c9a4591870320a00b082f90dd23f07960c51c1794aed1ab528034ab8329e089f7f84e063b805ddfa02981d025b35648c2c7a9c930c24a77140184e73159ecac0e9c0ce37442db026acd91b29681d2e03d673d2fb217c1f5ed15633f6708a6f6468d3cb2c230b1982ff004aa14f87abb1d0e069279348b230e0641401610184b591355b2818b884b2d5eb95740095380aa4ec195ce5750c00d1eb60b94c0127298e029820f2de2ab94626032340427634374800212ba4d0cb021a51c8d431f75099ac2373d75ab5100475d0d84f6005707b3c1552fa1491016fd589254a00843e09e46bf8b21b6d87b7a302e360462f6934b65fc2a81df4d638020004a6f038fc011a85401d8bb015f80a2338884ceee139a022f1b11b5b60081bb0d424be9042002050041e490490c7c0a21a7c264e002a4800cbe1247c0a07008869f09939501b52de94f2508906242d05006236f04918013b8a100197b259081412010fd3a0f260014a40085ea9ef41434044f381b3e00007b3490f79a73c850ce113d608d180801ecd244de1fcbe0fa202cc1a3a2e0487622f58e0069976ef4769089801f68d017f3d0033978b3bb048dedf38a4918171d025230b1ea700127471c87175,
  0x160d1def5093b3272cf3003cbf782eddc01177634d749a3d0e0056f030a4f42b3acd8665a074d6c65760bc850f5822202c877eaf03f3967afe7a595f9801eb20e97ef0f7a83068eb5a0a2e04d2a497594273b48861254d8e8123d4cc0942ffb4ac685161746626940c25e2327c2b63008d8346f151c17aef1121afc2556ea1312016e7681154c620847ee6656a4a8a0031d0cd10938627e370b9999db0e9ac37048dfae36e5400a2bb1569a3d1187165030acf6293a4e06658074d6c6576096d80f2142d03af5a7ace80d01133e8abc0fcdd9cbf641781ef782b05fe616322b18b1a109cec5d6548861254d8e8123d4cc0942ffb4c585d1bc50024d18853b1a4ba4d1e87002a4b6a002a3564001027f3b1749a3d00942c443058b80f44c04becb6808a483067cfe47095807518175acf8c2c948c2181869062d17846994167438c0ba2f697f0aa02da35642378a5de22138f27de64e9c81a64aa541e024300347b8076920b958e165018e82a5819a21270c4fc6dc32d7ccc21733004a9d8e855a68f4461c1400c273c8acea293bcd0665a074906137b2165852384bd0508cbb3ce06860b225fcbe0fce59ebd9e15d7c6007ac03a5fbc176eef7a83068eb5a0a2e04009549a14f8763a1c0d35927934923d118640228008225007926242d1f02a2b2621a7c264e5406d4a4188dbc12469d0d27b4920a84013e62a98820106914164121028217a1fa7400a5200208250890b4217a88c91481b54df082a1620822b7163d281a48004fd84a6be3324d913003cbf782eddda565018e8668849c313f1b70cb5f33085ccc012a763a1569a3d1c08c38b2da5fc2a8b0ba02da8de28d5905de22138f27de4aab781a6520171e0251f0a1da6e4830919d84c06159d4b40e149ea33432cafe6c33590766b632bb05633c790a1781f7ac117efe440590f7646e3917025ad0583477bd4272cf3003cbf782eddc012a93429f0ec74381a69e4d248f470230e06402c8844d267368e4400503000466e028f9701e5be1c4b8900409d8ba4d1e8d402c80309ab025a8df4292202dfb6824aac01097c1388d8fbf2eb0301b5422ff181713b071b8a1501a960c1457695884a062d611cb6e8d9a9c83211f8394d6c8e0ba471ed5aa48861253b8a00c2b3a89cf25a074d06717a115d7d37b216584b00ebd050b3bb3ce06cf802f5fab5a0bdea139679801e5fbc176ee009549a14f8763a1c0d34f269248c439e88c32015d8184d5812d46fa1491016fdb41255708c42eb151a1713d691989cb062940c4a6e49788c705ed8c680255208f45a14f8763a1a89e4d248f4461900b200c26ac096a37d0a4880b7eda092ab84621758a8d0ba33134a0612f116c6349f7990c20aab7004aa2d0a7c3b1d0e06a2793492489e88c320163ea51e17b58471dc000240e86c3513d8d0694576535cca062e212cb568e55700254e02a13ef2fd5e07d0c165fb2112c545c0983470034cbf7806135604b51be8524405bf6d04955c2310bac6467164f5748610e412a402ee35ca3d6c5206956ca8dc749cf02a619471ab59f18592c0c322f08031d054b0334424e189f8db865af99842e6600953b1d0d255a68f470230e2cb148d5f92c18,
  0x1703693c9b491e8701401412148e0bc90608dc748d90712b365821601c7f08915b864a84d58152f32d5a3e8524ec7bf6d10815c15524405924fc30038b50b401ad0daf2b6a11d4e646749ef519c5c0efa00a242a0cf8763a9c09e491a8702e1205200030c9502e562a034e18e28ad5181748c22402f8ed45a8236bd551f0a920c246c86cb04a6b971095caae270323f8426ac1f4297eda25ad5840accc1082aa4c6a625a8c88c593dea338b81df4010a833e1d8ea70279246a320e04814670756a7459afda67a58d0a2c2e8dc512c184ac41ac236ad50baca139d801238c36124c81339ebae9914705ea00d486a6a3900023cea6ca798206159ec52749c0ccb00e9ad8caec1790a1eb4f680899f455e07e6ece5fb20bc0f7bc14c2c645619833e2db004e762eb280123692d4e81e5b9b5763f100140c00119a00a38002e0d624013f40c2b3d8a4e938199601d35b195d82f2143d69ed01133e8abc0fcdd9cbf641781ef7829858c8ac33067c5b602d03ab35f97594d33d2c685161746716273b46e2922182583125aaa5620d6c549ef503be80214ec753813c92351908838120518ac544058bc0f43c0116ff30b259c22605d9a34000349665c5f818527a159d66c332d03a6b632bb05e4287ac11101643bf5781f5fcf4b2bf5907672cf3003cbf782edddef5060d1d6b4145c0800d358098f41136b78d2d9870b1fc2a86db6036a0046615023562c16495411d48660813018636992d644fbcca0632b5e1481a552a06006172b1c31c515aa302e8f854b6e89184490612017c8ea91da8b5046d990288351faf28644e81339f1400933a9c0d64f19088380a628184b5913ef32818cad785206954a8180185cac70c71456a8c0ba3e15241848ea8d411b66a691844805f1fc2135484605cb5aa4954198211dae98da0009339dc0d6321107014c5638e2564605c2c0348adc32542a5e49c0c25aca503195dcd1f07004b24d1f701307014c203cbf782eddda4c35ad12342e8cdb6182c87b78d8118bda4d2d97f0aa02981d024c2cc1ea7056780049e1502350e2f546680897c1f67cfd7b3c58075677660bfd14c300349682a61d159c225e07da3405fcf400d2602ceec2166bcd92823f05058073ebbc5e804d59596f8410550afc18a1d02f400515d8ab3d0e2ca3196af657732a0363c2f28ad63b8046614a7826cd5a4d7690d7d771775099381994b4dced04c9fcc4101601ccaa7179f48d650a9613f1b18a1cced874d61b8246fd71b72a00515d8ab4d1e87165030acf62739ce06656074dec8596116d80f4142d03af3a72c67ece113468cbe0fcd59abd639701e5f658a4ef241848ea8d4c6b6622f782b05fe6163258308ac5ace869589c6292d3b7c6f150b99a7e36938600c740093481d8e85d2ad347a1c5d80c273c8aceb34199681d37b216584f4143ce06293ba182d2418225fd23aa2f83ed4c6af678575f36622b00ea5830b3a1a5627181745edf3967c9d98600797ef05dbbbdea0c1a3ad6828b81002411a763a1a6ba4f269247a1c00ade06149e856759b0ccb40e9ad8caec1790a04e767ac1244304405a4a9b43bf474095e07c7a995fcf4b2bf81285641d7fda5634245c096b41,
  0x191b21caae6cb049c0c8fe109ab07d0a5fb68840ae0aa925a8c898a96b54cc100a961270c4fc6dc32d7ccc1ae220049a3106752acc8621c0a19122183658325aac7ea4938627e360093461d4d75588a0945b29ecb61a0207445078cae62c2f402683e031d054b0938627e36db953865af99842e6600762ac701e0f88596f864bc504153d5950afca208a4f7a35bf59b4d81d884a72990c9e02798989de5f018e902f485cce5f3600419d8b8558e05c1d110be3b728fe12503126ac25ab47d0a49d8f7eda2102b82aa4880b95b508ea7249f8c8101801cc6d616a168035a1d6db82490d7dbf5933b49d5000a961270c4fc6db72a70cb5f33085ccc014493419d8ab350e05c2411565bc2475315bb5b32b5e8435a2bf28285229f108151601d06f817a0cd66865084440566d344a72990c9e02718a0662627797d38190e01192f14cbb8426a0d96cf40e0a96102f449c313f1b6dca9c32d85cce5f36003b1569a1c0783e7f4c06458074e8585e86a10d682d631040cea8189f8900b22a8c940c26acc9e22950388e1f32d01d73da2d94063a0a960668840bd1270c4fc6dc32d7ccc21733003b1569a3d0e01c00038fc0a385d604d4ce845fc010a7c3b1d4e04f26924642791870320a00844fd35401728c129bc68085d6046e90840ae0b184c0653a1683aa85e7d0051214f8763a9c09e4d249007a238e064140107c2a857ca0df6cc10d086acb795050ac9411f0282c039fde03140802889d401e85c160a1f5e47f78328429c0cb35f2c941264fe840a8b00e837d8bd0c313f5086a4805d05ac455318820676acb063290747ebce8280cd10817a26e0945b2c2e66f9983865adb9527e369386054b0031d3ae7a65a000254ec559e88c38070392308900be3b7228aec012a94c7a14f8763a9c09e4d248f464230e06414010380cb3a1c605d17b4bf943034c8f0125f658a4ee3b494906070c748e128c0bc9f048f5b1481a55c193eff09c0c6edcbb1fc38580600435ba051c1aa8a0095429f0ec753813c9a49240f4642811870320a0081c06139e456759a0ccb40e9bd90b2c27a0a1e7034305912fe5f07e72cf5ecf0aebe3003d601d2edddef5060d1d6b4145c09a422002c8bc2803018567b139ce70332b03a6f642cb09e82879d399c2268d197c1f9ab357ac72e03def0530b19158660cf8b6c05a07562c400349645e1408988860b1701e8b7f98592c00fafe8c8980b4044cf9faf67800692c4bcc4c749f0471490e8123d4ca302f02c823d6cbbc41481b09c7957064f67002550a7c3b1d4e04f26924903d1a8c850230e06414015159c2537c1ecebac0be85308bfbf56200853e1d8ea702793492351909e461c0c828ce284ada8e96891d4e9b82516cb0b99be660e196b6e549f8da4e18152c00c7400762acf4651c500a12b6a11d4e640818dad401ad0eb6e99137048a00d37eb2a39199da49b82516cb0b99be660e196b6e549f8da4e18152c00c7400763ad567a1c4f45f1db947f092818935612d5a3e8524ec7bf6d10815c15524405cada84753924fc64080c00e636b0b50b401ad0eb6dc12486bedfac99da4ea8049ef503be9adfa25361f829078cae62c7d778bd0000a2429f0ec,
  0x163d45a8238e0bdb2c18fd79d02673b40c41090dd0ced596308caa726a913f1b70cb4012a75359565423b1aa2d411c705ed960c7ebce81339da062081954f21ba19daa46c7cb1844d583e852fdb427e36f99813ef2e19680255097535956546288dab516cb0638c08fdcd1f0a6bd54012b92ba93c54622c8940c940c49f79004b254e02a131841748c211ab5900bca00d8fdcca6bc004ae388e2a3000e2f3e8b4fe4605a60324955a762f083cae8e69b5f1eca0cb3a8c50f441ad05ac455318820653dd0eb6dc1237eb2676900c74817a36e552f9b00204eb559a8a81e398859af364a08fc141601cfaef17a0000ca4d9e860be10b35e6c9411f8282c039f5de2f40268f27b2832cea31144271e4fbccada84753a05e8e196be6612f9b0028502559a8ca540f1ece6bbc400c743344002110255a68f46a0f1e46b457e5050a840a8b00e837c0bd0600a132d00303a8ccfa5c109c038040d979d99000409749a3d1a83c02398ca674d9898998210e01192f10d96c012e651ec3c500f2e4dcb7c38880a25361f828005d268f87a100cc287f361f4b82402870082337084e01b2f2e03cecc82de2a7b7726032bbc426e330615c15524405a7502493f00c7433440021102559a88c310f0a2e51c17ca0631fc24b5684ec7cada8475399020636b5006b43adb704921afb7eb267693a8444d583e8530747bf6d03404423103746ae83cb9370880a25361f828b78a9eddc980ca7502493f0c00e2d3a8bce7452826c5119b540055274e40d32cda68f01332190ed2b31311f4b8760987008ffb01d5d0213806cbcec0f87ccc7976854b0334436e54e196be6612f9b00296ab1c0894e64c511816455318866d711054b09f8db865a00934620cea559207022c535c44ebacb7848ddad995af421ad050a453e054b09f8db6e54e19680289268c2ac702d3adca50318e0be56d48fe10c81026ac2435f33b4a5ab47d0a5d43383a3c9d8f7eda092ab1a02211881ba35741e5c9b96f87110144a6c3f050c6d63dbc6803564086868665a0c8e7d0a960668870cb5f3304d8a28a500049a30cc559f0702f101cee51c17ca06321afcada91fc23a86664081356063534b568fa1491017074793b1efdb4125563404423103746ae83cb9372df0e2202894d8473e9f8282e039ede22d4132042cb7c2082a857e19db03143854b03344205e8e196be6609b140028b268c331567c1c080a02165be1928241054580742bf06287a20a05e8040bd001268c331569b1c0a14c44c5188506539b5c44eb28054b09f8db865b078c80289268c2ad3638141f86007240cc5a8531b4280357309a86d774b445e8083c65d650005124d1855a6cca38398be3b728fe12503126ac25ab47d0a49d8f7eda2102b82aa4880b95b508ea7249f8c8101801cc6d616a168035a1d6db82490d7dbf5933b482a586dca9c32d7ccc05e8083c640144933ad569b1c142148e0bc90608dc748d90712b365821601c7f08915b864a84d58152f32d5a3e8524ec7bf6d10815c15524405cada8475399050152c24e189f8db865af9980024d18833a95662240e066030c9502e562a034e18e28ad5181748c22402f47c28a6b98ed46483071095a823,
  0x1559e49f03153fd2f03be8e01ced380800b01b088ce26b1c3b8a20400094de071f80c75479c80176ab4d1e8f302194c6993331b28421e02325e21b2d9e9fecd7f1f5de2f40205e92f9b074cb481b52ddb479c801fcab4d9e4d46224092037d7697a042a0d01203610f975dc513f0503a65a40da96ed00519fc7c3d1e4d4247fa9c8c0b320408a7c33b605807a22886284003350062240b9fca72302cc810229f0ced81601e88a218a11982165d3192f1980c8f4149998cfe5d0f01036c5109b56c1e5cc58faef17a0135818433c668840bd25f3678ba83a65a40da96eda3ce492a5002e956793113d9e2165d3192f1980c8f4149998cfe5d0f01036c566a88426d5b07973163ebbd34194e91a8ad833041331832a9c5e7d820ac8d7f40bd25f3678ba83a65a40da96eda3ce60f677d0a5fab17ccc001085d2acf26227b3c0a2338894d8ee139f828ed2f1ecb600781f0401b628d686fba0a1504151601d0af918a10014466a005ca210b35f2cba62102b301920df73331d086a1e025050ac97886cb62c039e82c3140a05e92f9b00288ab4e8b838460da9c84a5230018ea82142a48304705e4f8590d7dd32250069472300489d69e482313a419fdf000c56129882143f974fa6b0f01044050e99442700d97a90367609e96ed78ba80146771e8f2242881c6287179f688352302e82d622a98c41032b52875b955e5b82427339bf5933b49d4492a95030030b958e01239b91501b539094a460f99a94366308292ec62b982a5861c9db72a70cb68f3924aacde917fa5e469a00425dcab3b8e4584c0ba46168d83498611c17c96ab1fa9486e8d662cb1852b21a7e36e19693560fa14bf6d0f99823dc0552a06006172b054b00091425d4ab3892616900bc98608d83495891c600025722752791c542191e783405006777b8a9441a42090081e490490c7c0a20a78224d21a8a7f4a0031d4e421a4f6e13b234485a0800c54a20d2104804112502c884005446483f4e83c9843514fe940063a948c194c9fd36be3d9405807659d46287a20d682d631040caa7179f48d8f4ec6a1079a1d6db8246fd64ced240bd1b72a7ccc25f36003f9dceb559383ccec42e9429b5f1eca0ed3cb2cea316680c743344205e92f9b19da543adb7048dfacb6e5400843f9dceb55878f25c3e0cc3804109c0365e76284f6ee4c06577884dc660c2b82aa4880b23a9cc81031b5a8035a2a1d3a81249f80142843f9dc66190c43c0266d8a04a17809c00fe773b1749a3d00942ee3d0cd30195de213719830ae0aa92202d3a81249f86079a1b5cc81031b1c8ec684b1466884fc6c42703e97038040d978012a76ba9acab331503cc9c42e8669b5f1eca0cb3a8cd10817a4be6c21381f4b81c0206cbc00a1421daab18078f20718a045e834e06594504cbb8f4335de213719830ae0aa9169f0880b23b1a12c595b11d6d224aa066884fc6e5f366bd540125559f0ce5410078e6503d1e596834da005c07169f0880b24aa0cc10188a0c6c723b1a12c595b10ca7b759ccd6da800a93f1b97cd9af550049604fe559503c283dd0dae00812acd4652a078f7516a08e382f6cb0643748fd7a58317409a52d373b40012a753593c63,
  0x11b31040bb8152ddac7738f52cc393d1e7200952ad347a3c988a93e743b01c74098e682c393801569a3d1e0ec70a29f48d7f173fa131a66085381964bc532ee40bd1f33024a9400ca55a68f66227c04329b80a65dc6b1c1e8a204002762e253781c7e6369aea064952ca0624ec1cb57a549f9e026ffb01d5d0ec1380c74e196bc4c077765206d4b3351e7200953b9568e0f946787b78a6ddec8109f28ccd510bd0d421ad05ac4553516b8629f378491faf376b0e89fc6ed7021549537014c0e81239489b8247370a402e8da0054b0817a36e54cba64c0653331cbe6cffb00f52c7171a9882c41031dce78099d5d077765206d4b3351e72c39380254ed55a38a81f9fd199aa23ebbc5e804d4168b5ca0b588aa66f090c4106ed60cad140bd1b72a0e98a60329998e5f3633aa212ab003a556490fc1406192b85ca672091481a6f6f9456a00469c0a814a02f8f650659d686d732040c6d3940c65b74900be3f526b1eccea8189f8900b23b088aa9820ae124975b389f7977ba656c03b04e3b067fa5cea942a95118171c024300347b8076920b958f340385147a9c48c2e3744919d168c3159e1a60f30b302a5840bd1c32d97cd9731683c64012755a6c3cc63d9adfb03b1094e4f01399020ed6498d8e031d27e3600953b9d4d65c2accc540f1ec5f21ba47ea52c613598c4d523865a0095471d4ab2a11d840f2fde0bb770034cc00f10b2e98c978cc0647a0a4ccc67f2e8025ccc3e07e8ce87607ce8133ba5474091cd04f34061c9c011a55a6ce03c0f51440c721315cca9721d82672091d5286f488018478380e6837e5d07a03615b9b5dc2710315da5e0d0103a65a40da96ed78ba8063a85cce8f393ebbd731600469569b3c87a801d5a9d166bf699e963428b0ba33134a0612f116c635ab542eb284e76910c24f0b90c21270c4fc6c01248d3a156919f8756a7459afda67a58d0a2c2e8cc4cbaca139d92818910c12f1193e15b18046c19d2d18e0bcc81090dd0ced5960c6533d0a961270c4fc6c012a9247a34ab38188a8389f05d1b8e48c224f8247ada402f290363b7228aec01298f1c0a8380a4f59e4e0618d4c4b519127a4d59aee040095aad347a3cb3e30980cc10569d2341d542f3e91817456c12550660818e781d32d206d4b76d1e7309c0aee043344195a91fb980256ab4d1e8f2449e8756a7459afda67a58d0a2c2e2eb284e768ddae4430810aa331392a6e02987fd8128181d025d93d4bc464f851cc91b18046c1a382f90d7dd42674d61b8246fd728905a0b59ced049c313f1b6dca87a960e9969036a5bb68f3938b8d4c41620818ee761c9e13815dc08668800479569a3d1e4c6449e385209d3904a469a37a4400eb4f230e0399202c8eaa249fa0c2b1801e0b18169fd30194e9185e86a10d40144a0421569a220720a0b23aa8927e830ac600782c605a7f4c0653a4617a1a8435a2d7282d622a99bc2431041bb5832b45d185930c2437433b564b0a960c51c1794aed1ab528034ab8327c0d3f1b6dca9c32d0e9969036a5bb68f3984e04668891a6922e12994c2c030c95ce41237a44e2e353105882063b9d87270a960012a5d2ad34791cc11a728189899f2d5a00254ba,
  0x18fdcccad440bd1b72a66085974c980ca666397cd992f13d124012b8e2ac3ecf6e9ab130c160900b0fb708ce31a173b84f17b4bb6c0fe6440d32008c429e0761e8819d8935b744805860b0467187db9dc278d0ba2f6976d8233437f32206995901878092fb2c769b149de48ca1cb3a173378980426a3d124eeeca40da9666a3ce400eb559503eca20b1040a771b1dce70a01e0268c3b1d528152c30e4e0075aacec541cb396a5006a330a53c149942152c486bed78fba644a00d28e469f8d80248eb55950701f65014467112e25dc2735b75db60860b1fcc887dba076b1e026342e1d9ea33134a0612f118bd09b02358075ab54910c1270c85ccde260109a8f4493bbb29036a599a8f390049a48d6558e03ea13a8c50eca10d106b4142b250543ad8b098dc12420f2dfacba910cda6cc865313119ce61c02084e01b2f3b04ef1b140850552a06006ef7485cad24181d82670a0c8d34ff4b9d52927630e0441f33054b0817a30e4edb954be6c7d7780296ab4d9e098c995b113f1b6bd54012576ba956662a079107f161313019846213b175d285fe971c08a9436a4bb1dee93b04cf20e3ab28063a19a228f390f92400ab4d1e81c040d9783a657603a90361cc1256cf5dc0a96eda3ce43e49002ad347a3c83a04ba249e02675651ddd89b77d206c7c0a52ccc7f2ed1e7200559e83e499e47e0e455323a7e55c198892ec0713e0639823865b2b679e02675651ddd9481b52ccd479ca6dde7c0a1fcba005d2acf41f24839dae81ca5000ab4d1e8eaca6732e9863684c064e6234ccc61e5f8c5029c0ca65dc21354be6c0095aad347b2315030032a10d1ee00b95a469a38505d7591c088f2ed6f09294366ed6e9265a11d43804651402a5840bd13f1b61c9db72a97cda8f390d96c012b559ec601e5fb74d589860b0480587db846718d0b9dc278bda5db607f32206991e024767a1c9da33134a0612f1193e15b18046c1a382f90d7dd42674918eeec0e98a9036980ca96669998de26049c313f1b85cce5f36a3ce49ab38fdcc012b732ad3a200f9180a233889712ee139adbaedb043058fe1543edd03b5c685d17a12c03b221849537014c0024d18853c076203d0818a4163b9d4ee33c04ce1243aa513f1b61c9c00eb55a30ec393b0756a7459afda67a2eb284e760048d601d3e918162e7f11546495412818660813e02817a13566656a33042c97880256ca55a68f6626728c940c2202c9f7f239f45c46a2d71bc2424c15bb586dca9f33084c6800e955a74981f0e1184eefb0bb5d100151d027034c9e52c007f3c0ec3d640aa06997fd82036a1e025d80e8c320729a9110caa540c00db2c147b8076920b959d6d238514cc103cb3e3f7332b5254490a961270c4fc6c00ab4d1e8c44e24926118875b3974a10f945dee93b04e469a7fa5cea941c51d1ee038514f33e2ae0c063a19a21c32d004a9569a3d1889c492e1f0661c02084e01b2f3b142007f3b9749a3d07804a102074ca1f9f86cbd481b3b01d4b1151e7200952ad348e3d15071471b52c4549760e68276a2b0e4f479c801569a3d1e0e1459f47e0f1bb5a3a7f021507808ffb006cbd254dc05307171bb01c3a04874caa6208e60948,
  0x123b0a3b064605d230b930c1726e928a0440581d884a727809dda22229f0cad72a951d6791601e84750c00e131a18a051ee00b959381938505364c3cbb69436a4995de5f17a0c38046514132ee109a8365b3d03a469a7fa5c701f959183e49a3ce65f3661c9d02f40a96000ab075d2402f960c63f5294b4dacc931040cea82402c8ec28ec19181748c2e4c309288a564691a691ee0759e6131a7fa5dde5f2a95030030b958e14161c9c2a5832b5e847540bd08a7c1601c62814e065364c3cbb69436a499438040d96e8f394cbb85e8365140f40e1c07e5f360f92400ed55888e66644084d47d79328a12f9b3acf3098d270329b26265dcff4bbbcbe552a06006172b1c2827976d286d4932870081b2d9e81c1f24d1e72380fb0e4e152c0024aed55888081d3286cbd481b3b03f4b1151e721f2480156380fbb290363b04e964c3cbfdfe973aa528f3935bf44a6c3f050faef5cc59340e018e800ab3d0e41cff3c505fe971c638e2560b00c32542a034d6fd28ad44a6c46144fc1493b1973163ebbd340e3d918a6bc018e82a5861c9e8f390f924012b559196e900b951888f85490ed45ae37848ddac3a1429f8db6e54eb289ec8c0095aad1851261e5db4a1b524ca1c022688c1b2dd1e721f2480256ab3d91844394d5286d2218524cb2763070089a2306cb67a3b496148e0bd15b0918419821201798da11dc03984d479c87c92656a36582eb28c7ee69f8d80256e855a3142650e01290360d97a962276400d6fd1ca684a6c910c0fc1493b1a0f195cc58faef17a01340e018e82a5849c313f1b70cb5f33085cce8f390f9240144923a9567a3b2f9340e659d4f6bf18a1e8835a1d6e82d66e090c4106fd64ced240bd1b72a0f924cad4004add6ab28c7daca15006a4f561c9d947236c601d42674d61b8246fd7288a273d751b0617a0238cf4d11a545192b3998213bbb1974c64bc69036980c8f449a599a666340bd13f1b6dcaa5f36a3ce400ab0f92448dfae376b1441aba04d416b39da06281a34a2eb6515602db9550df6820aa15f2cc10b2e9930194ccc72f9b325e27a24a05e800952ac3e5138bb8a22202a3dc025379c280ba81054b021351e892558080254ab4687ca2a16bd48729a8f0be44308ed764f8573099d2d132042437433b56583194c0d3f1b92b39d6ca2ac04012a55a30c41f81a84729a6bd4a44308f0be4f0b90c21201747ad8a40d8edc8a2bb92b38012955a30a81f81a005cfe4d404c6d324a9650312760e5abd40bd1c32d66085974c980ca666397cd992f13d124012a559543f01400b9fc9a8098da64952ca0624ec1cb57a540694f04394a1d0267981498612b67c8e131d831456a152c205e8e1969ddd9481b52ccd479cb3042cba64c0653331cbe6cc9789e893256700174ab4687e04e3385014c412ae0d882027c0d8ee70a961872770cb4012a5d2ad1a79811bc48055d40c46712760ddc5195b3ca9408ec19181748b84e41238b8d4c41620818ee73c04cea9437a4470091eb3a3343590191f0a2fb2c769b149dc2a5861c9dc32d85ccde260109a8f4493bbb29036a599a8f3900495561f67099d35873b41b82431041bf5c33b6288a275d7c5e80900bd3446,
  0x1119a00a3835044dac65cb0932ee109a80e3c1ba2a973b004015e7b34120782e648da8eeba4994e8130e010f2ea0f980ee957809c740976d807297779c5fc2a1101606db129a4365b109a8014a801ecda3c6302c8eaa229f20c2b1601e131a18a060a8e4e06464084dc586a8c002e530481b0b984eb3a1ee8c36a4995de5f0e0103661970ca634c650859af3129b03e5d87cd66738a5cec0119642bcfe3c3d88db3536ac7a402f4f06a3f5e50c89d02673d5db4246ed6e8435a2b61d6d233040ca7631b4c96b2940c656a28ec19181796af522b700501f8de6b289388e2a8b97e35a1d6e8ad86e090cc106dd5cc6d073099d322500693f1e6a08dd75f6cd4e402f8fdcccad400502571c6f35944a20d286449f8f3a04cd411baebed9a9b9da12017988211d8347ee6656a2302f2ac1a456e540694d72e212b85584a0613560fa14be6cd0415c1e329a0ca64fe2c03c2556675413d4a313f001f8e46b289388e281245ca1091cdc2712b2402e1601a356a15290011c6e28861101136b6cd668810a844057fd804270761e4d2dc850b21b6d80da801488cc39dc741e0903c7b048e52e3b4abf8547609c0ec4792c3c04e00a4401dcec3a0f03c7914be6ccfb58410564c0641e33095593d4a9a0c92016993f914f82c038c50f441ad0dae475380280fc4e194942e3b118f2ff81df4d6dd860b28e6485db1ff690d0122c2e0e98a3313980c9281899ce21f354bc395c1c569ce5f4b640e84a6c3f050f66a3499c40288dd1168c36983cc2cc159e1560e0050a4eec71369248e3e138921e1409de36277ba6042a3b04dfe973aa50704c3c9620251a4cea1b3462ca237445a30da60f30b3056780049dd8ad471a03c730206cc81d2fd186cee13d2ddaf17500290ec3c878b02c85db21ede8b0b8d8118cda8d6da0046a190134145cac2101d026c7211dd2aa9720e81272ba8f5380093b111c781c131cac2101d026c7211dd2aa9720e81272ba8e52efe15406d5181745ed90a161e5d50f6f3c04e6c08c0efaef389acd03d4e46e88b461b4c1e61660acf0c594436680093bb15a8e34090464972b08407409b1c84774aaa5c83a049caea394bbf85501b54605d17b6428590f6f1b022691b808010d9a31650051dab038af2301c7eba19a6d002e03cbe962d413207479753c04f03bebbce26b340880a25361f8287b140f5391ba22d186d307985982b3c0c4fcab07002852776389b492471f09c491007850133bbb0ea94a40d8717aa3992176c0d0122c2e0e98a3313980c92818a5cee67384bc3a37445a30da60f30b305678004ba4f0257a48f06a0f11accf814c1056fb5841e324c06268324b56264fee0128b00efd993965e2f41ab838ca10ab444313f425569d78335e6ab0700284e26d320fe4e248e83cbb8badd169c0c8c8109b8c8d51f0615c16ccf814bed604c0612d58e012bf664e5978dd14ae0e2b444b9370880a25393c04eef2f87008c978a65dc1b2d8c4fd0955aac1c00a13b1c4da3d93892200f0a1f2cc10a102acb3aa05f5401ad16b8de1237656837a80284da642b4602217c86e91faf4b062e8134a5a6e768002551c7518c3f74900be58318fd4a52d36b1ecc41033aa0900b,
  0x14fc84cc1073414c6a651c74011e6a3295e6422b0461258548ea88e0bb5046918435e3f2017b6582a00d3ada51daea7e42660839a0a6353110164952938191fb99355b2a18b884b295db8570a38eb965e009649994af46190a24a2346c4ae15c38d5a500693018555e93d680096b90a44a8609ddf6178baa002a3c04dfe973aa500102761d8730181145712c18b804b2b59b8d5a4c0613d4a48059160b29821c600394bb9e42fe152783501b547ea4a18fc6202d667064b4a38eb1e52e597b2de40093c095e7d3b19094466708592f766a1100151801d06fb17a1a8435a0d69b4246ed61d026a2b61d6d233040c6a6169f10af66fcb000e6652bcc8458288592f766a1100151801d06fb17a1a8435a0d69b424169f1bb582202dd0ffa2b6092a8900bccc108edc8c6d342bd9471d6fcb23f526ac3d24184ac412f0e004a5aeca579908d0483231e91c179481b21ba1557a0096c78e0500c4085f1d8347ea48c7a3599c5206c999e515c3804ae35693018555e93d692c18ca6087180485fe394bb561efe152483101b525627188112e072b6a3a5a24753864b4978728e3ac794b965e9b779ddbc1d2e52e7600813b16caf3e9959f526b33a3c2f9333e3b7228aec3a5c23a9e42ff6ac3d24184ac4e31024bc39d2d151c740129813b15e7d3292a081e5ca3177881a020668e820ae0f6784aadf4292402df2af22a8c6e8a7ecc800b657a689646818309eb426ab658317109652bb70ae0a0cf93c05cb2f0e9708ea795b500118813b15e7d3292a042e8bc4a37444906168c34ac41a60f6b338c2cc159e12f0e0049e30af3e9288d01aa351ff22184805f1db9496151f83ca0628e0bcb57a915b9501a537a2371c71800e52efe154059e192d28e3ac7949ddbd4b9dba5a32b6a0024d02762bcca500e33c2675729e52cc2208f012a7718ed2400631d8e238800693f2150c7dcc266b08dd75f6cd4c01217435144ff091cdc26f2aa402e1401a3d6c1729801187029861e8040d9903e60a30d9e027a4bb1dee900529d8770e37882c4100018cc25310434a18fa7e42d611b984cd5aa3aebed9a9c88612017c76e5258547e0f2818a382f2d5ea456e540694ca61601854aa6e092371c7171a98827349b10403c04b0dca394a1d02677765206d473206808797507cc0f013bbec23b4c064b4a38eb1e534b9dba5a32b6a0024d01762bcca500e33cc32e2306808797507cc0f013bbec3001540efaed380800a25651adbb0c1642ed8ffb4c585d1989a50311ba224e1eb461b5046d307b66ac61660acf0978743e6a1d2e08cd69b778024ed6579f49446670309ab027dfdf4297cd9a082b83a3e13811a020668b5b079723e02000063734045766f369a40e3c1ba29fb32002bd346a251184aca089ac706d348100024c380c7ab60f2ee2e9c0cae584993f8b00e314233042cb7926dde7c0a1ed927f3d9a5b90a16436db01b54605d1ba22d186d307985983d4e0acf11789325ef261824830800ac96aa958820df62f4335847421ab66a741ad3563d456c125512017b68489e0d198211faf376b0a191195a2071e0dd14857b25e1ca38eb7e590f9ac760d2384801d2af46989921e5d9bd6e3d120140400,
  0x14f069431fa1bedac2341055ab0f40bdc5a8249061907b4ac4d974c8c4153af0980ca077d3f0525e6176978f65b0d4b63f366cd587a9c0c9690af64bc39471d72cbe67383ec900127579c0d4381241432998c26d7d0415c1ece313f4271efa1492016f957915464a8613d692c18cada8475394de864084a6e48d8319da51c17ba84d217fba672192d28e3adf963965efd99002851e7335194af4e1e8e0629f0d6835aa2b61b42433041bb5832b44014274b78c539372e1fd43adb7048dbabb984d2dba3aebee9914805ea00d476a29f8f18e72d411b5e202202a5030213824e24ecbec585d0282c6678978728e3adf961f648d9ab405303a048f5391ba22d186d307985982b3c47e6c0093abcd4381206a5b2a66bf996f8179f50415234b492a840be8cc10a0288cad4950c6521c42bd9471d6fcb267380050a591c7435970af3e18834fe0aa0df0817bb2a54c83db35e67e0a1ed8c6c089a5b90a16436da857b43e6b339c52e76008cc015e7c350f0353cba4b0632017cad451da8b5046a38eb7e592969d05ac008f361acaf31ce4287f799eddccc9526032cb41a6d002e50920164553188206599a76604752130184b563804ae35c9481a676a9557a4f5a4b063290e2e4dc2202884e01b2f3b2fb0282c6626940c24e1e515ab50468c0bcaee6e9af35ea48f83a5e1ca38eb965efd994ce707d9224616d9ab0024f1f579a870249b3e90015a01d906f817a0d952a66ccd0af67ecca6738002bd387c3292835331339eaeeb69368486608376b6656bd08386369b7e580094ba170af3e06838fa40056807641be05e83654a99b334ecc0c81033cb48e1c42bd9fb3299ce096b231b4c014294ae15e7c0d0710a2c03d00ec2f402683299771e8287f798c508007e335387c3292a660c26ac09f7f7d0a5f3668223e131a1ba29fb32002e15e9d2511a60194cbb936803d0505cfe3fbcd992a4ea3d96f84105502fa82aa680352202e8ad824aa06e8a42bda67380050970af3e19cc4460d4b4081d3107e8d30194be96c81080264cc651f0352a040d51e3345c1856b60f42634bb8b80208b84e8d91e040e9883f46980ca5f4b6408596f866bf9041540bea8035a2b6092a5330409c0c32a9c9aa4179f50af699ce096b231b4c014294abcf8470d07038ab070015cac07061270f4ac4da98d8c415b35693639192728aee503195dcd1f078f0be43248ed753f2173099d35896b55d6d26e090cc106dd68c6d6a00d686fb4105502f7640868a8766a106007169fd30194ec6a108c83aa85e7d23338e3001cc04cacf3bb7a077d769c16e6d1001596f24dbbc466b0e970325a1ba290af64bc398f296fcb2973b002bcfa6a124916e5406a402e537a0011c8c381403127852382f24182371d2782c6626940c48ea89387b51fe918425e1ca38e8024302742bce06a1c492891a172d18717b634c1f0abd185982b3c0024f18811a871050f2e518bbc40d01033474105600844196c9a1b230632969cad66620813018675413d4a480591582d5aa48861258547e0e8e0ba456e5406946372d8614de88dc749d9c4b81864b4e597a6ddecb791c600c79480204b6579f4ec64230e19c236bc7db2c150069d6d2,
  0x147c28769b0c9693af03abae8c36a499438040d9865c3298d31942166bce67380f976973b00495a8c8579fccb5773099b42474d79bb5b8f0be3b72a10d65031a2b625ad575b48cc10319e8cb3325ab1c02571ae492a195808a40d72cbcfaf20d9865c3298d3267382aafc5e83a0be9001541be10af67ecc9bf2c51c7401206b32d5e9c471413c0c27ad09aa4960c48c0b94b4c8aa6004a8c64a241ea251617248311ba225620b461b5846d307b66ac61660acf00093c61a89627c4a2c2e4906237444ac4168c36b08da60f6cd58c2cc159e24c3092c2a469a4705e327b1c02522e11ea4ce41237b89481b548054e45610818ae61da552f0e63ca400d4642bd187f3b9c09c1032b50ced2950c5d42694dc9cf5d8e0be3f074712e42ff0c969471d004b1d0d457a30e06226899d6d273d74cc108e300cad4950c652bb2aadca1274805c012c7423918703106096a72340cc81025430ced572cbc012d5b2bd346229128901b251ecd42023c3e6ad5aa48861254d8024caf461c0d43b11120e4f0238900a0093438d43b110808ebe189f935032402c8ea7320408aa333b54940c26ab6583127de5c42594aedc2b82aadca1274805e577347c1e3c4b3192a86fb4105502f7640859af34ebc0fc143ec904a69360456e6d3499c325a42bd9cb2f3d96d974c980ca5e6199ce000d457a30e06a1086c942f8ed75cd3e3d96d974c980ca5e6199ce242ff74ce5bf2c51c7401428f3515e9c38188364b43d106a309b505ad437da082a817bb2042cd799f8287d921ecb6cba64c0652f30cce70857b0015e6a31890364a2e9f8281e021f6481d2f894d2ee139b022ed381a4ce2023bc67f0f9ad2e76774a8024caf3d1a876220d122db183d430590b6e1a0226d348900a0093439e06a1d8884047b6c60f50c1642db868089ac70040000c7ab60f2ecde240288c80f19f9b58c213506cb6071e43e6b4b9d9dd2b014c0e81200932e15e7b1e0e08940779c4fa6b359a0365b109a80126579ecec3811900632d054ac04514435eaa8f85064b445534a5a7416b0024ab857a60dc631a4251817910c122b792d54a80d6b008a6bc950c65a0a289491ee00a00c2e560c9688aa694b4e82d60049970af4c1c4c62d15c1e3305b3268330955be0529d9812016fb5811d484c0612d58e012b8d7252069557a4f5a3965efd990025ab857a60a0440505d22b746c18a80d8e288a6bc51c75bf2c0050256d657a38a0021a4f6e13f244485a0c00c449e092003804112502c8840054564c434f84c9c3f504ee900061aa402349fdc67a478a0b414018893c124007008264b06914840a89c94829e089347ea09dd2000c353916d90a3d4585d1bb5c66790215405303a048f590ffb03b04ef19fd2e7600933b95e7c3b1a870200d5006d4775d24ca740987008797507cc000a53c4ec1a9face5431260325b0c27a94a6f425c0c900b46e388e7d93c145c0738c007301169fceeec5be1d30194ebc2903681df536be3f0528e6476978f65b0c9698f2972cbe973b22a9a52d33ec9000ca579a8c6301206e6d0228ae258317009656b371ab4980c27a9497032402d6f87239f536be1701c6287a20d682d694b4c8aa6314f9cf21,
  0x15c8f80800018f40e3c004b56eaf3e188a01a93034a2522aaf4a6f40a00e58a146e382e5338c0190211cc04eeec65d319af381d8a9036980c8fc14783168e6497985da5e3d96c325a63ca66738a5cec0126579f0401b3a414e3001cc04eeec81d884a72a40d9e0c5a3991da5e0d4f2036a8c13daa461ea712f0e63ca6973b109b4d63802000063d038f001275babcf84647a7267055492d4664081113a676acb1fc1b2318ce8e99135e20a00d250311da8a7e3c93878dd14978728e3ab91f01000031e81c780093b556eaf3e11ab4da1250144ddadca863427f28e3adf964a4380096471d0d65c2bcf8620d3f88d03b11e5d41f303c18b2f30884da6b1c01000031e81c780093add5e923e06c8cb546614a00a90dd133155c8f80800018f40e3c74c89401a51c74012d93add5e9e2227414515acb0628c4ecad44ea13505ad2969b9da0455337e58998aae47c040000c7a071e24617233a2d1862b3c34c1e6166476a2d788250309387a5e1ce991280349f8f28e3a0093b556eaf319d16a50052313b2c18ba84d2b513a644d78828034940c476a29f8f24e1ed427c664b233a2d186d307a461661660f5382b3c4997e978728e3adf961154ce7684a5a7416b2662ab91f01000031e81c78005babd34635fe1cf6c6129a4d81134b72142c86db6036a87cd6973b358e00800018f40e3c004656eaf4d0f24a30928d2469a37a4470a0388b533155c8f80800018f40e3c004996eaf4d18d7f8976ba048053a04c46403bb998820618054ae23704a06993ca58e6931e110f4a063ca4426d358e1723e02000063d038f2131a4e0653315004996eaf4d1c070a050084db095592016b64f91cfa9b5f0b80e314393567441aca863416b4a5a6455318897437db2df0820aa05ee7b788b504857b2371c009649992af380e1420c27a94900b25c0c00b657a6898462227c96e99cb7e5800a14b24caf461c0c44b59930192a1892e072d22add41095593d4a480591cfa2e03a6d7c3143d106b416b4a5a645531893e712b14ca62d411ede2cb7c50df6820aa05ee857b0024cc9578e0401729805842052b898ae637048ecc839a4c78091d91dfed9119acd0113e0ccd638789c8da695de2008001261c668b018f40e3c63ca61f350049a10b757a68f4701c0814001610814ae262b98dc123b320e6931e02476477fb64466b34044f833789c8da695de2049874daf8627e358e2138f2402c080023a9c668b018f5f2af22a8cc8105b114950c33b549eb49612dd339038f18f296fcb1cb2f87cd4f6f165be286fb4105502f742bd8a65346e38e2560049992af310e040174f8c2475492c29a84d4712c325a004b24ce857a30e062259f48d031701d36be18a1e8835a0b58c44525431cb2f16a08f6f165be286fb4105502f742bd8012d64ad95e52229f8900b182f88ea74d128c8103dbc596f84105502f742bd8ced522a8c950c72cbc012d64ad95e6229114beee4f870081b30cb86531a61f5e5339c07cba25360024ccb579fcec380d86d52015391400c352004d06aa00880a21383b04ef19fd2e7600933b95e7c3b0e0481a4f84cf2963b93878093895872910b00cdc8846ad42a522827a43536c08daf55,
  0x18b2e03cbb378900a2320265dc374532e024d56b884ae15c1401a537a2371c192d1556ee5979ddccc41030c02a5711b8247370b1e5327858016caf489ece038104f1544681c19184a06425564f52921849b8b2e03cbb378900a2320265dc21351e828b7239fc367d790bd0637450024ccb579d89838809b56c451014e58a10049992af38148701729cd9d02631b1e5b7475d7d3f1e9027a56026a195af55920c247094605d22cb73d5db4246ed6e8435a0be992f74005506f893a7194c81e024727728948280347b8076920b958325a42bd9bf2c4ea059a84a2a1c00af3f9c4d6313bb54cc10960c4c67a94dc896ac8e0bdc0258fd4a56bc71ae5ac9e2903643082aaddcb2f249f93a8132b5e8435a0be9001541be10af6a2a1c00cb57a451c5018b2c5f1fa94760cd611a302ed9ab2461726184940d217fba672636b5006b437da082ad587a05ee920c320f6b3a1a5627181746ed63d4cc0855234d3fd2e857b25e1ca38eb7e59016d45ed90a16435bb0f9a80288af471fcd6393b818becb149dc01255901a0303be9ddbced2f06a547d920964c071e52e767b78874c530194be96c810cce7000663295e9c350e4c41e5bc55723e4c06408004dbbc06373e050d0115d9bcfe6c369a4009c3d1a84a06930000637028f8d0115c078d6da5d9bcda69800a848057fd8042705b9d1d8de4dbbc466b0e970f92a0d9928c3693a720699a4bb078093b4000e3c63ca66738a5cec76920033194af388e1902673d5dd6d26d090cc106ed6ccad70050dd0de31281a92a1899021295919d504a981201647244b414e964945108c0ba3e149170c9060720948d346f488e140713a1155304478c502b91f27032040018d7e998a80c7a071e064b4374537e5800932dd5e9a3a35254313204252b233aa095302402c8e4874cda5a0a28948280347b802e560c969bf2c18a048aa98223c6e8a002e15e9d4c1c4c47412376b6dbabd086ae613515b0eb695050a66080b00e65538bcfa0074378c44718121fcd7883a66c940c4b64d1da8a4e1e5144352786316a3dc070241bc8e1b3a064b49787084da998aae47c040000c7a071e0024cb7579f08f2696514a288318d11f0a920c2464848b84e4120c96933155c8f80800018f40e3c0d9d0426d3791c01265babcf870241c5dd4011120ef411d025ab5446c24729a358e00800018f40e3c0d9d0426d1ea4ce4123791c012691add5e7c38121b2fe641a0223c049b4d23b238900a2338bba80f19f9ddccc41030c02a5710e522c794c3e6b4b9d9ac70040000c7a071e06ce821368024cb7579f0de47aac9060d67f48e131d833a66c8c0b80259265c2bd208e3e188a01aa2bf9d2c98ec1a5b264605ca288318d1af5547c2a483091a68700948b847a9339048e33c37b894801610818ae61da54325a63ca533155c8f80800018f40e3c0d9d0426d00499a8b7579f0ef410ba360c915bc705e5406c7ee6535e4a863290e485fee99b4b64c514418c5a8f70064b4a38ea662ab91f01000031e81c781b3a084da00933516eaf3e1c4dd3c18ca6e52b5e4705e5206c8610555ba402e8d64c7ebc00963a55e8e311426c8f4e4ce0aa925a8cc81022028ced51ba293315,
  0x14f06a3f5250c7dac236ac3d24184ac4e302e8dd1168c36983db35648c2cc2cc159e12f0e51c75cb2f25c0d6e3e2391c62814d91977170049e2caf4e920952c1894d6d2b6a2382e64084a6e48d8319da51c17ba84d217fba490a38eadc7c47238c5029b232ee2e008f399a8af4ea40c4483fa61842c03925502f4319821429c995a2374537e58b80f2dc7c47238c5029b232ee2e0074abd3a62244793c1a6a13d43228cc95d0481ea70c6bf9311d6c8c83aa86e8a4bc39471d6fcb2131a4d9197717002bd3a471811c8d2623ad83cb98b1f5de005d2bd36460289594233712e06b80f2dc7cbb8b8015e9d4d1a88c2027350c810950c4cea896a74900b4fc7a52b222aa5a84f254c2088f8cc95723e1ea70080031afe4c47018f40e3c1ba292f0e002dd5e9d4d1187c3196a7656d432040cea894ac8900b253288e4874c89401a4fc79a84f22aa4c6bf9311e088f5b079723e8ce2c080085b70063734044da6912490d64d4dbbc0e3c1ba292f0e51c75bf2c5dc5e131a004095e9d3e8c09ace23aa8eede32b3e0c8c76d8072975b8f5fc2a0100202da028e00e3c1ba2a973b0e97136ef0042204af3e9ac9b5f7509a409e74c89af105006928184fc79270f6a13e4c3092915cf576d091bb5ba10d682fa40054fc1441be0fb24651104b26a2a1d9a844ea040e3c42bd92f0e51c75bf2c47b8001228c4095e7a389a8a03125c89d02650069d75f4fc7a409e6a195af5551c7592f74005506f842bd801257332d5e9c471fca0456d400546a313fd2e386400204cc652bd3871220a9ff6080b69d82735329e27212014466e5c4c097034e064426a4cbb80102772d95e9a3d91880194ec69327f84230580783aa85e7d231165b0228c6d36be3d900628466085961b6ad52443092c2a3f074705d924446e3922530c9686e8a5b91c0126579c0701b609113e656a135672a18ca48a0096479a8ca5b2bd348c381188ac12227ccad426ace5431949148eaa83232131a96c09381928c6d37165c10132ee0c9686e8a5b91e3f076ad52443092c291c1746e39225318a1198216586d9244004995e7b380e080236bc11b35332b46402f741363b7231b4c012c94c79a8ca57a30e04622b5e844b32040c6d3940c656b396c30989f25c0c8eaa229f20c8c1601e12ab33aa0627e4dc5890c25c10132ee3d050faf217a0c6e8a72cbd6e4729bd0325a3f86dab54910c24b0a4705d1b8e4894c012665abce0380d86cee4e650859af346e39924400499a8af3f9c0701b22cb142b72394de88dc7064b400933255e701c11002c210295c4c5731b82476201cd2622028f088213531e522537ae83cb7238024cb8579ece0382011d6c5393c2c00af489c0705377a68e87c238024cb75791e7821351e97c9a8d8c508cc10b2e024d56b884ae15c1401a555bb965e777331040c300a95c4c794b24a61601854aa6e091cdc2537a2371d2785864b4005b2bd22701c14c329d8d264ff08460b00f07550bcfa468d8dd1400933296caf4d230e0511846daf422598d4c648dcb618444f92e06537a064b44d56b884ae15c3965e00933296caf4d230e0512346daf422598d4c648dcb618444f92e06475541919098d270329b,
  0x11c0247a401da48e04734b72142c86db6036a87cd40119578e1eec810a002acb7920df67c0a5086a7f3bd150ecd420c00e2f3e9eddc2d3f9193e980ca15ec9d1f2dc7a0200014706a089b5b702153fd2f01b51a5b90a16436db0f9a81c784553505ac4d59ca83e6264ba1fea38ebaebf2017c7ea4d611b66acd587a48309589a5e1d1d832302e9185c9861234d0e0123d200ed2525032ce868f701c08e008cabd3438038c5962f41b2888cd799f8287b770b4fe980ca6c904b563804b2b5e38d7252069556e7d9206cc8900b897126b205186c8d84bb6c0394bd25d922183f8547609c9d39034c9e52ce597d2e769d1f406d525032ce868f70144a4140185cac192d1d5cac220a9dc67023b1e52008cabc7a400e3a66d2818cb5aa660818c90b98b23dc0512905006172b064b46599a747c00954995e9b3e1c4941a2401c627e169fc907a4c0b45e805cc58012a932bd367131928909c1e11e4c4d928196743004655e70238a9fe9781b6c710536044d668129bc44475d119344880da8d2dc850b21b6d87cd63f5273c853c1a50c7dac236cd5a4c4d9281967436ac3d24184ac4d2f0e51c740119579c07847791f028ca109fcf6c97ba002a83243350830038bc947b770b4feb792a6032857b2747d1fa939e429e0d2863ed611b66ad2626c940cb3a1b561e920c25626978728e3a008cabd34701e12134380dc886000934915e7026c08a2b8960c5c02595acdc6ad2627e52d322a98c53e73c853c1a8fd49431f0c969471d72cbcf6ee4c0653a3e239f59683a1a1800d76a2d95e9a380bc950228ae258317009656b371ab4989f94b4c8aa6314fa8686239f45c0718a11982165bc8f8143f9ed92f74005506483dbb85a7f4c065364773c853c1a8fd49431f38a49ac231d025b3561ea724c400c9690af651c75cb2f4e8f9ab0f490612b134bc3846685b8f40400028e00e3c004655e6b1c10204515c4b062e012cad66e3569313e473e8b80e3143d106b416b4a5a6455318a7d437db2df0192d3965e2d3f9eddc980ca747c008f399a8b657a6906702435a8035314fa86fb65be28a8741054600740bdc5a82641ecfc143d9a84005129bd74463ebbc5e8042bd93a3e6ac3d24184ac4d2f0e0047a32e657a6ce03c1111c152c18ae62d29b9268331c17a64fe453e47ea42c03b593c2f41b2888313bb35e67e0a1ecd42002894e47d2e3c04e1c6f4ad78edb01481afe1548610555bc0d3251293bdd2900b8f01214019da008f700ed24172b23612700dc8860192d31e534b9da747d01b54940cb3a188cd000934655e6b1c101ca7425308823c04a9dc63b491c036394d4886125032ce87181f49c9117b6428590d6e9a89cc794c3e6a0057a747c403d051dee93e934ed003806e076b1ca5e342e7f14d8f293fbc16e3e2391c62814d9197717939222f6c850b21add3513a1f35004615e9d1f050fb243d9a84aca10138fef025c0d6e3e2391c62814d9197717002bd3a6a270ba2f6c8ddae142c810aa1add80b680118873f8d653201e828ef749f49a7609c0d32794b1fde0b71f11c8e3140a6c8cbb8b8015e9d3a0f4941746c191eb68e0bca50c90dd2583195acc989f94b4c8aa631121cf21,
  0x10032d5e020819db0653b5106a4b5950d41281898d8f2dba3aebf201a4ad44e99135e20a00d250311da8a7e3c9387b509e978728e3adf963f6649d1f464702f41d05f4800aa0df0857b0024ecb578d13c515aa3e0e8cc2c785e9d1f476a2d788250309387ba644a00d27e3cd427c6470978728e3a0093c8196af1a2d519852802a4374960c656a274c89af105006928188ed453f1e49c3da84f930d252b225104de911c1128285229f058075cc585e804d06532ee0d96cf4143fbcc62844bc39471d6fcb13a3e8c8e0fa2d003355e6a0502a584028a20c63447c2a484d0c968e21c5cc5934194e8f8012657a60f86e22068684028a20c63447c2a484d9393daa4596ad09c0c26a908c0b24904325a4bc39fb328c8e0e21c0d96d731683c648a7c1601c5e804d06532ee3d050fef34e8f86284003355e7c37128827a313fa56a274c89af105006928188ed453f1e49c3d2f0e51c75bf2c0d96d7316a0a165ab4270309aa42302c924183c65fb32229f0580717a0134194cbb8f4143fbcd3a3e18a1000d566abcf84a22cb64c1b38870365b129bd74464d06532ee4e8f800af3d9a8704414be6ccfb58410564c06425564f528020cfc2512482ee3d49930191249136ef038f13a3e002bcfa6a16c904aca3594dfe4425c0c8e7d1701c628466104f8143f8b56f153dbb85a7f4c065361c87cd53a3e8c8e000af38871bc76803b6c0394bb1e534b9d874b87c0a1fc5a7b77260329b0e2747c007fabce244299a8c4ff4b8e1910f9ac6470cb791f0287f169eddc980ca6c389d1f00198af38904a66a313fd2e386432c5acd79c3e6a9d1f4647000579fce22d5018c3eebafba6452b014813ca00d35e209f8f25030d427a4e2526184585d2522c6ed6e7abc0896da1248e131d83376b68c0bd086b417d245966b3bd150e800a8c00e837c0bd06857b25e1ca38eb7e59191c23dc0512905006172b064b42d3f9eddc980ca6c389d1f00196af3f9c45a319580a5a0aa0a15327f229f0580718a11992a65912521c74c89af105006928184fc79270f6a13e4c2d0d90573163ebbc5e804bc39471d99ce2323847b80a2520a00c2e560c96800af4d9c43802950c682fa96dd100159027906f842bd93a3e47b80a2520a00c2e560c969af104a061270f94871d322500693f1e6a13e4c2d8c8e12f0e51c7436413ebbd73160032d5e9b3891298ca22335e7301940efa7e0a4bcc2ed2f1ecb7339c2747c7d77894deba231ac820057a6ce21b20c2644304605e4a4548b2d952a66a10fc141801cf6ee169fd302d73b40c44799ce13a3e47b80a2520a00c2e560c9685e803ebbd7316004995e9b388685aac70094953371ae4c81029034ced52aaf6584072cbd3a3e47b80a2520a00c2e560c968faef5cc58012657a6ce2620d11c806316cb414993f914f81b320b00f461b0c4ef497649d387e0a1da003c049ecd4394b8800afe2988cd0c794c3e6b4b9dc64703b4923dc0512905006172b064b42f401f5deb98b094deba230015e9b389ac82bc950c4a40d94870aab774cd92145004b24cb857a38f8622806880821601d907b189dcfc143d9a84005129bd74463ebbc5e804d0e0466835044dadb810a9fe97,
  0x12516a0a5624939f63e004a23c7f341385c5a23b9ebb4026c705e6408486e8676a98cf52c18cad664c061249c0094478fe68271285c5a15c2521078c8d8109ac38cd16350d80208b73d090b211368e4d6fd030017316018f534195b1153318129b13af00282801053f9a0ac11368e4d6fd03000063d5b116082b83c6573164d065327f1601e12ab189f84a6c4ebc00a0a001fcd04917138226d1c9adfa060000c7ab622c1057078cae62d0955a68324805a64fe453e0b00e3143d106b436b91d4e2536275e00505002807f341945c4d01864ae15291c82450069c5c0535b23897003cbbdd276099d5286f48bb4bc1f2e9f8287b2d9e5db4a1b51cc83d4e15574170752488009449dca7c1c86c96282402e86d723a9db75732041cc263187dd723510693f1e6a08dd35e6bd4a3c2f90dd0ced5960c656c08ec191817769783e5d48c2db35627ab8aaba49c4a2c2e8cda88aa9820ae12901b020668b5b079726e110144a6c3f0520f194d0cd763f0300006373d96c42673414637445a30da60f30b305678718f14234869000a0a1a86c012893c05ca8e3e06c971e4f069a82351c8daf527507e3c2f31042437433b56583195b023b064605d1ee038128aaba7209652b270ab0940c27ac4caa726a91f8292302df36622aa6082b84a406c08249f8668b182fa0f195b07934335c9b9763f110140c001099c063734146007977ba4ec133aa50de911c1219021769783e5d129b19af33f050f65b3cbb69436a39907a9c48c2db3568dd1168c36983cc2cc159e14234718f1f63e1a86c0a0a8690292440049d947c0d920349f8f28e46d411ba83ed7a9188211e8119dab1d834b0628c7a4ad785206944a41401864ae720928468170700250d8381b8c85425372157a340460762368e4d6fd783140c005cc58426d018f534195b1153318821189eae72095c2b894cf4a00d2a95030030a954dc1239b9150426308186e53a04cee958fc1ce2e029ad87409471304a6c4ebc0fc143d96cf2eda50da8e641ea700a0a718f02e0e628e292440049d927c1c06c9168840adf82983aa9f2af2302c947a22a98927e31040600732b5c5e86a10d6824773d76382f90dd0ced5960c6564616a0a8afc4205502f77d8f9061c004a23d04649388c2675d65d2d16f090c8106dd68c6d66e8ec0141731988e35a0b5a8686310405c0733aa0627e2402c8eaa830ae13687e0a5f2af22a8c940c32b509ab316a0a8afc4205502f77d8f9061c004ae08c9271183cb98b2ed1a9a0c8d810998c0cd1c350d8020ab64e11674ac0100292449bab004009890668ac010021a4098ab004007d8fa5cac01001c63c95ab004006e8ee50ac010018a388e2b00400508d21aac010012a2d7aab004004187112ac010006a1b2cab004000b83876ac010000a0a072bc0400560081ed261ad68861660acf11a174983717b48e52efe299a804710e464710f9a8015e02930920b260d9ecb6393106a54cd051f45a071e4ce709d1f1c438cb010015e6a01040ced8329da883525aca86a074b2650313187e5b7475d7e3b0690279192795808a2886bd551f0a37a46484d1c06e4e34a0be9001541be05e830c9690af66fcb1fb324e8f8e21c,
  0x18ec19181748adca80d8fdcca6bc004ae4cd447140ea1746c1922b78e0bca80d8fdcca6bc9513a435f00411d68e3f9a0a02e2d16a52d38fdccc41095138ca4d179ee835a6d091bf5933b49d47566bcdba3b0049a08d4471fcd04e268550afc40bde883564086868665a0d061c00501982f3dda2102b7e0a60eaa7cabc8c0b251e88aa631040ca4d24938ced2a0d69b4246fd65f63e6e8ec012a823acfe681713842cb41b248c2e2d335e6009447a087f34138ef084805e402f46c263b72910c2504692d563f526b08db277640859683171d59af30049a08ea6a238fe68271d6e528234705f1faf3a04ce790a783521a9a8e40a11a00208ea6cb249c77b94705f282d47ebce81339e429e0d486a6a39036046d73aa846800933a9a88e3f9a09c2e3ac212017900bd1b098edca44309416a4b558fd4801266ba38fe68270b8ea133bba4ea947709c700978d887a99810a9ff698b0ba33438094564061da6e3714920c12c1891d51270f869012a2d00499d8d53c1a0e8f7401d594be6412c62cd2402e86d723a9cc81033b54c61f960c656c02a98a524875c8d441a8ed453f1e6a08daf55920c1b311918752c1858d0927128b0ba338b8ddb9de7181d88d6fd870b04405783149eb15cc585e8084a4216dc7fb64426d018f5f8294d0646c08341596c457cd99331822aa4668e0f9744a6c4ebc0fc143d96e4e28508d12a2d86901f63e1a86c0105471f0364b3139574915b80251056c1545c62abb6874e61350daee968b8c780075320fe652712497576d0e9cc26a1b5dd2d164a08c8101601ccea8189f8900b23a90980c31b4c96b2718f00129751fc9c441712046d7a93563d1e17a783521afa8e46ea1339eaeda1450daee96899020675412016475213018938913d6316173f05319c5be6cc45549acd103b1410b22202bc18ab632c2db821339a0e68f3a476e46369945764b594a0962f41b28911ba22d186d307b66ac61660f5382b3c3b4bc1f2e894d87e0a1ecb67976d286d473228468e31e3ec7cac015248800939f03628abb6874e61350daee968b250464080b00e67540c4fc480591d484c0613d62fc14be6cc4554c10b2b6329a0a3003cbbdd276099d5cac21031c84a9721c8246f2a85006ebaf864a920179501b1f839c5c0535b07cba253638c78fb1f434814922314701707002391a7623cfe7a3c188a04a1e0b8e8e9771e4ec133ab9584206390952e439048de550a00c32542a034e2e029ada0251471ccd2655b9660a6228ae1c0257292dda5e0f9744a6c3f050f65b3cbb69436a39907a9c48c2db3568dd1168c36983cc2cc159e05e83651229244628e02e0e869015802718f00128939f0364b0f2e4dcbb1f8880a0600084ce031b81414005b1a448651150daedbab99020e61318c3eeb91a88349f8f35046e9af35ea51e17c760c8c0bb25048f5b0b00e5286486e867540c4fd2c18920172b5991d484c0613d62fc14be6cc455492d58e012ab004a11a3ec7ce31e002510572361202e3158a042a78315fed91099cd05a80a623f071d0251c4c1c92c9eae3f050f65b3cbb69436a39907a9c17a0d9448628e29244004a24ee53e06c962b84da20eaa7e0a48c0b7cabc8aa3,
  0x18935eaafc14c585d2442be6cc4554c251f19c5c0c97042ca662a3345bbcbe6b7ead8ca1c022e62c2f40094d81f2ea68667e0a06c502133bfdb2bb1f81800031bc6edd0e1642db8e31e284689516bec7d0d20014140090238f87a3c1a4a8381d128aa6294ac8940c32a9c9aa42302c927e1801c5a82642849eb17e0a5f36622aa6128f8216533155b1945e80129b134333f050f69f6cd5a4d8e4649ca2880c95ce4121099d763f03000063747a25f63e02828007c381b8d2384429cc84a2302caa6224a2a52483187dd723510693f1e6a08e57736bd4a3c9e8ec19192728a203257390488aa927ac5f8297cd9942347d8f8010882b619098471fce06e17285644a064a0624f58cb5aafc14be6cd04159982107551954e4d5211816454092514dbab98c3ee6133ae46a20d27e3cd411caee6e9af35ea51e4f4251ec978a65dd1d832324e5144064ae72093ec7ca11a001b0ba471ece06e4fa1a84221701c62814e0653719830ae0aa9169f1580200421b4c84c11502c02aaea54317209652b270ab0948c96c0a3b064649ca2880c95ce412718f0011e84321308e381b93cac70094948c72aea5b022a034a2520a00c325739048dee252005842063b9cf0133ba54ea901d025e3621ea66049d84a3d92f14cbb8f4143fa264b0a8fc1ca6b60d8a1763f030000637718f02e0e628e00a0a0023cf870348e112da35216002a7fb6616dc0049204691c274081f33074bf4a1b3b84f4775bb5d14922001e0750d2403cb98b2dd169a0c8c8109d8d0dd20350d80212ba4c23c5f1db9486bf2818ba84d2b6a3a672640837eb8676c5106b41ad39eaeda1150d0c2e038c50263530b4f89c0c910169b8c91d550615c16ccf814bf5624952938184d462b004fb1f002591e84321304a46571bd39a20d5d026a0d69cf576d08a86861701c62814e0653719830ae0aa9169f0880b24a29d75f900be3b7231b4e503195acc8ea456008012c8f421909826a32aeda113984d436bba5a2640819d50313f2b0040075320c4494557e402f751223b72940c656b32603096ac70095caba96c08a80d2894828030c95ce41237b894801610818ee73c12e048527ac5f8297cd988aa9820ae0f1917a0212904d0646c08359a1331519a2c44055b1953af0129b0426785b70a6b68fc1e4b0a718f02e0e628e1f63e1a86c008f3f9c0d23844d09601d8b0ba44308ce2e4f7a8ddba1c2c86900012485408d4384284cee953aba07409765f47a990040cf06a1c090962e8ce2e376e359a20762870b044057831616dc1099cd07727ab9c82570ae0a00d94cf4aa540c00c2a5537048e6428bd09601d1ca6a443092c2a3f0738b80a6b64712e4e283cbb44a6ca50d8fc14a3990f65b86901c63c0b83a9244001f036283bc14ac0094478fe68271ddca7409b0840774ab1c843a04aa5c83d49b1470003c1cc70423dd048e2e2719da4ea1339e429e0d28e40d811ba6bcd7a94785f2141c76e52818cacea515c3804b2d5a3955c4e26b54e86932adcb30525bb4bc2536335e67e0a1ecb67976d286d473249c50a11a38c7949220011c7c0d92c6125aac8e12d611a302ed9a9a46100093485a88e4188daf556cd4e4830900be4709,
  0x16d9acd102150880affb0084e000803b4d02464bc138193f05137193dbc60c2b64230012c8f42208983e129902b83c660a454d0656e3d4ec5c04005d2240e3936044d668110144a7278240e8133cb9d8c20618054ae237048e6570c00c2a522803613682aae8426a7e0a5c8253d051f2af70ab0fe7725030362826acca6bc8fdcc0a0a628e02e0e7d8f9c63c004ae50983e1d8e0682730452fdb43e55f085692818996113d5ce412b8570500694d784d59ca9452943954a81801854aa6e0935573274e1cd2669443ec7ce31e05c1c003e1c07a3843b05cf2117a013cc574b453419322f93b17842b574a24cb0a437427ad2583193a71aab9004aa507c340f545206c635441a508d00120743513cc583c78ee8e269f829058c1eddc0094499a8993e1a09cc25fa762f0856ae94400954a1cc983e1a07a2e60aae10ad2402d327f229f0580717b046287a20d48ea7a1a82824732041bf5933b49d42673c853c1a51c81b02374d79af528f4f4c6d36aae4d2882a95030030a954dc1239a4d42340b83801293e1c07a3843c5d38195d28532ee109a8f4143fbcd987b4da00362800500f8681e8bd833d8fd7a50317409a567575b4896ac3311dc025a01ee5ab472ab85cb0271360a5666bccfc143db05cf214f06947206c08daab92aadd20170a9551b8e3704a4e9c39a4c78096bd551f0a1da6cd288718f1423400494f8701c2c0ed41239902067693a84ce9af47a7b285f98cf52b3a92d5e2f403e0529a0cbf6d04955a762f0856ae9429977084d41b14054aa6e091cd26555ba402e8dc749d388f8539e429e0d28e40d811b55723c048ed36694435eaafb1f2846800929f0f6701c3048e676ad00ed2c189917c4b57be052fdb43ec7c00954a212e64e0b97e2572ab9c2b827030a07526acdc63c004ae4cd447128ead5330425831319e892ab25abdf0297eda1f63e004aa5109322f8a3001546e28ffb025830ec3a24e1e794b40d33274e434809516801aa681eae67b1faf4a062e8134aceaeb2d14570e790b804a9e0d4b568e55728e404e26b6046d7aa854aa6e091cd26555ba402e8dc749d383c048ed368f8538c78a11a0024b046a1fce0681c0b9602b83c660a8e4d06464084ec5c6e8d5d2886a1b00421307c340f55a194dc593af05c078fc145b9b4f66a102843628002e9307c340f544e93b04ddc273aa41db60789c9fc2a1201602da119a0d41136a24f29681a6400ba340f4401a50879726e5b8f44405010004a69038e40a0a002e8da2044a0488856dd5c928a3187dcc2674d79d7238f0be56c05106a3b514fc79a8236cc452c1849c4a2c2e6bd56336a92276002a8192e128f64bc532ee3d0e8f2e7630824f0b90c20aa546180520170c00d4ae246b7c2a55372211e898ddb9763f870b00c0085b71fed9018dc3628508d12a2d628e02e0e869000a0a001f0e0691c22162fc1493818f9b312d590415b831507551954e4d5211816eb91a8834fb1f284680093421ac9e2411070144284cee953aa40740978d887a990040cf0380d12c0e2d410c59ac81d12017436b91d4e640819dab2c18b6eaf292418c3ee6133a6bceb91c785f2b60288351da8a7e3cd411b6622960c13d6293,
  0x156115464a444a50f0947b25e299773ae46a20d27e3ce31e284680091359aaba471ed30b39507c980c312289ea52402c8a81239de3b5175c8d441a4fc79423400421aac84c12910d596230cc108fd78cad174099cf576d204c6a600421d4c84c1288a816acb118660847ebc6568ba04ce7abb6902440591cee494518da64b59002530875321308714be6ccfd58c10564e0641d544d523ec7c00841288e773b5048e640819da4ea1339e429e62ba6bd1e17c76e4633d4a1452b3a92d5e2f403e0529a0cbf6d04955a762f0856ae9429977084d47a0a1fcd12141b55721b1423dc1274e0f0123b491c092fb1f000f8681c1a0f741238b89c67693a84ce790a798ae9af4785f1db94a1452b3a92d58e012b955c4e26c14accd79c8506d55cc9d383c048ed248f701c092e31e000fe7c340e0d0542a33c3003271dc2a558fc1cdc1247130e6423cb40fc143d9265268930c247546a30a02981d0247a8792ac0d288628e02e0e001f0e03824924440576b251f07129be3c2f5d32a43742aaf6583195b0532ee109a8362834a20ee9580a6074091ea1e3b51930c247546a30a4ab0949a15802001f0f6701c124de2402ae93e23341a8226d63265dc21351e8287f6852dda78211c8246f2a85196515d92d646944405303a048f50f261848ea8d4614956000949f0e03834325d858129b03e5da491001003f9e4d0d006954a853c10600617070024e501c051964d93e089eb147c1ca40d7e33a3d3d28aee50c22a95030030a954dc1239908f25876b259af34ebc04a6c0f974fc1482c60f6ee4c32cd28880a6074091ea1c2e0ea491000d43e1c070c283a38991e3bc99844f679f8287b77314700094351327c3c1a0a83861034a6bc28ae25431700965ab472ab9c63c004a0a84f67899cf2175d653cc56f09242836dd6a4f82a01edd35e47c1ca40d1733a3d3d28aecaa540c00dba3b0b83801297e351989c380e028ce350800a7a0a08ce27f2ebb84e1e2c3c5d478211c8246f2a8519cfdb442057078c8bd0105472683232043b5929d8b8dd1a2537ae93e4b594a1966944405303a048f50f49220d436006a260f8701c32ced41239902067693a84ce790a798b2141c9f04e9af23e0e5206c7a7a552a060064b5914576636985c1c0094bf1a89c380e05c146755a4d8e6c27d181747c1cde558f230280396af522b70c950a8ca64bc4f4143fb3a128f0d8a0d2883ba5474091ea1c2e0e002e9307c38128709f8cc18569a0cc14ac9d7800210983f9a19d19830ad3419829593af03f050f6ca84a3d76be2aaf6583195b04362834a20ee951d0247a87004a1a8983e1c070cbab49b1cd84fa31e88f5b1481a512905006192b9c8246f7129002c21031dce78099d520f1390900a23341a8226d44884d4170731470005d1ecec7034150701a653153f2174b45ccbf322fa102b83c645e8082a393419190213b171ba364374960c46a1b004aa50d45da617c6a10014f414119c4fe5d7709c3c5876b244a6f5d23e10c878ba8f04239048de550a00c32542a0360b6628ae096ac7c0a5c02596ad1fab172ab89cc18fdcca6bc34a20ee9580a6074091ea1e92440b839f63e718f0012b94260f8701c304226d,
  0x1510693f1e25a8c8843508d000d55d1f066334dc58423a5c079de5f5b9643804129b03e5d3f05036283aa50701d82aa4884300355747c3d0cc669b8b08474b80f3bcbeb72c87008253607cba7e0a350467b24b5eaa1b141d529234d0e03b055491086d9240024aba3e124f741238b89c67693a84ce9af4785f1db94a0632d5a1389acd799f8292b3a9ecd46933a3e14e790b561e2044c90609e0d248306c2449ead21a9a8e409788c8d34380e92d47055491086a11a2545a006cae8f84812b8570e557140b44e268bcf7052b335e67e0a1ecd46933a3e142044c90606c2449eacd811b5c9541ad3563cda1227834dfaca8e46ea21c8d34380eb8c78dd1da8468005d1f088433cbb4e10128bbcbe20029a4ca1c0208cdc253607cbab80f1f828b78a9eddc9847c20ee46059254a4e0612d584d59b804b2a18b95752d811501a512905006192bc6e8872092d186717014d6cd307a382e9185985983d4e0acf129b92360d26184705f25aac7ea41b141bd22754a48d34380ec86beea21d24890d2038c781707001aeba3e11094ba72094a89f70ab25431252325a4a8fd49ac236a94d230b930c24a496c922528784a3cda8964bc532ee109a8f44337a46469a1c075c63c003a9747c2210c9465689c5c0e8132382ee7aea360d1c17c86e8555e8025b288f3a9b090371294e460599020494519daa630fcb0632b4f95574e412b85584a44476a32943b8c7800843a9b0d564261206e2214d30d411b5eaa8f850024b226c2e8f649089a5b86b29c28590fb7466871a342c80cd587c9060920c49eac9788bfd2f234d434809516801b26c1c9205f1db947ebd285fba04d2b3ac2056e79092d5907550bcfa9e0d3804a4605a8e40e5571254ad811c85064e26b5eaa8f85490612727a5e291a28c66d5001540ec4f013bb4e06933c16302019a60329b21b5492ef2f870089d7807cba7e0a06c50ff4bc8d34380ea8468e31e4348000752e8f87a2210c9465689c5c0e8132382ee7aea360d1c21cad3e5531366ac9185c9861253446edd2924438584f58c2db8fc149a0acf9b34251f042ca662a334580c7ab60f2e62c2f401bd22ff4bc8d341f2e894d90d203ec7c00773a9a8ba4d9fcf4441c90c2e8f702356a70251401a656a14d780095ca1b090371513f12490622c2e4bc4633436c08d64066bd552a2d0049634d434380e04a47300cad49510caa62949209eb17e0a5f36684a3e08594cc54668b018f56c1e5cc585e804d0cc423a6cc452c188ed45270f37a44ea947fa5c701d129b1de5f0e0103e5d3f05036287d8f92a2d003a9aaba3e1e88849410b00ec8450c59a4805d0dae475399020676acb062630f80255288e421fcee75110642e0f0088679809447ab9769c0d2678dc512c1849c3e9244869012a2d003b9aa74108787574960c6403a9590caa62949209eb17e0a5f36622aa608595b1945e80129b134333f050f69875c8d441a4fc79a8236cc46461d4b061634249c4a2c2e8ddba336a5d8fdaf55870b2002a03002489d85b71fed91099c0637341a206993ca58780947b807692381240a0a869012a2d508d1f63e001f0701d5391816640812514676a98d8f2c18cac86555d3904ae1,
  0x1910c24a28a2bf1081540bdc5a82640859b4d990ca5e610d010f2ea0f981e027769c0f66a5b8f44005010004a69038e64e4f36046336a35b69ab0f490602e0e418719608989043a141186c0a0a4a8b4010177258d011b9c78872a18ca4912d5a3f6d04e06420ee4d5239c7cc810b2c100093411a8cc4e1c894471c120aa14671b824717023907200f515f8840aa05eec810a0c38cb0400253267e399a8cc4e1c870483e8b82c4605a708a4554c1090491992c562d41515f8840aa05ee830e00283266a3256c7a390e066030a954325437048a80d38b80a6b64720e401e28aee50438fd7a5ad574098cc47738fa8afc4205502f775d65bc246dd682e0e6e8ed061c005064d046a324e44a1c120aa14019b824192a1c5c05467a38ea4e234a862170700259289347a08d4649c89443679388d299e954a81801854aa6e091c5c08e41c805f1fa935846d990288351daea7e421707284680093411ced4649c8703e01864a8152a9501a6e0914576717014d6d2818a39072dba4818ae968a7e432b5999020e62393018675413d4a636b05c1c00a0c99a872251246774960c640c595b51d2d14fc84c8107311ccea82402c8e7d170a652b222a8cc6d600505a8b6401e8962c15aa0cc472402e807b239f45c2922a8c942873c853c1a51c81b0236bd545a8240bdd9021508d196080049a4ad4662d8f42855118170615924fd05228c00e9d0b515f8840a9154709b43f052f957bec7c830e0016c803d12c5c2c149e8c410249f8cad71801e8435179ee824733b565831959d45a8294879cf214f06947206c08daf5590a0d1f0aa2bf1081540bdd9021418719608508d0012692b51984a140d686a0a091dbf5933b49d42674d7a3c2f8edc8c6d300512532073079e47c040019608779f010004d874d67c04000461b2e1f010000e850ed41239902067693a84ce9af39e431e17a78351db928e40633d4a17cd811caceb2141b5eaa8f85490612727b561e4b57a4830f814a5e28fdb4125571a28c66d50815c0087078c8bd00ef38a68322202a65dc21351e8287f144151c691b8c81002002762e3746894de071fae83d234d0e03aa11a2545afb1f43480350d81414003e020f741238b8b467693a84ce9af4785f1db94a0632b3a945704b5639e42e012a78352d5a3955ca3901389b2141b6046d587a4830978a468a30021b5eaa8f85490612719bbcbe1c02335e61f2e86c51234d0e03a691b80800071fc151c32040dd1aba0f38c78a11a2545b0d200d4360505000fe7c1409de36276b26042a7fa5c701d129bcd237010000e3f5d0780a0a00401dc7c219e5dac98094637445a30da60f30b307a9c159e0ea941c0744a6f348dc0400038fd741e7797c38040d8a29244869000a0a0049cf81e199e5da7080945de5f10014d2650e010466e129b03e5d5c078fc145bc54f6ee4c0ce37445a30da60f30b307a9c159e24c309292436283aa52469a1c07692448690000ba3e07991094792d470554910872d1d47ea4d611b5466d92424617261849493234d1bd22380e80174983e0cc06192b854a472091401a717014d6c8e0ba360d1c17c86e8555e85c1c0096c79206e1d206128f64bc532ee3d0cdd723,
  0x1481b85a431031dcec3009e096a5710e522c51c002066f0d0f91f0829a64fe453e0b00e2f43508446363caee6d7a947872d988a58309387bae46a20d27e3c3142330429185b2c10a11a2545a0093b5590ba370f54a4e06120164d599154d2a18988452919d0d0c473e8b80e2d3fa60564b144b4743142330429185b2c100093c79d4c85d1b8721033aa0c6d62402e807b239f45c164e1148aa932b520846950c49ecf94aecaa542832c300396dd02a55900bcdc128fc1ce2e0399091c735be1e8afc1ca524c74129c908153a1e4f2587809d02f77697990213d940340466d343e63990ca02518d83e3b511eae5a8110b83958024d875061ca491196080e852624186900012e771a0041e5be1ce642129c8f2587809dda5e3d940340466d343e63990ca5e391ca6a4430938464a688d83d361da491196080e8526241003b9a8680882c8aa624a94c41027030cad426ace543133b625233a20d68686239f45c07169fd302b25ab1c02572aea5b028fc1ca80d289491c1729bd0280348b84325739048dee252005842038a498ee71d024f04b1ea65766f810aa82fa12325ff6040055d82742be462847898198210f011934b0d98602518d83c729a46c25c63c0b8398a384187196080e8521a40004be46ee340e41645531254a620813818656a135672a1899db12919d106b434311cfb417d0b80e800a8b4fe857c8c5089815b3042c9a5cb8653331aecde1e02091921b2f3b04ef1b112c5102154b474ff4b9bd223808c7ea4d611b66ac9185c04a31b07a0c38cb044c4821d0a434800093bb9a8680882c8aa624a94c41027030cad426ace5431948ccced8a20d68686239f45c07169fd302b258a282fa400550af918a11982164d2e5c329998d766f0f01048c90d979d82778ba8f042968e8e41237844e2921d02602518d83c7a9c48c2e3f526b08db356418719608989043a1486900012777350d03808d7e402f7508a3b7231b4c014294c799033464251e009647990ba4c128562674ce5cf576fd71b422a20d46284a0be9001542be5982156009061c65820014275320c4224f955752a18b904b2959385589185b66ace31e00259273712c5174900be58318ed7656b37311c980c33aa0962b2402e807b239f45c16a2bf1384522aa508158211902f716a09902166d3664325b9b65e613d96c40050d0104a720f981e02776ba0e8133cb9c9ecf6308252bb2a95186012832c300352b882a558fd49ac236cd58ee951d0247a9c41871960898904461b0e8518a380b838012777350de380883da4c330b305678930799b4d990c96e6d97984f65b3990840050d010f2ea129c83e607809ddb601ca5dfc2a80845ab0f49062076b5ad112f1498904461b0e8512a2d0046ddc680780c2a550c950dc122a034e2e029ad91c8390078a2bb9410e3f5e7409a5ad575b48cc1031a98880b23921ce3e249fa0a4532b5c96291801d3a16a10d45e7ba08cc5a82a2bf1081540bdd90210b839061c6582001266a3316c7a390e03c030a954325437048a80d38b80a6b64720e401e28aee50438fd79d02696b55d6d233040c6a62202c8e48738f8927e82914cad7258a460074e85a8435179ee823339908729a,
  0x130868081f335286d47759d0267973b1840c300a95c51f02b2c1131208742949221dc04c51c05c1c0094410de0a4c8f01302150ed36ff6cc9060683a48ea8d40f2de2a980ca740b272623e0e39489ccae1801854aaed741ecb6cda6cc8652f30868081f335286d47759d0267973b1840c300a95c5010026c3ac51c4c4821d0a52488770105c1c008f9bc0b498cd0da76f5901a371485b700637920c12c18341d247544fc79270f6a045d7596f091b75aa01ec5c165dc5ddae83d96e8afc4205502f7640859b4d990ca5e610d0103e66a50da8eeb3a04dd35e9393072913cb9d8c20618054ae290c21201747c1d1adf4d8752a2d6e8ed8a38418719608989043a14a4910ee020047d3a6f02d85dc000040400e97700000770123e10854c9fc8a7c1601c5e8624a2a842231b1dd72395b01441a8ed453f1e93dd5a8686bd551f0a3995caa54922743003818f872910a954dc0f18a11982164d2e5c329998c3c040d979d8278ddb9e2725d8fe1c2c120140c0085b704267018dcd002508d02e0e6582262410e8521a401186c0a0a003b8005739048300338b802a524705ca00d46c24aaba910c1c825938a1c2ac250309ea52402c8aa631040cad429af09ab3950c4ced8948ce8835a1a188e7d1701c5a7f4c09a5a3a8f9212245929a1aa0f8ddba1c2c85b706284a0be9001542be5982164d2e5c329998c3c040d979d827789c848051099cd0020b839c63c418719608989043a141186e1a40003b8dc0f1849ead2384b60468c0bb5ea48f83802491f6a240903a960992245929a1aa0f8ddba1c2c85b70d00286900011e77260dc264cc093a3c048e5343b4948860700949e1673708024891371a48a1238a48e6571d02430031ea642a5281274a00d1ca68aaba910c1c825938a1c2ac29af0942b950c5763f03000063764d2e5c329998c3c040d979d827789c848051099e4a686a83e376e870b216dc3400a53728e0be435f750982e0e718f21a40989043a141186c0a0a004b23cee4c1b84c2572ae9c2ac2a034942b2894a5a3a0a00ca6b648b84325747278e41238a4874091ea66049d1ca6a4430938e63e1164d2e5c329998c3c040d979d827789c848051099e4a686a83e376e870b216dc84a3d763f03000063734009c63c0b8380a0a8690262410e850461b003b9d49837098349f90a8e40e61336046e9af35ea4a11a0023eea6a0450f2818c251f2d6aa64fe66080b00e656b8bd0d421118d8eeb91caee6d7a9288351e21a7e3cbb1f81800031b8c508cc10b26972e194ccc61e0206cbcec13bc4e42402884ce680128468cb044c4821d0a08c360505001dcd53703d0f2818c251f2d6aa64fe66080b00e656b8bd0d421118d8f2bb9c7886d7aac9061271e9bc7cbb37c08542464bfec0ec138c508f130330421e02326961b30cb804eb91a883523aa27e3cd408c04a31b07c3480a11a07428cb04001dc68012b0940c700949ea572ae8900b2a3109ab322a9a54313108a5233a1a188e7d1701c5a4396dd12308900be3b5175c8d441a4fc786284660864830938f64754718f19608508d0011e6ab21746e21a3e10534c9fc8a7c6cc452c1849c3dd723510693f1e508d12a2d0035590ba,
  0x147814ee02a49103a1498904ce019583142346b828012702b5658010019c0231958325201004b002941c130e8133c961da5e0d0103e63990ca5f4b640064c0b628e11e053b80a92440e8526241004a4027f4c06458074ec5c5e8618a11743da1089982131b4dd723510693f1e6a08db3569302d361d378059608508d1ae0a004a590018d421109c0ca64fe2c038bd0c314250844cc10b26972e194ccc61e0206cc9461b52dda78099d52838048f53302153fed3161746686b2030ed36eb91c6e29241828834960c48ea89f8f24e1ed40192d646369a6c3acb044c4821d0a52488770140400a11a2545a0094c98162a7fa5e076b1c02634681da6e480d63b9c7a963c04cea90789803c040d9865c3299d35982164bdd001542bf28835a0d6a86a06d091bf597504602003b8083a1498905960841871d20b6e8ee3c0300499a86201c00e0121ca68e6e1910c120483b808de018f00c0126923518c0db9c78060095832bd1e01801d20ba947806006b82a0f1e018011e0502ca466676c5106b434311cfa2e038b4fe9805cb415417d2002a857c8c508cc10b26972e194ccc61e0206cc9461b52dda78099d5283801a0c38cb044c4821d0a5248877010023c031849c51253412856d521aee2e9c0cc8d351bb5c0854ff4bb26972e194ccc61e0206cc9461b52dda78099d5283801cb4146f00a6c3b31208742949221dc0501000023c98059a248306ad464f0b8e0bd203a90dd2469a8ddae042a7fa5c7003378060200004b63c0aa8c7180d43423e14555d49060e412c9c50e156128184f5292016455318820656a135672a18c8d351bb5c0854ff4bb8c786f00c040000964a0cc461c8141645531254a620813818656a135672a1899db12919d106b434311cfa2e038b4fe980792d58e012b9574540694c15417d2002a857c8c508cc10b26972e194ccc61e0206cc9461b144a54b76cb47414019e0849170864ae72091c40a17071bc034922074293120b2c10830e38c78008f0e0071a842313819968e922e164d2e5c329998c3c040d9928c36a5bb4f04225ab1c02572ae8a80d29828a2520a00c325739048e2054d875c63c0b838de01989043a14a4910011e4c0e01e194ec5d327f5d0e4580775d7c5e86900be84339363a3b06940c518f495af03257968e922e118a11982164d2e5c329998c3c040d9928c36a5bb4f04239048e2054d874de016582262410e852924400478a638052a0cc472402e807b239f45c16a2bf08aa94e065081582119331540bdc9ecf5b07990212aadd9b4d4805e643294dc9cf5d46c1a5e613d96e382f0d01242830f999aa74a50d8d2d9a3baddae87f0a8e81393a72069939a4cf2e71e0258d0047b8076924d875061c6582262410e852924480800ee0200478e23802dd25831900be56d48ed74c8107311ccea831b58900ba01ec8e7d1705938194cc608aa98202a520f8f8168afc4205502f7640859b4d990ca5e613d96c34040f99a9436a3bace8133cb9d8c20618054ae24d875061c6582262410e85292443b8098a38001bc021748c211ee0900bce13d8edc8729146b7caa540c00c2a558f8142e0e004a4de0f2313d9e552a06006152ab2042cda6cc8652f,
  0x11540400ff0140c02000025c7002003fc056b8d0040103008247a031d8100038011a1aa0192008011a00a6e4802000ec080d93815aa016380801240139cf0020031c04963c008003d0184cee023a80c0078012403603788100075019803c04003c408040e85036030007808619700c001b018ca62419980c012e01d359803004cc0621658219203003300629251e96f15249f930191801d3a16179ee8afc66be5081540bdcf6f116a08c40395831361da0819061c0032406d63100c01410300e4e056a804006201961da5e3c04c34043aa503e631c02664321ea665f4b810a990227fda686d78b0b8c8108cd0cc61f59018769b75c8e3714920c1441a4b06247548ed453f1e49c3e92443b8083a1498906020033806560c9381542344a8b400d500a50704c3a04cf2587697834040f98e643297d2d9022a1b5cc8103187dd723510693f1e8ec19a8234605db35648c2d8a38]

theorem accepted : checkW (cnfC 3 55 E0) fk 9 words = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_27650

open PEqualNP.Outside.L_lib_27650 PEqualNP.Outside.L_lib_27650.Chk in
theorem PEqualNP.Outside.L_lib_27650 :
    ∀ (E : List (ℕ × ℕ)),
  E = [(0, 17), (0, 28), (0, 30), (1, 2), (1, 10), (1, 52), (2, 10), (2, 27), (2, 45), (3, 13), (3, 18), (3, 28), (4, 20), (4, 39), (4, 50), (4, 54), (5, 17), (5, 20), (5, 30), (5, 39), (6, 14), (6, 48), (6, 51), (7, 11), (7, 25), (7, 33), (7, 53), (8, 28), (8, 30), (8, 43), (9, 18), (9, 19), (9, 42), (9, 48), (10, 27), (10, 32), (11, 12), (11, 16), (11, 43), (12, 37), (12, 41), (12, 49), (13, 23), (13, 37), (13, 49), (14, 29), (14, 40), (15, 22), (15, 31), (15, 48), (15, 51), (16, 38), (16, 49), (16, 53), (17, 42), (17, 44), (18, 23), (18, 27), (19, 32), (19, 39), (19, 54), (20, 25), (20, 33), (21, 28), (21, 33), (21, 53), (22, 31), (22, 34), (22, 40), (23, 47), (23, 48), (24, 28), (24, 35), (24, 46), (25, 30), (25, 43), (26, 28), (26, 35), (26, 38), (27, 45), (28, 32), (28, 36), (28, 37), (28, 41), (28, 44), (28, 50), (28, 54), (29, 31), (29, 34), (29, 46), (31, 34), (32, 52), (33, 50), (34, 40), (35, 47), (35, 48), (36, 38), (36, 53), (38, 47), (39, 42), (40, 51), (41, 43), (42, 46), (44, 46), (45, 52), (47, 49)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE
  subst hE
  rintro ⟨col, hcol⟩
  exact checkW_sound _ fk 9 words accepted (col_sat 3 55 (by decide) E0 col hcol)
