import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27609.Chk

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

end PEqualNP.Outside.L_lib_27609.Chk

namespace PEqualNP.Outside.L_lib_27609
open PEqualNP.Outside.L_lib_27609.Chk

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

def E0 : List (ℕ × ℕ) := [(0, 7), (0, 12), (0, 41), (0, 50), (1, 16), (1, 28), (1, 29), (2, 6), (2, 19), (2, 36), (2, 47), (3, 7), (3, 12), (3, 34), (3, 48), (4, 36), (4, 37), (4, 39), (4, 47), (5, 42), (5, 43), (5, 46), (6, 15), (6, 37), (6, 39), (7, 42), (8, 16), (8, 29), (8, 33), (9, 17), (9, 21), (9, 23), (9, 25), (10, 26), (10, 29), (10, 30), (11, 12), (11, 24), (11, 25), (11, 48), (12, 35), (13, 28), (13, 29), (13, 30), (14, 17), (14, 18), (14, 21), (14, 46), (15, 20), (15, 38), (15, 47), (16, 38), (16, 45), (17, 31), (17, 40), (18, 34), (18, 44), (18, 48), (19, 24), (19, 32), (19, 37), (20, 27), (20, 28), (20, 30), (21, 36), (21, 48), (22, 23), (22, 31), (22, 40), (22, 50), (23, 35), (23, 36), (24, 26), (24, 33), (25, 35), (25, 40), (26, 32), (26, 49), (27, 32), (27, 37), (27, 47), (28, 38), (29, 49), (30, 32), (31, 43), (31, 46), (33, 45), (33, 49), (34, 42), (35, 50), (36, 40), (36, 45), (38, 39), (39, 45), (41, 42), (41, 43), (42, 44), (43, 50), (44, 46)]

def fk : List ℕ := [1,  2,  3,  4,  5,  6,  7,  8,  9,  10,  11,  12,  13,  14,  15,  16,  17,  18,  19,  20,  21,  22,  23,  24,  25,  26,  27,  28,  29,  30,  31,  32,  33,  34,  35,  36,  37,  38,  39,  40,  41,  42,  43,  44,  45,  46,  47,  48,  49,  50,  51,  52,  53,  54,  55,  56,  57,  58,  59,  60,  61,  62,  63,  64,  65,  66,  67,  68,  69,  70,  71,  72,  73,  74,  75,  76,  77,  78,  79,  80,  81,  82,  83,  84,  85,  86,  87,  88,  89,  90,  91,  92,  93,  94,  95,  96,  97,  98,  99,  100,  101,  102,  103,  104,  105,  106,  107,  108,  109,  110,  111,  112,  113,  114,  115,  116,  117,  118,  119,  120,  121,  122,  123,  124,  125,  126,  127,  128,  129,  130,  131,  132,  133,  134,  135,  136,  137,  138,  139,  140,  141,  142,  143,  144,  145,  146,  147,  148,  149,  150,  151,  152,  153,  154,  155,  156,  157,  158,  159,  160,  161,  162,  163,  164,  165,  166,  167,  168,  169,  170,  171,  172,  173,  174,  175,  176,  177,  178,  179,  180,  181,  182,  183,  184,  185,  186,  187,  188,  189,  190,  191,  192,  193,  194,  195,  196,  197,  198,  199,  200,  201,  202,  203,  204,  205,  206,  207,  208,  209,  210,  211,  212,  213,  214,  215,  216,  217,  218,  219,  220,  221,  222,  223,  224,  225,  226,  227,  228,  229,  230,  231,  232,  233,  234,  235,  236,  237,  238,  239,  240,  241,  242,  243,  244,  245,  246,  247,  248,  249,  250,  251,  252,  253,  254,  255,  256,  257,  258,  259,  260,  261,  262,  263,  264,  265,  266,  267,  268,  269,  270,  271,  272,  273,  274,  275,  276,  277,  278,  279,  280,  281,  282,  283,  284,  285,  286,  287,  288,  289,  290,  291,  292,  293,  294,  295,  296,  297,  298,  299,  300,  301,  302,  303,  304,  305,  306,  307,  308,  309,  310,  311,  312,  313,  314,  315,  316,  317,  318,  319,  320,  321,  322,  323,  324,  325,  326,  327,  328,  329,  330,  331,  332,  333,  334,  335,  336,  337,  338,  339,  340,  341,  342,  343,  344,  345,  346,  347,  348]

def words : List ℕ := [
  0x10c964d81127030d28a26a8070092302c92a71ea548aa80a9753819910c1371535b5a4af72caf8768e7a0a104157bd0d0af500499e4df5e261004a16082e2091ea54728a4e064d0114dc54d6d67a0a1ef436f090db5e6ebd0b2be1da39041542be0e6e00c97c0127793697898400b04163a3bb04ee6133bedceb942b838ab769e828e9639f5885e07975931c17c7ca410013c4fa613b84c942a0309ee0adb78a6dab9969ddcac41039644c78f9fdd8a8b1c86c41b3003c9c008836d8450045881e616417d88ea131f028e7931eddaaa0e2bedce9a43b84ef134078081d323884aed3db84f05d3a80220e4561f84e1a045c03cb7782ed6c7a0a1501a7d7714d5e005c2b4fc50b7900c96805005d72806910011077abc116e099d5ce7926b804a120138cf21124801c8761483ada1033b44c6cc8a0b5cc2689d2dd34800441deea325a020676898d991416b984d13a5ba690ee13bb4f626030a4f2e212b86d86520028020d222bad4ebb5bc4d0e532878081db40ac941201046c60f2706cc121b100220db612a0a008b1cb9756563080faeb62b954c1b3b5854b200038584af54142d87b7609c4c0677d20527974099c42573c99c32055071481b56bb94eeb3e5a9d76b00481e0e4572a05408b55a8c2c58f0bcfc148eb24f6c32e598cacd74099cf6975dac0120783915ca83e0a8116a3c3804a260338e42293e29836eeb3a96465d64c705f1fb51859000903adc8a8155acf2e2128a00ce19009ceaa40d9701ea79217d94008fb915060155a81e5f651858b1e179f8291d919edd4a40da9e42e212b84f026030a4f8ee13bb68e5d6300240f073b91507c155a44ef1a63b68f1416b984d13683a59a64b33aeceafb2aee5cc6103163c7d75a9836a591975931c17c7cd4ef338024110612a0a02a0e822d006139ec52767609cbc0f78d24c2c8003b9d65c1559c1e5f639858ae8131f828e7931eddaaa0e2b6c800752b8f8642e022cc1e5bbc172b53d050a40d3fbbcaab0002e95e7c2859420636619c82e61303002e99382c8600752b4c808b2040c6cc33905cc2606005d3270590d581c57ac0a80d29ad5701e5bbc156ed3d050fec530580cad0890b62b4c75d25e027769edde67130183804159e83e655dcb9c82563081c72162c78faeb5306d4b238e0bdc3618f948ee4c14924366090d8801106db09505008822c6d0890b4c9608ad31e027769ec4c06159e9c82570d85de6771990ee4c14924380408009532530b2c3e6b0994c1e4e0d98001218836d84500458840c58f31dcca60d9e026a5901d5ce0070b095076b08818f2e62c79741e5306d6ef052ba972b53d050a40d3fbbcaab0570715a43050041a4133041572631b31cc2674b1cfac42f03cba7513019d749159f400f1612a0c860280a01160089ada6695baf83e5607306685b6100236bc36162be030a9682e55670885c0769cf46280810a9ff53809b6142c110161f5b129d21adc68b66342e3804a33338bb00deba5f07cac0e60b50b6b9002f0e46d2c0b04018af25538191e02537151da45e8284705def4348c29bc246ed71b6f31ca3400f24c231035d4a268323a04a762c3d493d850900bbd6848f84801e4dd4c230715c,
  0x1495e4f8ee138a00ceda389cf0e6133804aeb9439644ae0e2a036e3742b5dca7759db007cbe2963ac21031f0c2b25001e0e8622d954a249068278778ae03c7cbf2ee5ca98f801e0e863ad83413c3346282d33042277a318fc1001069115c1c56c9ccacd00441d2cc550d01585222bacc0c0097592091fc705e62bd195a11f354485a1c0245698eba487cd01b304468800903c5b6cc3e0d01584222bacc0c008247e62bd195a11216974eb15a63ae9226031f5e2f0c08acf4b80f39304bb972a63ec61030f011f291dc98292486cc111a2336740b230d50ac5bf90534b20eac562b595add6850bca8e380096b6d2411c1828869e1fa59741e4f069732d50c6000c55b288817f96b1040b8b7b1e3e7f762a304e5c0b0f011f291dc9829248400413bfbc6991416c4ef4ac0e2bd60540694d643542ac83ab122aac84631f822f20f2706cc111a228e38b595b36740096b6d2450bc8be3b23909ad481b0f0114f210e991c42570d84011e7230950760d6084eed3dbbcce2603070082b3d07cca0078394501ac08612b0c4bb8d401a3c04d3f173ab9000c351248ed8096b1040b8b7b1e3e7f762a2fcc3be1f5dce993801e0ad28068277f354785e1c02475921f32972eee4b5ba84ce7be8ac952129801e0e8541f03413bf0103a670f995dc27725a5db471592a4253003c1cea83e068277d02074ce1f32bb84ee4b4bb68ee6133aeee5d64c705f1f9229836a9bdb8dd07609a963a75720ac947926c84a600783a1867c0d04ef94773099d82775d9dde7c140184e782eb0dc0253d051cb223fbb000f074389527c155ec1033438dd06c81099820cb9b195a00089b30c434bd07566b258a64a40d1f028aab621a79741e5cbc4f97857dd8240271ba0224c3b04cf2e34b0612b0c20a5d401a5bcb14b1d4fc5ceae4615881e4e88d11471c5acac012d6da48a008bcd31e0278a0b5db4789b41cc2632599d767779f1d32714019581c139e156ed2eb0dc0253d051cb223fbb1517888d10564a00389b6ae521f02608bc0103e650e99dc96a7709de34c76d1e282d7309a26d074b34c96675ddcbac98e0be3f245306c366088d10564a9094c00db572a1487c09822f0040e99c3e657759dc96b1592a4253003ad505c0d04eee0a21a787e995d079601d5cad566462903414012aac01a44002d968af281001176089b5ae69453d8503804bd62a3b4a001e49b350f2ea2e8bd6636c2850b0b40e86b70b2bb004621c712b5d1ae6cafbd8511a173d62b1939a68322202a754e253712017021511550ff9dc8860ce11495bed16c96576700945d806f5d0024d007934978983915c8c20b8848e6dd38b661c2c6808a175367cedfc2a809fc5c076997062560c00c2b730bdca066e120161b5a119ce302e8bb00deba8dd7cac0e23a98b2b84d064d4114ec58dad72dafcd28a7b0a108151c571eb4241bd1b8246fdc64f6340d7400f26d2f1308c250b0415c153fea7019e42858d01143dbad36d1c824716fc9061232eb3cb40093432046e0adcc16455412543221813819252f134b000931288c17b91b44405800a84a747fcee06808d0b99c221801e33338bb01a25b17955a6da5f07cac0e0b00ce55e60b50b6b9,
  0x1c1ad728abc686cc111a24b6f27726001b69228044158d3e8a80cf01389f20efb41971e374199b14cb87a5030e574a5e1a7809a8b00757230b2eeda398d98e6130a49277260d50a9f8d4a0632b950025910753a188b34906823981031f2a0088311849e49188681a08e5c143f4e10d30b60f28834b996a86300062ae93c40cb5ea242d66c422b4c4b061e1814ac31c98250069531f51c6452493b9323e52004418ec24f248c4340d0472a1a4fc69470d940c52c1895ce52b0f50c61958f62080c96863c7ddd9254609cb9353d95879175ca0feef570715aaf29034aab31ba18ee4c8f948012c882d5549228068239407985965f624805e7c0a476467b75290365d3a8980ca9910acf42924c7ca40072a98fc11c9cb98c205d5958b1e3ebac00c257a9ca165133a58ee7a39781eec1397592f13e984ef1c178a80d219289f20a8c10a492772647ca400773a9c8c20d047241b54c954eeb900bcf8148eb24f6c32e03cbec774099cf477609de27d309dc540613e41df6832e3d970f4a061cae94bc34f013516014b1d3ab9052493b9323e5200441d4c3491f86c1a08e44081f34074c8f013b884aed3db84f000773904e1ac80859b3764a1e282d1902226d01aa080110651946d8f4e90014b80f10d30bb5b28b00b7961501ac2b114d5e3f4c8248aac0e2c03aafc1c4688006dad164aa491d8a00ac75bd59703fbc9741e5ca74800a1fa65601d59e29970f4a061cae94bc3486983c04d6a473390545805bcb14b1d3ab90180161588f6ed0490a234496de4ee4c0036d569228044158d08195a06340c485a32044566e3744b3042c99c4a0632b950d50a009644194b333629931c179701f2192984eea80d8a80ca77597d8827b81f0281b30446882924c7ca4007236d58a43f1e82208b80ba2f598d9d2142c120161b54119b6002a7fcee068067088600787b75a6da6896c5e55390482c0337b782a5d910c24aa92302c92a793be138194205537888cb0506be38aecb18a0ce2400f25e261004a220b041891849dc1232e9cabc14019b02217c59a56e560716f186b6b49552f41411816f78b1254e3d4aa70329bc50671200792f130802c128882c10628123b470e514820a9a022855f9b57200401a8b63cc61b44405800a84a747fcee342e6708a333369b697c1f3957982d4360462ec034adda25b81a0060071795400bc35160ae2c100602f8b3740ae62402c36b42339c605d17601bd74560716d7e840aa0def241848cba1401c6ebe17b91b5af27553d8504805bd62a4753001e4bc4da00b04a22080318a153fea70337428582402c36b42339c605d17601581d0f6e96d7872b8c6ebe59c41b5aef6143d62a9a0ca754e480591d41013f930182e03c9cbed32e13cb2312b001e4bc4c200944416080338939c62e82202c3eaa253740854ff9db3844d16c9c0246f6f48861257ba082a855f9681c57b88024d00793497898401c8b046105c51e840a8f2ea835f1ad70007926d0059c407566b258914a40d04004aab00691000b4579401583bd18d991216b984d15a63ae92f0c3ba70a120104706c5bf90534354282c8cb20eadd68b158aad5c50bc83c9c1b3044688a38e2d656cd9d0025adb,
  0x10c25e1a9587a8afecacb90534e5c99fde4ba0f2e65aa78f3131cb158cb6f2b75a1431a0bccc46881b30001b6c259a4823970ba3e0c917db58468a0b3567c87810025ed8462233c2a809b6074f11015f829129d1f3508d0ba082b7d8ea333383cc008005f07e1358038f982d4990c8d81197c097afc8bb00d2b743058ac0e45becb78c4805d130035b5a633f47c19e8286b08def166cc4c7a954e065379d40bcd1b0879d0406337f9f800db6a260b044168833b3d695c6042a80e71fa3b030020f57028f660328dd7e5f025ebf10c1644be91c1745c04dad799d01230793aa9ec286c08c900b7ac55af1223a991b0879d0406337f9f800db6a26d3058220b4419d15c16a10938be0522402bee9c23368020d017e083382e8bb0232732b03844052daf04a6e395c6042a40bcde7410049a35007f36da4bc4c1608c20b88a9ff53819ba142c120161b5a119ce302e8bb00ac0e87b74b6bc395c5a65c0c00e027f0b9545c07188d40c00028f6603297c090c1644bea375f4705d170136b5e674048c1e4eaa7b0a1b0232402deb156bc488ea64d0653b9c2ce6daaab0a95c06362562502f346c21e7410036d7898220b0419bc585806192b0c00e2f1a01000071f4c8652f812182c560722df65bc62402e89801adad319fa3e0cf41435846f78b366263d4aa05e68d843ce82006db51789d2c0b04014016705d17acc6ce90a160900b0daa08cdb00153fe76ce11344b61601c0d00192b0c00e2f1a01000071f4c8652f8143dbad36d2182c720922df66f6f2402f221822601319fa3e0d2554bd050d61191816f78b366264953c9df09c0ca102a9bc446582835f1c5760079351308c40164882c10050059bcb9971eeb670dd0666c500259107232984b30d0472e851a5e9641d66ce96b2b9663a242d49b858b1e8ad30e8135364de1813cba452493b9301799318fd624500441cac25b1f8341104e6842c99c336212818a58312b8da5618a00d27d2c3e054b656434dad03ab1589053a50b2ae03cae0e2dde0ab76b2e6c7a0a4485a7d75c5698a6c9bc3029370b93047409aee5ca98fa8e32797331840c5cc9ff34b3232b48629249dc991f2900220c20d0441799b01455c09213c302aa0e39304af77aa5d861628a492772647ca465202b48600611fc341105e6ac4515702484aa0e2bdde7eccab4860aca00220db6531584b24906823940a1edda7d622a8385e07abe5061643ab2e5d64c705f2192aa304e5c99ddcaa78f47ca465202b4860088315847e0d0441799b43bb2400883a9c8c2320682397b43bb24eb6719820631fb972665c7820027f790dd0c0d23ae83cb40eadd68b1589431aa78f2e65a008836d94c5612c9241a0882b282164ce19b10940c52c1895c6d2b0c500693e961f028869b5a075678e65cda242d8ad30829d78605701e72609772e54c7d47196308052493b9323e52004b220c4612d960920d044158e1f98b2e0800a7e340d20ca06266c54ae543542b2e6d1216c5698f0c0b9304a98fb18411f291dc98292480259106230966920d044158e1f98b2e08b130f00a386a58309587b2b1467673ab30c5cb27e34bb5b4a0625406ba64f2b9514d64414d0d50aac0e2cb1caf,
  0x13d0a80ce13189c901a0203804a99287cd61329c805f1dbbc7d94293b1781e1127874c26164001d6dd621d0b977bb848041b3483ca2008ebad885c085dc184b5593d42d41192016d78911d4c006c26c9844d8401e82844059eed743bf0d8115e6b0d2b72b038b3ae37b7a443092979a25b0b00c2ba793be108152de31068e35a2c74091ea49201747c19ac236ac44729340bcd1b0879d0517046cd023674004cdb699261104a18d78aa03547fcee182c6708a175987b75a6da8b0b8e4128cb04e2bb819ba367400340dc5912eb800031b014684a060b80e4f2c8c4ac00260b03206d687d7f3360b52302e360462ec034adc011a5e1a8afac0715d80595d96f1916171c0246b45c6eb6736e8e8130ed30f5246f6f054ba900bc8b568f8313558d611b56223949a63362dd2af65e2137c10571939c1ce08179a3610d9a0426b00099b6c8823d58dc0800266940633038f801331688f4a00018d80a34250305c072796462560c00c2e5e920c02ba793be1081541a3874091ca4d319b16e947a924805d1f0626ab102f346c200e3e109bd7b2f820ae0e7084d6001339136dae4411eaf4aff3f054a800999305a23d2c7d8c20545dd877c78d24fac474b1cbc0f30b2000eb621703413bb895c32071ba1481b3b04d531f3cb998c2061ea4f6c32e03d4f242fb28eae14fc2cc2c857ca0012a8fbadc8c45a24f541a51c714297960c4800a94ca47e995807566b229034aab621a78a2ae5d079541c5cbc55aee3e050feec5406d6f2c52c74012a61ad15ca64f1eb521c55ab95aee28034f8143fbc8aab63db0d75962e03ca6b220a68beca590763c2f58ca63a51940c41c0296c70264d51068f01350c60eee53ab853f0b30b215f28004aa40eb62ad12610d402c8ea924a86483027032465d2595c0126261102ba70000c6c051a128182e0393cb2312b06006172db4044d36d1c824716e430590ba9b3e762d3f3fb4a071f002670e371304614d300c32590b9549c0c1701c9636168cc040018a000a3a810a9f5a3038fa1358809b401337f1304614d2838b2c12bade302e34046373436b51801f5fcc20c2b8b9ca0a6f00421786a2d08748297cd41fb4f820ae042a839c2026d00421fcfa11e8c5f1d91c7cd4a40d87008a99107ccae4d0bbed0ebd04b6f293709d02721299e49a2b2506cc111a21ddcaa78f001b6c558190a213d10184f9014db41e4e0d98000ee7236cec2ad08612f0d4ac3d457f65628829a590756a47060041643048fd581c310415f2833b3956ae5bad0012c883ad8ab049190a3a0b68a00c777289f20c41039644c78faa332efb43ad9cae0e19820ad57aac84631f9481a08b103c9c1b3044688009036d84642a140559f3c8a00ce21289f20e532878081d354785f1d91a9036e1b629eca00903b984af54140541accd88a2b10491623440036d84b1cb840cacd31a05d1865ba706408630807c0a21a6c6e8662c6082975a075401a58ca53f1a78d30ced151c3650318a0b52c1895ce627364ac3c6a880d982234496de4240208e381e4e0036d96c25924b281a4fc69470d940c52c1895ce52b0f65651679750c61898e5bad162b12863417990d982234496de400db61248238e,
  0x155ab8f81428034fef22aad9759629ac8829a590756329940c656895aeee5b1c51069930e4fc2d24184bb8cf0133dba8ea4b5206c1c0254c942653906a1732d53c7943183bb94224f89d14cece57ca000eb6eb1529a80f2ede4b75a1f82850069f5dc5357ab038ab2102366555999d9caf9400224eb642e16a7add88daf126ac1534194605d3a9548a4800d84c2387bba0a1fde47b61ae83c5c07add685f651401b1e179f5dc5357c74a2ac0e03804ab2104c9a08d99e026c9871d5c292dd4b65655598dd0cb4d40449f13a29859067672be50e5da9ddcab99680240eb6eb1529a8c799340b158c466a50b79fdd8c810ab038a8b5b2e72ab768ac952a189eb7412014a6340f25a78347409b3620a3869e5c6960c2be507772a8630b996802592075b918a94490d821ba0eac562b34d142de7f76102feac0e2a2d6b7782adda2b251eb74120103c967409a8e1a7971a583093d40449eaf943976a7772ae65a00903adbac55a2535089956a1930e0893e274533b38012075b758ab449ea1887c0a1781e7f76174eaa8b58980c2b250a6da12011859000903adc87a3b0401dba048f51e3b45a102a6a08a057a695b9581c5bdc1676e23d2bfcfc2cd6b4cb8180185f4c6d6bbd850f38a0e52615d3a603327552754e9bd812016837a3d684071f3668109ac00266dd2611889b917466b51739430582002c3eaa253740855019e340450b6db3db06e091c5bf241848dec800ac6d84855f9cd7800933f9a4822d88b70c28d0b8b5a48b9c8400512ed97ad23404632c135ae001087f348d859116ddb06ed733844d19e400550337001fcd22c8976da687b744405390484bae38aec43a42c0397ad22badcd01135a2c74092dafc7a8f4205502f637b7a443092979a25b84d60013393208d84c1c05c29a617c7d9521299781e1201174ea0f240980c293e3b84f1d34bb4cc1a020acf41f328449e1d3098590f1a4801d6e56eed6d721298ac94120103c9674d929036a7da2a63ec61030f62112780254eb7237588b43d6c45f1d64c84d65cbb87808757386cc6e012c7e48e390874c20075b91bac453ed0081f3586cc72017b804b1f9238e431d64a9b525cbba7e2e7572074c2af9400254eb7237588c35a1eb621031b3cca82880b468088acdc6e8919a11982158075973959ca8012b89321686644ac965aa29034aab65aecca2ae04909741e550716f2c5cbc55aee61080f81463c7cfeec5406d4bb253c923c2f909adca650f01037b13db0c4e752e5dd930e3ab843a6189d14cece57ca0011c75b758893d50859b3765a22282d1a02222cf19a04c4103290014011ba181a470044990b53302366133bba0f2e6710958c2070c81871d0039188a53a6c842cd9bb2d1114168d01111678cd026208194800a008dd0c0d23ad354b3591481a555b1455c09212e83caa0e2e5e2ad774785e7c0a4864a7f762a036b7962963ac21031dcc7809a9e4277743884ae53d0a80c293e3b84eed33384c67570b261c67672be50f1a4802391275b11267a1306f621031b3cca82880b468088acdc6e8966084668465ce5601d956a9930e33b38011f893adc8c45a2c927aa1030e3ac773290367809a9e4277743884ae5,
  0x1e48ed1c820aa057a857a9a56ef7a1801fcdf2b92045c5194c7173382305fc00974920cfe6c22cb0572472816455411d41221813019272f93cb218c592d56d411b5e7e051e8026324833f9b0c02c15c918b6cb438e70091cdc1261848cba140185f166f5d45d800092419fcc02c15c94180262c7006001381803c5934b000833f980582b92830170262c226b6b1b518f4140f012f38a0e526007b264d03ae4b4d7c1f3562d7b2f109be082b84d49f8297dd3a002a81a0060077c8e45a331795401067f300b0570c05c078b69af83e6ac5af65e2137c105709a93f052fba74005503400c00ef91c8b466020001c704e06134b02f2a8580615e3b05fc8a0b22606051ecc06533e34bf88d16c9c0247370064bf261821dff235412d3ef21411016f58ab5e2447531bd75176000249067f3d936902c15c91c899c605cbe0fc6ebe6daf2f65e2137c105709a93f052f91c80800071a8c00efba70bcff001540e7ad21133cb42d2a0022d067f34180722c0602a04e385d1b0547be9a82344059b34045c1001336b2410dc60ba360a8f7d35046880b366808b824c8652fe2345b270091cdc0192fc9860877fc8d504b4fbc8504405bd62ad78911d4c9ae1cc6ae91853de866f5d495ee820aa057a857a8020efe6f95c91c51540e7b013fb48442e03b3cb42d2a0c46a140181800172c0146e4c0613d5ad811b567c031e0025efe6b3409418e20ca5f9e99c11b31345059381943bf1329346a41781f1c02582d41ea30d81144c00d6d67a0a1e7c248c29ef4334adc768e4105502bd42bd57f3098d5c01076fa68afc3824c8648a0b4bf3c897d2382e8d480e012d9898f52a9c0ca6628877f80260f34d24075c294ac03b2818acf152d9d330432b8db261ca00d24b00a3e02d48e0c008247e620802c86cb9b195a0ac0e4485aab76c46947a0a3b04e7d623bcce77261781e1c02040045d6486cd20f28c705f1fdfa7e2ec2104864ac78f9fdd8132807cc515a31859067672be50f1a4801d6df622a7829d5c5bc800a28ac47e9958075678a96c7086980044194b456a8cfc66e06a656895aeed9335880b572f189d2cf8147709cf6c376998b80f0d0114f242fb283a6a0f98a2b4630b20cece57ca1e3494fc5c011f75b7d867edf8000639028d1f0291701dfb4f18a02042a7fef5f751119c20c2b84d62643298c0d101645bed201747c26033c6e091a0226fbd61edd69b6a5f3e42054e4126a08d06f738b7db2ad038e2483027032465d67968965716950deba8bb00012682369ac8c43200ae4c0aef85d19ad46ce90c160900b0ba9884d8008b439fe22de9d2342e12016335a109b219737f0aa074f7e0a5f751119c1f239830ac040084d600e3e990ca5f3e98c0da82344059b30745bed201747c26033c6e091a0226fbd5a6da42054e41241bdce2df920c2465d6796828030b9600a3737aea2ec00049a08da6b2310c802b93431bcb5aa63f21298ac94c61004804c37203c960075b918875085ae712818b23672d95ad3632b8d82484a00d2a8389f8bab5dcc2101f028c78f9fdd8a80d9ed86a5d9172ef13a299d9caf9429f68e5da801d6dd62288e9b164972ef1cd51d5c20075b758893d50715aee,
  0x146a03a12fab410570998a2dfc6d6a24614f7a18020cff6fb04ac48e8732674026a81b0232302daf066ac448aa54705d315d46be50c1644c01e82891bd801067fbd9e4904520491d26c9c024d0111bdbcd32e48b9818e1cce8006e7b60464d5035e0c4605a382ed5889154a8d7ca6032860b26e2a89803d050f3e8a752a3ce81cd785a071657c820aa15ea91853de862d3f33e76f9a6a2dfd2fab4105709988020cff6fb050056247438d321935e253181a6832880b26628877f8025cf34e24115d10b21dfe897d3c8508e0bbd5ac8d481ab183804a4614f7a18ed1c820aa15ea006fa29005b1e7402e8d7ca3e0c860b35846898036680f4144cb90f38a3562291853de8600833e1be99451300dcf0ba3e0c8d7cb584686e5b668132e401f86192e34844d16c93540700911816d5889bdbc45542603322e526e2af4143cdaa9d4a9a0223cc61cd786d5c9681c595f2082a81e79ada6be0f8b4fccf9dbe69a00833fdecc05e24108562472822696a9b518f2140f012f58a8ed289ae6c8dec39468020cff7b3012081351239e1134b54da8c790a078097ac5476944d73646f61ca35001541af8d6b8839c0b00e1101583342db084a74109b0011b7fbd920842b1239c194ec4d32a56c08c880b6bab08ea02673267cb6ac150ef94605d1e911d0247bca0048a0cff60269206a240e39aa92302e483022a7e4e5f2503031c3278e00dc8169f9f34d004ca45067fb509848e607d7b2f5fbf6082b4405a135845c100133833010dcb0ba3e0c8d7cb5846860b366808b824cb9007e1864bf2618495524d50225fa4605af83ed5889154abd69260326808a752a6d460b4fcf9a680245067fb013490351207bca15c16ad09a94b864fc14cc47afb1d0100003e280265067c3509806e408daf3f6cab66032270325e3c258d801326a13007c501854ae172a928182e0393c70311a800982c0c01f86091ea5472904e06518174dc491f066b54dfd8b99d62102b82e961f5b60cd2342e8c9ce0e701170d33c992bdcb2be1da3904158bb0102bd37ae8d2b742bd5230a7bd0c00df6d15c91a57d2233c8e0bcb8648d484c7163804b66263d4aa70329be426792695b8026524833f9ecc048160ae481d62f4a2cae4c864f3e112d5731c5b5046d989a70329be43fea6d7832382e8d480e0123d461b2bf2fab2f65e21379bd7499e49a56f0738306690fadc685d1939c5d800092415ecda48160ae481d08f4a236cc4daaab4e064940c4da989aa0279648c0b0c00c8aa80a9742e5b910c1a02293b81a6da39048e2dc860b2175367cec0124873fdac9837122a6fe6007d15ca5ecbe082b83f0d7f338c0ba12718dd6c4805876f5f34d109b1fdc58bb0000df2b92045c30613d5a4d1bb604604003567c031e4b86533e321dfe4b4fbc850440581c76f58ab5e2447533f0529ae1cc6aefba8a4614f7a18020ef86f95c91c38935b8c9ae14c8653181a202c877fbc850f56b1ab592fab2f65e91853de863b472082a815ea15ea008d415be8a2bf2ab108d24c8642002cc716253a305a91ad616f186c089adacf4143cdfebd7e2182c8be54bf3c897d2382e8d480e012d9898f52a9c0ca6f9107e2a4614595f495ee99,
  0x1873d9acc0421b8ac470cf7d228e0b8e8128d828f518d4119b022d9ee9ad70696a9601cf2ed8e51a5b5e2002a720920dee716fc9061272f8600617ef0147b30194cfad23542654a4b4f8025cf66b241086e2b1146014ee8000e38018cc9c0c1601c9a5817954004a1805c09de5e1681c720916570716f9a82324181b519272f8f01218018ed28172c268324c06276264f5692d3e9952c8d50006c9b8d056228e029dd11b6626d582a70328c0ba6d288f488e8123d461b022696abcbb699528e51a4405a002a4754a0d7c6b5c49060580749dc05b5e1c824716cb4045232eb3cb4007b359a490421b8ac480af7226d811a7032d582a6e2a8caebd050007b3c9ac9840f6ebaf37fa35f2004c21d03daeb21b8c8b8200266f66b26120842b75800031c81468f8148b80efda78c501021540678d01133cb42d2a05006172f49061277034db472091bfaa192c938184be948dec715da002a580720d1d0fad96d843ae146ba2f2142f03ef5803eea2bf982202d06e5a2e08071f21df332192302f319fa6e248f831355800973f9ecd7602410856247640e2f1a0b4a8040005006031c85cb6f814b4044fda7b4e7a31404085501aa430590b6db3db000873f9f46f0c01bab54860b2002a85b6e073d37049a5d839b824c3092aa48c0b22a7c2a570048a1cfe3812c91d2e901c7cf2144c864f5e9cc67ed6e7cbead0415c1fab0998a4614f7a1bffa0006fb04ac48e7838b2be2daf104153904902f637b7a443093f60e3748c9cc440587d55a73d129ba042a80e702a577e8ec940c0373c9ead92aa49aa06c08c8c0b6ac448aa54c7590dd742bd516fe109bdf35097d5a082b83f55ffd07bd0d230a84cc400df6b304ac48e78899ed86896cdc120b00ce6e00c97c0127691c029d85f1601c820a96fac81aea35f2f37f801ec984521d0856eb0ca630399f191016004b9ac904521baf8c40d747a9546be5381943059371544c00d6d67a0a000f679261145beb40d1016987490eff36b5116fe003cd82902401ba42e8b9ca335a10016182c87d544a6e85b6e042a3704a033c38b65a1c40cf5246a825a7c880b39af1af1223a98b40e4d70a5c322cae0768b998f8d41103748d2d5790a1ebd398d5c467036b5116fe8dcd001077f3d982902b123aaf7920c105b89397da65c00489fc5b11067a8194cc453a956a08c78096cd01af061da4664324705e5f0246be4728a43058d0114dc55130035b58dad445bf801307ab0521d30ca66229d4ab50463c04b6680d7830ed2332192382f2f81235f239452182c6808a6e2a89801adacf4143cfa48b7f1b5a8c00faf7a2071dbf05331abbeea2bf9841ba11be73e69a857aa4614f7a1801fedf2b123a03702000980c018f09ead970c8969f6c08e67c62202dab056bc488ea64605d35c247be8768b44058d41143bfcd2d5004c1e690451b09006e90309ead268ddb02302001ab3e018f25c3225a7e67c62202daf1223a9935c2790a1ead61da2cd41136ae4b40e2cb06302e8bcc90efc34b4801308d3d97a902b1200dd10288ce62538c605d0815c5e650597af394c1e8084d91be73de869185215ea00833fdbe5624740123b458f52a6a08a73a2696abcba439,
  0x148210ac48ecb7a45d237784e37487f59fb52840ae333383cc17c1f5eb48d01136d8c940c35b5936a626a81e8282302de71422a9401047f3d9acc04ca10ac4e24764e420ce4585d001546eb703aa802310f833f9f9d615c1e610938af83e2402af664213908cdb1617400551badc0eab0ee948dec800ac6582715da0d1c58070ebb85b5c80208fe60210da5625922c60e2dae4b2c13678a302e8dd6e2e72870b0419c86d52002a81cf5a4227e8eda25b030002c0383d5c0a3d0a95c325f980c8940c930c007c599d009ead92aa49aa06c08c8c0b6ac448aa54c75a46de85b6d9ed83758dafd9004b9fcf66d30120842b121b00c27f909a5825a7c2c032202c2bc77dd388fe268cf2002a81d561c2c0cf521b5a119ce302e8bcca36c239af1781f2d0397ed32cae0d41134f74dbdc1df6e0f57028f6603299f59afd985b6e46de3758c012e7f3d9b4c04c241085624758329b8aa752af4140f012f36a8e514007b260d23aee85506be40a34b00e1c024b6b91ea3000843695875dc11b6626d582a70328c0ba6d288f48801ac98480efb76340f6de6d534044d6d35f07d7b32109ca2ddc1695029e30b960980c27f920f57028f66032930c267d691aa132a525a7c880b23f88dab92d039f74e92b7da2d92caee002a3804a375b81d54e6dd87775afd9004b9fcf66d3012084371589163089ada6696aaf83ef2ae2f65e2137c105709a93f0528d82be4722d19b504602003655a071c0020cfa6d35980983613c9404f24bd781f820ad7ed384d48d4117e0a4d28a7c8e47009010007691038e11c17270311b0525aada82383d5c0a3d6cc4c7a95980c9381999f5933df4da989aa07dd38012e8d405ecd660241086c2b11fc42e8b9ca3333106717c1f7e8ed7ad2030020f57028f4d01101f16603235b5a67407a0a1b02379c51ab11004ba35017b359809936133be0c25f849ead4da989aa06c08c8c0b6ac448aa54c775afd9004ba1cfe7b30120843715891dd97af03f0415afe6709a9462e8fc149c024f91c9cdc0020049ae4071a85bc630ee857b84b4f91016475326bc507ab8147b30194cfacd7ecb4678fba745eb30a16436a9001540fbe0097439fcf66026120843715891dd5d9638e70091cdb4192e34bb8051ec1eae0098c59fcf66b3418090421b8ac480af70ac18018c3ba00973d9ac90421b8ac450b053c60b22f748ea00a950980c1601c9e38188d40c00018e5f0297ed4a102b82cbd781f5fb4cd58c2d038b2be41055028d1c02476914705d1b056a08db3131ea55381925f845e7f7dd3a002a81f7c0a3d83d5e603299f59afd9004ba1cfe7b301349848210dc562478bac9988cc864d411cc47ad956813bc4e0612fc21601867be9b53135404605917ba15ee34e7a314035fb2009743a06fe7b30120843715891df691a022bc0f9b572bf999681d18ba1657670e948dec800aa0fc06b6b3d050f38a260329d89b6046d5558021cfe7b359809a421b8ac4b24786e919999c024be0f9cd78bd691681c68e49657c3b470021cf660265066e2b7826718ba2f83e70092f5a4735e1a3925a0726032595f0ed1c9d89a082ad811a05ecd555c88604a0649cbe4f2c935409b534955200,
  0x179b75205624f9806152b8675a4a061346e040001c76fc14beea30615c16ac031e4bbaf0998a2dfc007c3598290431385816f3cf1a1c4800a8965781cf42803696e033d4119c20c2b82d5a5dd784cc516fe6071e67c643bfdaf124d06533144ea9c2e5e920c24eaa00489fcf35f241045b2c127cd57980ca0dc797f100a3768cf0980c800a8965781cf42803696e033d4119ce302e8bcc9781f27a84e6bc8db082e5e920c24eaa004ca44fe6b3017c822d96093c70da9e42a5d93884ae5f2b1630a00d27e167570a483095e8a8fa0e13186808293e074ceee13cad12eda53266a97524405a48d2c568c1f3104ca067672be50f1a4c4ec60075b7db4b4541fac602089301e483b04c4c063cba4567a00394e82809794632d9d4a634cc10a7834cb87a861800953214495e88081e48089304c063b59c567a72095c7215306d4bc229ac8829a5907563294fc6a503196c718f19004a9c0b4572a1467e1404ba00d28ab8aab655071759656bb988203e051871d3dba800c6572953c7e29103851e5364d88200800986e407920e81313018f2e9159e800e5631f8ec280959c960e011d02611c99e5d2e412b8cc81c0207cc413281ddcade1231040dbb138640c38ea9036a7759f0287b769455caa0e2b780c78ca8ac61b334459e091fbb04e62083be96dda2b2e6c656819d9caf943c6920089bad68a83f58c3ab194acf152818cb6752b8db3042a00d3261c9f85a483095711d82675258380411c99e5d2e412b8cc81c0225d481f3104ca048d2b7848dbb11455ce19030e3aaa0e29036ad7729dd67c0a1eec6af9432e6cdda28247f116798820656819d9c1b333b04eefa5bc6920089bad68a8511fac7a524a912c184ab88edcf6f091b77949c39902166cea596370095c721729ea3eca5306c55672f03d4aea2eb0cc2c833b3997366ed1436667609ddf4b78d24011375ad150a23dd8f8457d2801beda2469704c3c00023ce45428924760d73db0c1e7bffa0857aa4614f7a1801beda2b12384d860f3dffd02be9492a47bd0d230a42bd52c186f0912ae26de5ced6161c5d270b4f069431b950c6532958075678a65cd9bb4588b3cc41032b40012c89b8568a85119ac7d291f8ce37487f59fb52840ae333383cc17c1f5eb48d01135f08db63250309fd198cfd371226ab1add982d58063c9736000fe7b36980904215890d8143cf84f56b0ed1600983d9349035f0a60be0fc1bacbd994585d1bad802310f7f3f181e4071657c5b5e2082a7209205ec6f6f00246843815bc61238dd0dfd5879b4e7e38cf85f63a178d008000c9640e38004c208fe7b30120842b13c9002e89c6102b120160f30109c97c1f119b62c2e5ef46002a8dd6e07558cf84013087c11fcf660240ac48031b4bd241805807237b057c4800aa0d7c580749dc0d36d16d78007f210e65617063c62a80cf20680680886007679685a54003f9a42e0af8ba31b612f03e5a072fe66596080261197b30120562401bc22c87d5616db810a8dc1280cf0e2d96871033d486d6846738c0ba2f328db08e6bc5e07cb40e91aa0969f5fb4cb2b82202cd41123a98d3dd36f7134191df6d33d94ec4c9ead6c08dab3e82d58012f7f3d9acc0,
  0x1ebccf8cd756130184bd1bff7259f405cbd241848dec800ac6d84855f96bdb3181afdfa880b21df28c0ba47d48b80bd850f3f320de88f84bd6844f50c9d54006e95892462f0f80c00990c80a3a97d59f5a3820ae13316007d7b328b0ba3273839c045d40c00c2a57018da36c2004c244fe5f16c9616d18ba2f328c9cd781f110158331129c6102b83d45f42982d59fa3b970c80dad99ee4300322a7c2a57250309be77cd345a7e109b17efd98c0d101643be5181747c24011a7fb75208a271182db938c20562402c1ea22339be85318173f477179901800bc0fc16ac031e307cf2eebb5d58051bafdfa880b084d82d3f3e69a008d3fd208a431389a16f3ab0980c6b79c97ec7cd345a7e7f7a213316007c42725eb4a2c2e3404632c135ae09ea136b5d7efd440590ef94605d23ea47c2517017b0a1e7e67ad0a36c20b97a483091bd9001542afcb5ed41bd24eaa00374b2562491bd03e990c80c0097d580a3a820adf5a3839c045e80a95c0636256dc9ea193aaa630384cc5801f5eb48d01135ae17efd4405800fe482290c6c2c927d03e990c80c0097d580a3a820adf5a3839c045e80a95c0636256ddffed84cc5801f5eb48d01135ae0b00e27a864eaa36b5d7efd98c0d101643be5181748fa91f0945c05ec2879f99eb4200374b4562491bdb3c800a9a1c481cf4325c696dc4670830ae0b569775daeac2603213316007d7ad234044d6b85fbf51016003f9208a431b0b24e256dfced75605ee44c0612fd8f9a68b4fc4f50c9d5421d242662c00fafdfa880b21df28c0ba47d48f84a2e02bd691a0226b5c1601c6d6bbd850f3f33d684007fb74b4562491bdbb926ab264326b75e5f56820ae0feb22a7e6303440590ef94605d1f090049a10ff6ea4114592591841ec6f488606ed7494bcd12d8580619d69346e040001c76fc148900afba888ce02d3f3e69a031b054ae009341dfe5925883d60e2de30b3ae40bd8dede910c24a5e6896c2c030ceb40e3b7e0a448057cd345a7e109b1fde97dd444670830ae13316007d7efd5eb491016340460b5643c08d68b970c8740999ee4729322a7c2a574c064940c98cfd371226ab1ac236cc1c7a9227a864eaa36b5d17017b0a1eb426ad75e7e64ea9d06f40037522562491bd45e0b00e48300c97246f6696e1018c2d038b3e80049a10fe411b0d4561e08829e91848dbd252f1b82416019cdb4192e34b6e715d8024d087f1b0b2220a7a01c5b5f96710840aa683281aea66228d82801e4d54e208ad5db9850066f6d864ad0a160c00f0daa0bcff00153ff7b03a7c3eb6fc14c685cfba888ce1179941b96bc0fb05a86c08be4722d19c65826b5c00800580701c7c051b96d7f321905ee44c062102b2f9f12d573181afdfa8146b5046880b0e012d983a2df63d49243ccd7890ed289a0ca6628877f9a5aa837a13d429d53c9d540079b74ac492379806152b8675a4a061346e040000c78071dcb864fc14cc6aefba8c185709388900a2339c605d17994165ebc0fb07cef9a68b4fc21363fbcc172f46d8524181681d237b2fda6595c2002a6a08a151e6d460f01239484cf8c8c0ba0de88f8493d4327551a5aa877f8ed28d78926832998a2754e00,
  0x147218dc6a2612890161d0653b164de21ec2840f69e6ff003d130872c9fc6804a78bbc502b985006192c938184ddc3ff7b0dad08ce70998c605cc00fc6ebebf69965709a0c9a8229d8b1b5ae8b7dbd850900bcbe04f37faf5f88d7ca18790f6eb4db472091c5bf241805ee5277c2102b17602057a6f5d1a56e837a23e12f5a112d3e9952c8d504405926b8006eb68ae461e1c20dcd116f5fde2178d0080001f16670448bed14160a00d123a0c9640e3860b509c0c360449aac35a2dade61d025ab051ca41183c4de8cd2b78bb007a8f0bdc8969f69b6a1edd39048e2df920c24ef84205502bd41bd246a82202c935c37ae800dd6d218ae461e4f9a9e6971fdaeac260309e3a4405916fb4805d1f0937aea2ec093be1081540af506f400439bada692310c5725058782b84d4a0e707e0a445bd7cd35fde27d8e85e3402000063c976fa0bbc1695028030c9640e385fbf663030049a2d0e69224dc4f0b0ea9e051a408542ef13ff7a23384185709ac4c865019e34044cf2d002612e8b43a08d20aef8dd022b0900affdec36b42339c605d1b9a3003ebd97884de009345a1d055f1b85816de1ba045612015ffbd86d6846738c0ba37346007d7b2f109be09be1695028030c9649c0c269fd7efd4405a5f3e45bed1a906a79921a31c025af121da50deba8bb007a8f93be1081540af506f400439bada4da18ae4a0b68c5d1b9a464e6c00f88b7abdde3f8ff17602fdfb09ac4c8653181a202c009749a1cda6b23114862b9342c7f1134cb8d16c860067009056e6736ec0e9f0edec36b42339c605d1b9a42662c00fafdfa880b21dfef2ae2f778cf9d8b4fc21360146efee385ee44c064be7c4b55a2df68d48353cc90d18e012d7890ed289a0ca67d03d47a102b17602057a6f5d1a56e562f49d549d5393d42837a3d684006eb689246ae6f61edd119c0e412830ace2d984d61a022990c9a65c98c0c31bc4405a0b2f43bf0deba40af62ec067cec012e933fdb4d65ea31145726ef0226d6b9ad16f6140e812f38a0e526007a264d03cf441db0234868c00dd6b350afe6699aaeabe0fbcdfebd7e2182c8981cc06533ac3066308dc268332f9f266228d82b5046d983a2df690d1b5d5817b913018f5a113d429d53c9d543d47a102a815e958bc837a001fcdd6d1289246e38ae0f5782d4260327c0a6663e7e8ec0c00018cdf74e1615a002a81d3e1b5a119ce302e8dd7cdad72ce21ec2879bfd7afc431fcdeba40af62ec0028dc012e93421fcf46d26d188a2b9342db80001c7c031ccc864f814cc6aefba8c185705378800afda7894dc009742206220253c5707a8c14defa148800afda7894dd022b436b42339c605d1b9a30370f91c8b466020001c7d32194c606bf7ea202c6f5d45d80051b8025d26843f9b48c45218ae4d0b1fcac3003860062f3f856e700150024d0c813f8dc2c0b158ff00150b80f03a78c4acfc1486378fba8c165f06e5af03e815eb5d582d19be472020001c7c051b80267267f36980be46218ae4ddc0a1eed779c50d8114c76cd68b1d02472904605d1f097ad08d2b71ea3d081540af506f400375ac902be8e79001534389039e867a8d2dc08ce10615c266305ab3038f2e,
  0x16eb196cb457278a4401a02baa1d58ca56646940c414015aece5739048fd9421310419b3733b46282d88d29d82777d20cacd74099d72806910012c893c1ccc857f1c8c0a00ac83a0d222c652aee84a062b5d9cae72091fb284262083366e6768c505b11a53b04eefa41959ae81339d8c5c0797d88ebd41f028c4d91edd4a40dc4e8a613bbc4fa2a0309c90a790b261c920c25dc678099ddd0e212b97ca7525838041127cb638007037550a34a1f85012df361ffcd48bed141683cc112fd5f07d82d436044d2d5790a1ef1643f69381935a2d36942bb017b321ca35eb426e091bfa524aa9b6f3400550af841a3801279145d303bdc838b2bb2de30e01240bd8dede0048ce46a2b0f3706d82d580e3b970c9f9e498cfdffcd6b76d22fb99f2d141683cc112fd8cb057c1f2c03982d42dae4d81143bfcd2d5790a1ef164e06646a84ca94880b24979eb4235a2d36942bb017b320045e1edd230ec706d143de2cf36aa70326808a6d286b458e8123dd18e51a800aa157e6d5c9681c5960c605d1badc0eab0e1d20de8f5a12654b235415c7817b912d3e4405926b80093459bada230eb88d19e067a900153ffcf2eeba2dfcc0d193018d78913d5a9a0cb63749d4aa45248f8492d3f235408ce687ed2002a855f9681c596095c78837a2654a4405926b8008d46604dd6d1187a16d1f5031c49775da33c45c06002a7b361ffa325a7e46a8119cd0fda400550abf2d038b2c12b8f106f448a49af124d0653a954ca94880b24d70011a8cc09bada601187a16d18ec0de17e0a663577dd460c2b849c5ef011201515b97cd34426c119cd229227ab5b1ba4ca94880b47c260b2f5e07d7f330046a32ff6eb00ac48230f42da30b226068b7dcc064900bcbe7c8d82b539933e5c1ce022debf855039eb49be1401864b2071c138184d5e21cfe6b5c1601cc19a16d851a17466b501aa430590b6d9b8748f84bd684009348a2d0e6ea60ac4a24058752f826f9781f98c0d7efd4405916fb4805e5f3e46c15a8df60cd2342e8cd6a182c85b6c0116873491c863793030150337f9133e5c1ce022debe69afe6fb06691a17466b50c1642db6008b439a8d2431bc98180a819be397c72267cb010020f51028d1f5d517788010e7f351a4c0431bc98180a819be8c3604478bc34f7477db4605def0148bed141644b7daeac0045a1d00602611c8635135782a81d3dffbd119c20dcb84d62643297cf9a8236cc1d201746af07a8c36044d2d25e07e63035fbf40a376bab00116874018098472250c6a26b7e0e90edb60463a04b560a3948001ac98468f1783a439fd83348d0ba32c135ae0b00e2daf0e41247c25eb4238b7e48300049a451687375306e2b12890161d05912fd45c057c1f7b7757ad234044da8c1e02472901df6d181748c1db0236aaf5aeac028dc983a0049a451687301308e431b8d44a2405875548615a002a81d3dffbd168cc4670010020dcb84d600e3e990ca63034405916fb4805e5f3e46c1401268b439aac047218dc16022f4e106e688b7afef10bc68040026d2803e28e812d5828e5208c0bcce08917da282c3ddd05006891d3655a192c81c704e0634db472091c5bf24180024d228b4398098,
  0x15607157262eb19cc2674d20527c77178224f0e9852f0d63c65641d58ca6503196c70012a7537568ae51998bdb262e59481b5dbc94fe13f741c2630d01153250f9ae402f8fb2a3a512f03c1c02729e8c27709928224f0e9853f1a20a69641d58ca6503196c70012a6ead15ca33a17056281e1a4357d8e7a8240254dedc27807921c7e613018bac6003c1d0e7631f0e82a14040742c60a3400dd6d11859e63ab85c57b4906151694ac3de26872996425315929958a0f010240288d10366007938224f0e9852f0d96c7000e873b75b6b3519f0cc34091bdb6716cc2858d01143eaad39ec0b470dad4605d1b611681ccf2d1657014019a8227370064be696949874bc0fc5cdc172c2fcfe4c0635e2487ed13d5a9a0ca002ad8dd2752a91492151e6d4648d50995292d3e3c049101639368ec6849ae15c78837a23e12006eb69804616048dedb38b66142c6808a1f5569cf605a386d6a302e8db08b40e2cae0d41134b49781f60a359e5a0a00ce6e00c97e4c3a8b9b97e7f0b960980c6bc490fda27ab5341940055b1ba4ea55229242a3cda8c1e024726d1d8d246a84ca94969f2202c925e2b8f08ea34a06126e13a7aa3a697098cbac60d011cc26159f43e6874b35e02732041db4a6dd10c6cf88754224f0e98506f447c252f0d63c653f1a059186a8529ac96e9c1f028829a590756329940c65b1c21a60012a773a9bab45728ccc5e6dc28586e0943eaa716cc0b470dad3438918174bbaefff3c6e688b7f05cb04c06064be73704987517372fcfed789268329d4aa1fb4800aa151e837a13d5ad8dd2654a8f84a45246d460f01239368ec69235412d3e4405924bc571e001bada609191b3c800a9a1c4819b833d4120144670830acb40e82d58b3b79775dffe78dcd2133145bf9801f5ecc842720b960980c0048a2ed65f2410c6c2b138946e80bdbba8a0b1a022897e9ada6005fa610c6c1d1fc3ebf7eb05a8880b1b022bd9921cfe6b5c45874580722df7277c16d7e900ba102a8d482051a694520de88f84bd684995291016492f15c78006eb688c3936cfa5c326a73267cb839c045bd7f0aa073d6936263034405916fb481b40e38270309abc80d52182c85b6cdc1287d6d0af839b82342e930ea2e348cb04e2bb2c03982d42dae4d81143bfcd2d5790a1ef164e065369435a2d1f097ad08969f4ca9646a82202c925e2b8f000dd6d11876346f853b0192f9b82473700024f16873491c86381300cd86c3ff9c008dbd9b4c048210ac4836cf5a5e2178d2042a0a00c080080d503259038e2182c2703007c57ff361e6d26ab1ab051ca41addb4605d22fb99f2d141683cc112fd0bdc97c1f93ee617595ecc91f0925a7e46a843bfd82d436044d2d5790a1ef164e06536944ca94880b7ad08d68b0045dba48230ec682061c758ae55206cec1354c88f2e972095c7e653f84011c70318e85c15043d402099341e483c04c4c063bba052790038ce82a08798ec5e078a3ca616584ca72017b904b1f9238e42008e3814e742e7845f1f9247592a6d4972ccc2101f5e2c5cb2e03cbb5b1501a7b769455c09212ab0a6566c84d6e81307808e7a386cccec13bc698cd9bc505a1d30c4e8a0095441dcea,
  0x1661758c1d30c4e8a0073b74682d8ab462335330419021329b9973966c4254314b062531a49c2c012c892e164aa4fa50fc624f8b62ad188cd4cc1064084ca6e65ce5672a66c4254314b062531a49c2d3c1a5ccb54318004b224c555289287e3127928c746b150513a298d98ab9328c687f62bad90a71e48596600797cfe5d630acdaeda3874c20096b9dba8234868091c1787c791f9238e4200903b14e2a0e0f3d51d34b84c61a0207c78e3f31d5c8c2100449e1d309758ceda38acda0073b758cc44a050f6f03ebad6c1e53235769e63080840a61c5c7e96004b624c45c2a93e7e31101201c56dbd5f8328ad16d7f20a681646592406a88650859335880b62b4c94c69e0274f069de825ccb543185acad9b3a004b624ec7531554a23f18904831b020cc1019a10ca6e580756b2b66ce8012d942e164aa3f188689010b266acb444405a3404455a237418cd0866082c03a65202cd640ac19481a515a15560b60f2b838b978ab5dc7c0a1edd4a40daee5ca98fad656cd9d0025b1263aa94c7e3123438adb7abf06515a2dafe414d02c8cb2414a6349e0d2e65aa18c2d6560096bbdd4c555288fc62412206808650846e8364cd4cc10885a06684329b9601d5acad9b3a004b650ef752e164aa3f18905796d0b2583a23a8d287f49b84e9e6710f03c040d9a6382f9094c2402079204c068fb2852760893c3a6131b31db47159b400e76e97cfe1d5acad6284960c4640895ce46a88650846e8364cd4cc10885a0ca6e66c412c1875ea0c6cc55c99dd9049b84e9e6710f1db475ccb6531a4f069431859a68817f5bbc0f4143fbb1882061df1d2c763c7d5169789a1ca650f01036698e0be4253090081e481301852760893e3eca0e984fac4159b546340039dba942f9fc42cb9cb250f2a188c8112d958dd0cb4370d5040b2000250cc5c2c9547e329b838adb7abf065158ac03a005c2d164aa3f028dd0b4f069241850c612ee3626c8f0135206ceee853f85c4257098c340454c943e6b4aa8e402f230b23eca8e945b64e3a92cbc0f07009ca7a309dc264a0893c3a612eb1946340039dba2b368d1d2c73eb10bc0f309dc546d2eb1800e76ea8c69ea8e9a5c2630d0103e3c71f98224f0e984bac676d1d8f193ab8524184a8ea5b1c31b312f0d0039dbaa3151b40c293e09cf0ee13b804af134394ca0076388541f1e0756a8658e5c6d8f61b91678a32040e81333b44f24d8a0b4240288d101e4e6d0b1970f3bb888ea30893e2745004b1ba95310e90cb40e8db1eb1cbacc68640830ef86768bc4d11416878081201446881b3003c9cda1632e1e4751a5030931d0449e1d30c4e8a636625e1a007439dbaa33e0d3d51d34b84c61a020acfa1f343c07475708449e1d309758cc78c801d0e76ea8d267c1d0041a4104914cc8958076543c5aacca80d28ad1669a5b078a6af0590c81965ccb5581c626c976f257bbd481b3f6f94fe17098c340454c943e6b4aa8e402f230b23eca8e945b64e2f03c1c02729e8c27709928543a149f1dc270893c3a6189d14bac655c99db4763c64eae14fc2d930e003c1d0e76ea8d267c1d1a434048e7a83e68709e1e03a13018563c3ab8524184aa8c8c2c6d8d0faee,
  0x14f069428251c72583a0037588621e0f14c8d9094d8c200900986e40792ce8823fbbd5c1c55908100105919641d58a106408159f46a887809d942176d299335880b62ad11ba0c1a4133041df4856c9ccacd74099d69462c612b0c0893c3a6189d15ce345acad9b3a960e800dd5098904c33d050b9e13ebad4c8d63208224f159f5c2638e9a434040f9a1e02776d29df480e984feef570715642040041646590756284190206a88650859335880b62ad189d159b3a1ba0d6b2b960e81a4133040cacd56c9dd02675a518b184ac31ce3400375427431208287d759ed86a63f973d4c21000238e063310fc741504104e972094f01371f98eae17098d24180d0112f0d159f43e6851069e0274fafddb4a64cd6202d8ab44cc1077d20cacd74099d7a850c60eee5622092a3a0893c3a6189d15ce34004b1ba621d3ad4c7f3e05184203fbc98e6d5d07972b55ba70a40d1f028aab321a6c82975a075401a58af146c24fafdc2630d010567d0f9a1e02776d2993355991a202d050062ad11ba0c1a4133041df4832b35d02675a50224f0e9862745738d12a3a04908a2ae3dbb55482004b1bac431209d67c0a298fe7f7930840ba52b1e3251571edda007031164ab518a820c210b2e72cd884a862960c4a634938580258c84fa517e1849c2d2f104f069982150c6d9688950c4680894ca46684004b190b1512506cbc0ead566b1949501b281894d6b2b8dae03ca00d2de589f8b80258c35d2c94450540756ab358a64a80d1f028a6b520a75701e5bcb1842063c6486980031174b2519414a184bc3527aa516c4eb6b72ed4224f003adbac44a25036a7da2976475b5b1750e5daba84ce993ab038af77aa5d87e410449ee71a254740096375546241095c26371f983404159f43e6872ba5e1c73c04d5c1c64c38eae156c9d2418740992f0d75ea1449e3bb9588820893c3a6189d15ce344a8e8012c6eaa8fc624118dc07f0d010567d0f9a1e1c764cd6202d8ab44cc1032b35d02675ca15c1c56bb94eeb3e050f6c32e27d84200893c3a6189d15ce3430a098e94004b1bac4551f8c4825815128ae0e2e5e2ad771f0287b619713ec54f28e3313a2a5474614100258dd63aa8fc624a5ace97772ed5d42674b1cbc0f0893dce340037588602e27de2b84a1f0287b7529036a98fb1840c54130cfee131868081f3429c78f0e3bb694c99ac405a5558455a2ae0e19820ad939959ae81348596eb640acee1127874c313a2b9c68951d00258dd551f8c461412c9649429034a2b45b079772e004b224c75c2a9287e311512929940c5601d95c6d6a9b50068846d4fa7d4719004b224c75c2c954943f18928e972094f01371f98eae1490612f0d51278eee50893d2a3a159ddc2630d0103e687871d9335880b62ad133040cacd570715b2774099d6c8738d227450e984012c6eb15547e31185052272095501b71f994b1d3ab9000e061a9854103f8287e9c20a5d6c1e50069772e51c6400c75c278846d0eac652b54dca06242054ae36414ba80349f4facd645206945683f4e15560b60f2b838b978ab5dc7c0a1edd4a40daee5ca98fb1928c54f254752d4129c7921659fd8a600797cfe2b36a8c68eda3aae4c63,
  0x151248f8763214050081a605c9cf0d999d82777d2e242d88b3cc41033b39d43478d80011e8a3095ca851248f87632180a028040d112c99a99c83101683003136802c800095c516865040e8ccec1386b04efa4394f4e8130a80ce76309cea5cb33c6c0008f3a984ae541f0ec643014050081a099d76b74d20e81377685ca653c934564a0f01024020d9801e4e6d0b0eee223a8d283a628f1ce340e984224f0037458ed3d6a5541c57912571b20a5d401a5bcb13f17610818f1f5406d4e6e5acad471c961794a8d909ac3c040d999d82777d215b2732b35d02675a503a61738d0123f78d32282d88b3cc43a89d158a3c00375283a0eacc8cb1588280250bb03488005b2d15e400411034a14ba7e2e40bb30aca5158ac03ab7782cc8c7a0a028027f7783488ae371f5d600903a968a751190106e051053a434dae03cb40eadd68b158942caa60dab904bb972a63ec61030e2e3f4b27834a18da8e1b2a18a5831299c24e1cc810acf14cb2f19da2cd9ba951aec13bbe90e8133ad28c51e39c68f1a64505b11679887513a280258dd4a178942a0304804293c83c96e2129d364e1900449ec51e09cf6e532878081b33074c20076b754a8d258380474d904c94a40d8aad4a7370449e091fb14786566b94cb2135878081b333b04eefa43a04ce71a3c6991416c459e621d44e8a1d30801d4dd572a1044a09008556a0792d531f3a6c98c205217987a9539b8f6ed550715fc764ce13f1a5aa1a50311b02257391aa20224f048fc6681628f0cacd56c9dca65909ac3c040d999d82777d21d026738d1e34c8a0b622cf310ea27450e984012c75375965e64c705e5cb347e487d7580240ea5729cc8083747d8c205406d87a9004a988b457299489e3d178bd2b9cabf8eb5d9b2842c9873af50920c254dc9786a88349f414b478a18c39c68091f99da2cd9bbc6991416c459e621d44e8a006eb14786e3fbb0c9a255ab9516a28589639757db986e477684e8137299642533c934564a0f010240294ce0366007939902159e29b42c65c3c8ea30893c3a61048fcced166cdde34c8a0b622cf310ea27453bb95732d968f000dd62a54dd8f1ba18c9a25a074240228589639707939b42c23a8d288265ce5672a950c6531a61c5d270b0893c123f88b3cc43a968f000dd62a7d056d7299450060f010564a139ec366609009d8270792ddf483a04dd0263cb8dd7a84b060224f0e985ce3478d32282d88b3cc43a89d14eee5003758a944920adae5328a00c1e020ac94273d86ccc12013b04e0f25bbe907409ba04c7971baf50960c25546461636ef29385a7834a38e0449e1d30b9c68f1a64505b11679887513a29ddcaa18c0025add628f306ae0e14568ab212dafe0800905340b232c83ab1420c810354432842c99ac405b15688dd060d2099820ad939959ae8133af50c41e25546461636ef29385a7834a14133674b595a8e392c1d44e8ae71a001ba621d27cbac330b2cf414900f0faf15323570903fbbd5c1c55908100120a68164659075628419020567d1aa21e02765085db4a64cd6202d8ab446e8306904cc1077d215b2732b35d02663081d6940e9862745738d16b2b66ce987174aa8c8c2c6dde5270b,
  0x11e2b1f350109be082b83d5e603299d01b02340bcd3aa793aaa13318dcd00a3727a8476914705d7afc4375e5e9f6ba5d16fe602511b080036da8902491888351a81b903003934b02f2a80265067c350581703ef21edd8bb00e4122b78ce2d968089a65c0c00c2a5d37b78012691c159cbe420b02c5d2b05cb02d1993390020001c76fcce436a90015002652683409fcf86a1b840045fdd0e1e32bb022c2e8c9cc454f87d54012e91c6a1103420117b9d1666d32932cae070093524000db6b351789c220f074205605d230747be9b02344059ab3e43c08012f6b231149ff4bffd623384185705ab4b865334b9601c21d22f5a4575b96f186808a0d1c6b458e81239498f524980ca402e4a060574f319fa6e248f83135588179a36104f50a754f27551b5a90998801b6d7609248897d68b4fc1801bfbd217d308f56071f4266215d3a0d1c575b9a0226b458e8126d6a00267266db0498441e0e12fb67f9f8b00e166b5a65c2beb031af8d9d0480510e90b78c11eae1358038f87a92990c930194805e633f4dc491f0626ab1ac8d8ccce0f3035b4d7c1f97c097afc4313d02f346c213aa70036d8049231112800038ec06337e75858567fced9c226997030030ba360755028de1d7486b71a2d93878cdede0a976443092bdcafac41056368942a3c789040bcc9ea14ea9e4eaa004ba31066db59786a249191a236cd01aaab990c8940c988f49a37004b9ac4e028dc2e9183a3d22d8118e812d5888e526980ca6eea8d843ce82006db59386a1e24126980c8e0129bba8f5131a1745ce420ce40054ff3f0b00efd1d8c46a06000147a3b48cc0648e0bcce809183b6046d55580c6c4ab90bcaa8179a3610f3a0a754f27550025d1883409b6d65e1a892460ba357c820a962be85479b518008daf1003d448d40dc81801df34d169f9fde47ed4a102b82d5a5c82269605e550b1ba333383cc21adc68b6607558dd7d7c1f3878e1de06ac457ad22badd301934045371535b59e8287bc04dede0a97667c64505a44306bc1912fa92bdcb2be4705d041548a490a8f36a30784f40bcd1b0879d053aa793aa800db6021892442781c6235169f80c007f0a80a3d80f7e603201f15ab11004ca5d1a813d9acc04c9b0982e4177e5f56268de082b020021352038ec06337e75a002a16159ff3b67089a65c0c00e07550049a351887c320cf66b3418099371b02c1437374e412872f62f3238978de61168ce074f0100047ab84d600e3e990ca5f3e0b9600a376a08c99b06bc4934194cfa0d2d25e07e63037ac017efd44059b30745bed20174793d1b0879d053aa793aa800db6021892441e13c44d32e33e761801bf8ac152f435b8d16cc9d546f3080204f26a9c4922c0b179ef241820abb236f15d749d53c9d540079354de4930d7506f72baea4830375ce465d4ea9e4eaa0043204f26a9242a5e8abd0509a0cbde029949a282c3804a25f43b48801e49c47a18784f1a194751f290a492100103c9674099ddc4940c25d4848d2c568c132837848dbcb94562b00eace552a189f5e3298d24e16b80f27834bb972a63ea38c9e5ccdd1600258c7612d968ae5002078752e5984c0675b205677300d0011e8a3095ca8,
  0x1038e059894e0649c0c4cc4496ab40bcde74126a8136a692aa48c0b248d4d6d3109be082b83cc212570036daabf5e110b00e2bae8b2be37049041538b650af839b81a0229369d9e5a0a00c2fde69cf46280810aa034e7d0a5f2392de3004001ea543259038e1fe584e0649c0c4cc4496ab6a08db261028f660329795cd6d35f07e67587ed49833140bcc9aa04da988c0b248d5ae3e00425b6bc2215fa523f19c6e90ff23fcbc57d6018011b44a151e394980c6c3c48260324a0627626918393d5a8179bf6a46b69c6666be0f8147b30194bcaec198cceb00084b6db2d65e26898483097e4c560c70e45cd169f8d6d383cc17c1f9795c00ff6db5980bc4d2409c4c240e00e5ee53fbb257d646d1285478f1209d89bde02917db633c8a4fa05e68d841ada6897ec1e60be0f8025edb6b30178482be7912fd970c97c1f99d618331840f9b3074805e633f47c191b080036daebc220fbd2ffa6c9df06d6a3e052840ab003efba8a0d7cbf7ec185658072233d05ab054ae57d64b8644a0646ce9331f3f4764f1c0900a062788cba21d2135412554cc67ed98396f186b2da6d4c46059246af3a0a05e63d492402e8f8323610008436daebc220faad2e194105733d5c1ce00098421b64411974329d8b26526f6140e012f56b0ed160079268d63c2deb45a7e0c00dfdb60b96da6da686b8e5b837b7a44300ae9e4ef84205506be2c038afac8d9d0480510e90b78c0049210bc401a898441e0880c4fdb3fcfc58070b35ad32e15f5818d7c6ce82402884de5bc64105707981ada623d5c26b0071f0f524be0fcc864900bb052f319fa3e0cd62b4be04bd7e2189e3949c8860980cc95529b5313540461ac9d549d5393d428179a3610006d92488352e3484418e1b3e762d3f3fbad0eba345b270f195f5919999ada6be0fb0663082a46d1285478f01307ab8ed22fd1dcc0648e0b8180133a02460e051bb60468179a3610031b355564a060025d2691b6dacbc271307056f195f58716c9ada6d0112f8bad32e05c0e18e1b3e762d3f3f97ef9a8084df035ec10566f6f41eaf3019002652e9348e35086a2f1084c03810a9074875db02397a7dae9745bf9804f46c21aaab250309aa0230d49ea10036d0c492213c24736e9c4bd0edec0e9e23384185717994165ebc2c0b4fcfe2a05ee46f30a66224b5596570d4119a920d9838f524901a8146f2f4fb5d2f1b9a426628b7f301288d843ce824f50a754f2755001b649231106a5681d3e1b5a119c2302e830ae2f3282cbd787216950012e9346a10fe6da61146e2c118881602152e301ce084debd7e41056860b41eae8981cc064d32e4cc7cfd1d860060600054a803198025d268d421fcdb4c228b046168580854b8c07382137c105707abcc064d32e4cc7cfd1d860060600054a803198b0e4ff2c167109a0c85ee46f30a66224b55b506abd7e21bae8179bce829d53c9d550998c6e68051bcbd3e8b7f23610d74bb01284f50801b6902491888352b40e9f0dad08ce11817418571739414de20cdbfcb0009749a35086daf1306e220b02c043966c5a7e109b000ff6daf130442c236333335b4d7c5d0b81d9f3b169f9fcbf81af4dede910c24af7410550a8f,
  0x146c21b40e2480d1e0000491344c2200386192e01b90d2113e69acf9d8b4fcfef23f6a50815c16ad2e194c67ed602c66670798435b8d16cc3bc0be0fc6ebe70f1cce08c17f2f5a4575b9b5188a0b1a3923c04a2600877c9657c3b473d0508c0ba082af7a1a4614857aa05ec6f6f3ce283949b5556de124886015d3a60324a0636c6b27552754e4f50a3c00dd16002489a2612488032a018012f810147a860b4c3a70998a2dfcc002c35b8d16cc6d12820acce8070f1a05ec6f6f00c6cd811c886015d392818f41435623275513d42f7a1a60324807378489d4aa452485479b518db1b8f012f36aaf5a4575b8e5146801b5e0c897d0ed22dd16002489a47930880003be69a2d3f3fbc8fda94205705ab4b9042f2a858dd03aac6667079843bc0be0fcce80d811b5622009346a18f66b34180bc4ca0cdc6c2b13028050ca67929d53bde86480737848db02bd5ac6a089b4063b48a25f4dd16002489a479a0984401859170143bf1ec285e0dde741003d1b688220169d00153e852ff02bf6a4f91c8b4670815808010301c1eae051ecc0770597a1df8bc1bbce82da07064b2071c138184b55b5046d9899254e9c0ca6792f76b8ed22d783002489a479b4d04c2200f4ade1237458006d1201c2b849c60b2f12015795e119ccb2bb8c0b8e0128dd6ce6dd8754e2ec037ae8ac0e109b1af06004920cff4c23cda48160600add8754ce5b837b7a443093be0d6b842770b00e1da45af061ea30b6b900491fe98479b4ac48073e24c304277246de2bae8dd537f0aa060387d6e342e8c93e034e7d0a5f2397ed484a7101002102b038e20f57028f49c0c980ec96ab6a08cb6b96cc4cd8114e064d6d64cf25e8287bc0582fe99f1914166bc1912fa1da451c17488fa2f3282cbd0efc34b49783792aa536a626a808c0b248d5e74146c21b4246fd1a282d89cd88aa26570125a088b3dd56431040ce4106004164659075ba2c004b18ab4582b5467e32144104f5d15bb86e091c5b2857c1cdc0d01149b4ecf2d0500617ef34e7a3140064b24e06002066d26128883a0200f16ff361581c200296582233980265248cc19ecc048168903a1213c50f76bbd6006c08a202c6b2da2df63d49001e49a48a18d03e802202cf41422e08f78b4c8649c0ccbe7c998880260f26aa690c3b0000c66051e8b313302e88748222796f186b2d8f52a071c270324e06266224b55b5046d91bcbd3f1b9a22dfcc02c424aed71f205e68d843ce824d5026d4d255491816491a801b6bc220dd80562f4585d193988a9f02153fcad01ce084de8547bf47704158f012060041eae39498ed22031b4c064980ca382e051b9281933a027626918393d5a8d840025d1a8436db2d65e26898481b97e4c560c70e45cc169f9aaab83d5e6032030000636250300a37004ca5cff6db59784e261207056e948d7a71ba408550feb40738fd1d81800031b084df04158025d1a8c4220cfe4215896480217ba523f19c6e90ff215f58ff2f3f4771b44a151e394981b903c48260324a064ce809d89a460e4f56b6046d52c3e6a10415c666707981ada6be0fa05e64d5026d4c46059246ad71f424ae006db0178442c0f6605d02000444f018cc7a95,
  0x17436d8ec24f250f8621a028160092aa536a626a808c0b0036c8800c23c2fd212984804cd880472a960c2a63e0f2706cc111a2001d0db63b093c94491f0c4340507f04e5c0c7ca477260a492100104f0ce9c2bc698cd9badd68ab574502450b1446881b3003c9cda1237c2e67208300279732a63e0b230d50add1600258c7612cd5c940406430975224dc248071d026dba21dc2ce96699020eda518d9f10094568c009637d66ae54250f0660bba8f4143ebb9481b53c923c2f90b2cfec556070c00f55c98bac62f9d9cc2614019d749159f5e027778563a51139201c02089302650003b1d0df572a0ee1612b84c6e5f286808293e074ce1f3138dd0752583804112604ca00077b7cee159b4485acac50025914882cccc120d28e329f85b1840920c315ca95711d822651d25d4915a31201cde124a862dbcbca65251588248ab00eae53ab34d10006dd1600258c25a2b94003b79fdd8ac0e2a036ab76a95d4a78f1e80ac41031c18132807cc4ef094568c006fb0970ae3b190a008088184e75159e8b80f72044c2cb900be3b235206d4eeb2fb10f8341492420028f82526e10792dc3613a04d531f51c64f2e677848011463b095c76321403c120403018090180258c25a2b94040018184e75159e8b80f72044c2cb900be3b235206d4eeb2fb10f8341492420028f8241e4b70d84e81354c7cf2e663015de123bb892818328e92ea48ad183e6209940900e6f091b79758075672a950c6531a49c2d3c1a51a60840a3dbc0a2b41fa716c0c6e8b0012c612d15ca020020192655071cc2656d91d6ce33040c6cf880b6274b74d20011477ab8c80809199d8270d605e3601492420020792ce8133cba5c81130b2e402f8f8263b235206dc3615481426500f9894f1e6208000ee6fb19847a3b190a0080289de3607699852790d609c42570d84011e7739184a83b190c05004047cce2128acfae574bc04e7809bb4cc7525868080e01074d411290023eee701d83c12049f455e67809dc42576999c2633a92c3404070083a6a0894a3c2f8eb24b8052fb10f81490c95cb223fbb026500f98800ee6fb1984a93d01590ea029801f1c0380240e46fb19845e2e014206767195a0ea02c48131c03b7848db01c864ae5912a0365d61a97847a0a1401a7f791556cbacb29e3cc41031e329786a88349f8d4a0632b951f5dc5357ac83aac0e2c48aab2118c7edd1600258c25a2b940400480f1e37419934466c504804cb878471c940c24d444405c46880f2711c06009636d8ac259ac12c51018d4900b0036c8c44058d4900b22a8924184ac3d95c088d11b4246f8248e0389b40c84f2eb0cf4143ebba432572c89581c5406d56ae339054bc228034180129ac816465907562994fa587c0a3fbc8aab64bc3486985d079457f5ccb54f1e620818e3c6e8b0012c612d968ae50100100c13bbccef1a487008ea0286cd31c03bb6951016c568c1f3100241127237d8cc22e027d42b3bb84c675259801e1a02038045f65074d411294785e132807cc40090471bec62e01cceeec907008100106cd20f2884ca01f310023aea7237d84050011544920c495529b53255464d500012c47018f90efc34b4920175e0dde741,
  0x14bc418ba2665e8cad049a8888006d091be506e8b0012a89b2184b03114468130947988205306d861954c9640072eb0cf41452f08fe126385a3a513a92c1c02088a5da174ba922b4624039bc246d82ca6b295ca99287190206a851ba193e961f028829a21a6cfaee74c9d581c559081001059181a475a00dba2c004b166ae0902c2c7609aa63e7973001d8e86fb1d5c740b06126e14af44e81351c64f2e6630a4ee4c004a9d8e86fb215c9e4b1488012088a63cc41029836c30caa64b2017c743ee5b3a97847f090a492772647ca400763a1bec657278a44009044522062e5986195dbc952ec003b1d0df632b93c7f20049e4bacb1fb22c4cc3ad9c66c532e1e940c25e1aa2c030b1c772624d4410011100111a206cc00f271053400963a1b6b34f0d8240bc8bad9c374199b14cb87a503097719e02677260400413143a64e7d772b038ab769eb532b950d50a0b232c83ab1149fdd8a80da9c2493511100111a206cc00f2736816a58ea7e2e75723080600962d15c03b8040047b7684c9aaa0e1e026adb79ddc4b94ea5030400525e1a434c28834a18dca8632994945623f4c8248a757227e2e0f2724d444400368167f7639644a80da9c24a58eb080600962d162ae1487156ed5690cf41405634fef208009742309de0a2b104915601d59849c72162c78faeb52c7584030793926a222001b40b004b168ae5384a1e940c32b14977199d9c7809bab3077260400413143a64eac0e2ac24354282c8c75722963ac20183c9c1b3044688935111000da059f5d6c58f00258b459ab94e120c25e209571333087609bc2f921299e49a757206cc0935111000007436d867c1a04c1428010471a13bc1455c092103c9c9351110007d75b8e42006dab956a75202824cf88048c4103390418010591964235dbc8fc1462c78faeb53088f6ed28ab8124255071df4856c9ccacd2fb1dd00b8ad183e6209941bc246100dba2c004b1b4b45702d50a35280258c461ae9645011818567714924c00f13e4020022eb24366907946382f8f88a432572c89501b52c7400ee61a98bc1e09088faf0138a8feed33384c61a02074d411290023eee61a983c2264c705f21929701f1fdfaa2c6616417d88ea131f028e7931eddaaa0e2b6de7f792e83cb94e90014434c28834a18dca8632994945623f4cac03ab305a7e2eb79630806de123745800963a1b4b45702f527b61a9e485c03c785f1d0fc864ae5912a032ed0bcae549f8bb080715a331c1600963a1beb459ab81606159f44f907809dde671492438040800836690794426500f988011d76391be1f659801f2003c74a25d6303ada5f3b3984c28033ae922b3ebc04eef3387008273c06cc6e012b95d278099dc2ce390a983675722963a1f31001d8e86fb1986ae540659c66093a84d11a539e8e0096451dae85985c2eb20e99d9cb194ba84d2818b9e8f2b8dbb02c9571280347609aa63ea38c9e5cc757227e2ec20180258e86fb1d68ae05858ec1376d1ceae173099241875b392ea43305c900e6f091b60b74c9cfaee560715642318fc10191aa1416465907563294fc69531f3cb9a503163082571b62c612b0c5000dba2c004b184b45700c0045512483e00,
  0x1550715b2732b35d0176182d2ea424039bc246d848aab321a6d68036e8b0012c5700e4aa80dc800ea575175867addae65aa78f31040c711add68500694d5eac0e2ac8408d9b266b1d34c405a1a0244e961d33bb84ef1a499d9cea1339c3eed0b95566b40187cc515a337848db0930c16dd1600258e85705c0f1d0fc864ae5912a036a5751e8287f792e83cb996a9e3cc41031c46b75a1401a7d7714d5eac0e2ae4c5d6315566b401b7848db0930c16ed0bb745800963a1ceae0f8693e9650c307c0a4a060829d49b85701e3a059772e51c64869b5a00dbc244ba90900e6d849da176e8b0012c7431d6cae119b53f0b63081241862b952ae23b04572b529034a2ae550715a4305004123f31040cad033b3a242d7509a234a73d1c1a4721a6caab35a00e2b466f0912ea424039b6126182dba2c004b1dae85705c38ad21aad5c0a0094046091fb163c620829836656819d9cbb792a5d91216ba84c7e1544694e7a3bb032e90ba963a0d23ad006b305c568cde1236c24dd1600258c35702c32c70b1d5c800763a1bec35706644e414aa03200763a1bec661ab8322253bacbec43e050f6ed550715a4305004123f31040cad033b39de67890b5d4260e012234a73d1c36660691d6803099403e628ad19bc246d849d2176e8b0012c76b0d5c7e15099cec675efcb8078f0be43253fbb150198e87c00ec74391bec661ab852f25d08cfc143dbb4a2ae62c78faeb550714c2277d215b272fb1d660b099403e626f091b6126e8b0012c74b0d5c170819da26340c505a320444e6c35443285079268480411b839644a80da9dd67c0a1fde4ba0f2e56ab7962963a5206b0ac47b769455c09212a838ad939959ae80924d444400446880f270dd0c5559ad006009636d5c1210b2670cd884a062960c4ae369586280349f4b0f814414eae03cbb9728e32c61031744b75a2c72e50cfb0c5121299e49a2b250482eefa5b2e6c65684485b150910d365559ad00711a224d44440000258e86dab8243194ce2571b64085401a66c41470d4b0612ae23b04d3f173ab90012c6530d24781407976f25cad4fd7029034f6ed28ab9541c5690c1401048fcc41033b39d42673d1dd827789f455a172f956f2c52c74eae461638ee4c1492420020691caab30793926a22200000ee7436d6aae320482e1e5dbc972b53f5c0a40d3dbb4a2ae550715a4305004123f31040cb8f65c3d28184bc356f2c52c75458072e05858e3b930524908008261278d30ced10691c6e862aacd680307938366088d1126a222000012c8aba1b6ae090c6571b94ce1401a64085470d65a212c181a0212ae219a04ec13310413f173ab90ca4061588140128ab81242550715a123c9341a471ba1968035982e234449a88880033b459b37004b22ae86dab82612c799020cbca18c7ec3be020027d7702c861b30446889351110006768bc698008aba1b6b2568d8260c09435457f4b06188204ac3d8f8665629e34c33b46282d8984926a2618a0880088d1036606d091be500902dd3273ebb9581c5ba719287589155642318fca00d1f028640804006572a29ac8829a1aa1416460691c6e8621a6caab35a00dba2c004b166ae05f4547194a0618c20,
  0x1014b4104400446880f2704c9a977186cc6e012b8e42a60cb95d278099dc2a75723ac187f05801b6c3580703ab3c52d50c6741b2e1e36c8a503093514b410440044688da1237cc41e0b840041b3483ca31c17c864aa80da963a1326a5dc678099dc2a757247c24eb061fc16dd1600186b0530644ce7a3ba58eec1397844ef338700813269e026770a9d5c8f10b06cd31c17c864aa80da963b1f093ac180061a983c17a43a04cee1139d8c1f311700ede124864b1d28b6c9ca80d83804a79217d9411292963ac70904c9a78099dc2a75723ac18dd160023ec30918dc07f0d0114f240e9a822528f058567d0f9a000f1618585f2192c74d2a80d86808a790874c8e212b84f026030a6da0f0b2963ae5749e026770a9d5c81f340acfa008f3c586160a1ed867d759701ea61118596ef3e17ced20178a00d1d2889c9013269e026770a9d5c81f340acfa7f058023cf16183c2cc32e044f4148fc90faeb53088be7614018567d7809dda17778543e626f091b64e139201c0209858224c3f82dba2c0030cee150a1f5d67b61a98445c0897d8f1f353a04c1c0239e8e1b3307cc4ef0ab7848db2703804130b044987f05bac18dd16001dac33b85d9ae8c399020ab9318d98e6e3b2670f1a619da32818c505aa386cae73139b25830ca1424d452d041100111a206cc0da1237ca07926ade589571315caae01b745800619dc2616e3b9efaf1a64505b139b32670ca144a06293514b4104400446881b3036848df28048040f08975867a0a47e487d75cae36112629836a00d1d826a98fa8e3279731d5c89f8ba963aae01b74587f058018ec30909ddb47789f5cc2615019d2c7149d8bc0f30b2dde15900bdbc248e945b64e13921d60c6e8b0011e3b9701e11942b8060075831deae01800fe0b582b806002a81484aa0e02002ad939959ae80cbb6951016c4e6cca10b261c920c25618a00d27e2ec202a5d4915a31201cde1236c10cd9d2d656a38e4b006dd160015c030103c9611249d02628091e5cca9e0b1840c5bf90534b20eadd68b158940191f35070081b333b04ef1a4ba80aefa5c485b119ab2042cb879ddc4940c24c16a38e2d656cd9d04ca01f314568cde1225d48480736c112c01b745800612b80b2d6208170116383026500f988eee2048fcc41033b39d40532b42242d88cd5902165c3d28184982d2ea4240399b3a8ad19bc246d82258036e8b000c257140184558074116459a15581c1a5e9572631b31cc265acadd20532b42242d88cd5902165c3d28184982d2ea4240399b3a8ad19bc246d82258036e8b000ea612b80a7a15019c9cf139ec366600479daa851248ec2809529d816880b58c2089cd98b1865085401a64c393f0b3ab85471c66cea2b466f091b6089600dd2056e8b000c25724c16a2495e48800004b5b608b144688da1237c0a515702484aa0e2b64edd16001d2c2570140ac7061ddc4940c25d48480736ef2938732042cb00c568c1f3104ca0b595b36752c019959aefa40248451571eddaaa0e2b64e0074b7d84ae028756284599186408050046e8306904cc1031b3e202d89cd86a880045196b432020026d4fc2d8c20490618ae54ab88ec115cad4a40d28ab81242,
  0x132c84a6a99106c0cae01b0c24dd16001cacc5984c1b875bad18a9e28035470d29ac92c18596512b0f65041e26855908c63f0f010116e89d2dd3480e991dda171094564a88d125a0849a8888006d091be5070b9ce8133c93436063f82caa05618495c036e8b000e43b04c0a865a0746d8f59e29639796820c96833b46282d89d2e2344758318612003bdb6ca08609532572ba6402f3c04cee118e944ea4b0700822098f9a838040f989bc246d81d86120d819ba2c00170240fe8b266b2b9544334b20e82088b54d908143f4b1053a9e0d2e03ca1862dd68b158a503050b2aee5ca38ca4dc2a6c9b1ace74f2b932477260a49297521201cef33870081f3137848db039fc16c30906c0cae01bac18dd16000241104e3926a20800888000793986120036c240790a9836e212aa64aa575394f520179e8282a0ac7d947d621781e61031758ce6133a690ee03c74d2e1319fc16eb06000360601044a40f244785e2603485962b3bc74d2132837848db300a4f8ee03b7458003086c0d3a66086583165806532904915601d59918158328ad2571b5aa6d6c1e50068846d5dcb9471964c393f0b63081241862b952ae23b04cf2e93a92dc8250700972f1719e422493e05050063db0c4e752e01ccacd74099ce10159f5e0277098dda66099422b466f0912ea424039b6605700d86123f82dd60c6e8b000ee0d81e74cc10cb062cb00ca6520922ac03ab32302b06515a2d536b60f108db2b8dae5e2a00d1f028c98727e167b7524830a40da55c4bb972a63ea38c9d812a7923180f1e17c85966007b84c71d3484ca01f314568cde1225d48480736cc05f0a8acfaf013bb4cc6566ba04ce7082b8067f05bac18dd16001dc5c0d81c42cd9d32c032c5e0248a3741ac03a66082cc8c652002b06515a2d536b60f108dab9789f028c98727e167b7524830a40da55c4bb972a63ea38c9d812a7923180f1e17c8596600798d985d63384c71d3484ca01f314568cde1225d48480736cc05f0a8acfaf013bb4ccae019fc16dd16001dce70d842f51216b3675119acb062c8e8cae543542ac83ab54d90815298d0fd2c9e0d1053aa1862e03c940c2ee5ca38ca4dc2b158b184074f0942cac58f29836a99298d98b778295d45d3ac805ee6131e828260347d94e9639f588293b384c71d34c568cde1225d48480736cc0c3092b806eb061fc16dd16000be2a0d8544ae131b8e421a0e2982e1f09395d278099dc2a75720018612639781ee813184eee7a38ab42ec13bbedc5d64c46891c17b68492135b7cc4e5749e026770a9d5c8f10b47c240922ac032eb062b806dd16001861f0931cbc0f74098c2772eb0dcf4715018f4147609c4f903ebadde675305c380478858536d07871cae93c04cee153ab91d60c3f82c00c30f06838c72f03dd0262eb0dcf473d051d8273ebadde675305c380430b2c3e62900bdbc248e945b64e7885a3e1275830fe0b6e8b000c30d03c3851075b6382f1401a42cb159dcc00f2fb1dd02673d1dd8277799c38040f989bc246d8704e780d98cbac370094f41471c84faeb53065cae93c04cee153ab91e2168f849d60c6e8b0fe0b0030d60190eacf14b54319d06cb878db22940c24d4410,
  0xcea580166000000010b2408cb00001980018cac0b2901002580100ad4006503c54120901801960094ac00400948088ab00100012030ead400b30100160022302804005980b06b5002b806510100014025a2d80400288093642000016a008da800c00958143cb9012ec10005b008dab901318009f0280084000d28c0c9f0280140069731800005d82232c6000014606872480800648121692020013e051030c24c5000018c000c25c0a95020012404729d8000062801c476000012a04099d4007902000ec0074b9008003c8104ae30538408007201240a402001c2040da9c0ca902001480492c800800548105f1d0447c080090010d41c020023e04320700800718299ae803800ca07789f004005c809d67c010014e060206c0c1f050003804133ac18e703801d0070a1fc167b01000f8022583800003a8014848028012e05a337812008a824c4de048003e0a6497010008e8218c5c04001ce076197010003d8080413000440e00070001cdb0280090051237458db02801bc090784c00002e02012130000022070384c00006d816fcf1c23a70a354282c8cb2041f5d6ab572983650b629640a98fb3620e012b1840960c38dd0c572a55c47602b941a93511100111a2368492129b7ca01b0330c24ae01b7458000980236a00d4a8629f4b4a6703e0532042434db2f28b40eac72f2d0428e1acd8825830957124d44440036848df281053ab80f2dd6850b62a63ee012b8dd0bb9731840c5729d80ae506b0c24ae01b7458005904c101d59ca96a9b950c4840a94c687e964f069430c4a0612f1066034829d5c079772e51c658c2062c794c1b52c8d6eb48e0bca1998f9a9de670e01153220f994564a9094d63979682126a222001b4246f94186120d8195c036e8b000e50983636a00d4a8629f4b4a6703e0532042434db2f28b40eacc1ab1cbcb410935111000da1237ca0a38c9053ab80f2ee5cc6103163ca60da96471c17c7cd4b75a14332ef33870081f32aa64521298ac94c3092b8061b03374580072b30260dbf3c708e9c28d50a0b2344688da1237ca0ab5714332ef338ac947d75a9836a591c705f1f35070081f]

theorem accepted : checkW (cnfC 3 51 E0) fk 9 words = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_27609

open PEqualNP.Outside.L_lib_27609 PEqualNP.Outside.L_lib_27609.Chk in
theorem PEqualNP.Outside.L_lib_27609 :
    ∀ (E : List (ℕ × ℕ)),
  E = [(0, 7), (0, 12), (0, 41), (0, 50), (1, 16), (1, 28), (1, 29), (2, 6), (2, 19), (2, 36), (2, 47), (3, 7), (3, 12), (3, 34), (3, 48), (4, 36), (4, 37), (4, 39), (4, 47), (5, 42), (5, 43), (5, 46), (6, 15), (6, 37), (6, 39), (7, 42), (8, 16), (8, 29), (8, 33), (9, 17), (9, 21), (9, 23), (9, 25), (10, 26), (10, 29), (10, 30), (11, 12), (11, 24), (11, 25), (11, 48), (12, 35), (13, 28), (13, 29), (13, 30), (14, 17), (14, 18), (14, 21), (14, 46), (15, 20), (15, 38), (15, 47), (16, 38), (16, 45), (17, 31), (17, 40), (18, 34), (18, 44), (18, 48), (19, 24), (19, 32), (19, 37), (20, 27), (20, 28), (20, 30), (21, 36), (21, 48), (22, 23), (22, 31), (22, 40), (22, 50), (23, 35), (23, 36), (24, 26), (24, 33), (25, 35), (25, 40), (26, 32), (26, 49), (27, 32), (27, 37), (27, 47), (28, 38), (29, 49), (30, 32), (31, 43), (31, 46), (33, 45), (33, 49), (34, 42), (35, 50), (36, 40), (36, 45), (38, 39), (39, 45), (41, 42), (41, 43), (42, 44), (43, 50), (44, 46)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE
  subst hE
  rintro ⟨col, hcol⟩
  exact checkW_sound _ fk 9 words accepted (col_sat 3 51 (by decide) E0 col hcol)
