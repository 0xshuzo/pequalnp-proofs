import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27418.Chk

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

end PEqualNP.Outside.L_lib_27418.Chk

namespace PEqualNP.Outside.L_lib_27418
open PEqualNP.Outside.L_lib_27418.Chk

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

def E0 : List (ℕ × ℕ) := [(0, 19), (0, 21), (0, 30), (1, 7), (1, 18), (1, 26), (2, 3), (2, 5), (2, 8), (2, 22), (3, 10), (3, 17), (3, 23), (4, 11), (4, 15), (4, 21), (4, 29), (5, 14), (5, 23), (5, 33), (6, 17), (6, 20), (6, 22), (6, 23), (7, 12), (7, 20), (7, 28), (8, 11), (8, 19), (9, 16), (9, 27), (9, 30), (9, 34), (10, 12), (10, 20), (10, 22), (11, 16), (11, 34), (12, 17), (12, 18), (13, 18), (13, 21), (13, 26), (14, 25), (14, 26), (15, 19), (15, 34), (16, 19), (17, 24), (18, 24), (19, 27), (19, 29), (19, 31), (20, 25), (21, 24), (21, 32), (21, 33), (22, 24), (23, 25), (25, 28), (26, 28), (26, 33), (27, 32), (29, 32), (30, 31), (30, 32), (31, 34)]

def fk : List ℕ := [1,  2,  3,  4,  5,  6,  7,  8,  9,  10,  11,  12,  13,  14,  15,  16,  17,  18,  19,  20,  21,  22,  23,  24,  25,  26,  27,  28,  29,  30,  31,  32,  33,  34,  35,  36,  37,  38,  39,  40,  41,  42,  43,  44,  45,  46,  47,  48,  49,  50,  51,  52,  53,  54,  55,  56,  57,  58,  59,  60,  61,  62,  63,  64,  65,  66,  67,  68,  69,  70,  71,  72,  73,  74,  75,  76,  77,  78,  79,  80,  81,  82,  83,  84,  85,  86,  87,  88,  89,  90,  91,  92,  93,  94,  95,  96,  97,  98,  99,  100,  101,  102,  103,  104,  105,  106,  107,  108,  109,  110,  111,  112,  113,  114,  115,  116,  117,  118,  119,  120,  121,  122,  123,  124,  125,  126,  127,  128,  129,  130,  131,  132,  133,  134,  135,  136,  137,  138,  139,  140,  141,  142,  143,  144,  145,  146,  147,  148,  149,  150,  151,  152,  153,  154,  155,  156,  157,  158,  159,  160,  161,  162,  163,  164,  165,  166,  167,  168,  169,  170,  171,  172,  173,  174,  175,  176,  177,  178,  179,  180,  181,  182,  183,  184,  185,  186,  187,  188,  189,  190,  191,  192,  193,  194,  195,  196,  197,  198,  199,  200,  201,  202,  203,  204,  205,  206,  207,  208,  209,  210,  211,  212,  213,  214,  215,  216,  217,  218,  219,  220,  221,  222,  223,  224,  225,  226,  227,  228,  229,  230,  231,  232,  233,  234,  235,  236]

def words : List ℕ := [
  0x12909020fe030a4cc2b30a202c6c08a1d9c6959801268a35099fa194db553aa656070b40e55b5caea7002b93e982c3f00e2d388c45caa0e03002ad6c02c6600572845c087d8612eb849acce41234044e29935a58de2f260301001279b41a2e1801c5a71550715ad8058cd401a4fa9cac0e2da99381925a18da614db0c5e6f1f02854063e3e4828d14999101645bdd0ef80a91c4e684cb4400ae512511a582910820fa0082c660916280342c03a7d4231381401a7e0a1553a0d189ed1272090f814714c8bcd8412113018160193d2e19231b0224b7b1bd6c69599f4c66b3024830280325da02b338548e2734001449446a2ca442083dc349f50a8466500682802554e8346209161c8242c039c5322f36130184f4b9b0226f5b1a566920c25da08a0b225f2877c1f5869a0ca65a227340548e8c7b92dec437a1ade49d6b0c4e60057a89285212041e8143da24fe641f028540620a34526600224f842133e40617210646e4005048043f4603c7c004390828107c00c2e420c8dc800a090087e8c078f90c1644be116d04b06126b30a910d01136a5c9cf74eb5896f621bd0d6f2002bd44944614848107b9202c034705c32f048bb452660027118893612884240a041f06c1701c980c16bd4627325bd886f435bc800af5125118522709020f77784804876703c6a920c05006975a8648c17211b02240051a52a3f43001286a2590820f6672182c920c224cc975a8a00c6c0889cc4694a9e8284a061f4de4d360b80e2d7a8acd4900ba3de88d79a2d1c7f4593d103139a75ac6b790015ea24a1488624083d0349f50a8466500682802554e8346272091bd6c714ca48304c0625ddc4b358245800512511852270b448107a8693ea1508cca00d05004aa9d068c4e41238a64980c259ac122c37ad85807490605e6f4bad4f81436044f6c23491130190a00d36d20b920324327a20fe8b002893894479a8a443183d02c8767224cc920c0a00c975a8acc26c089a52a4a06134d82e038b4dc7a0a1f5869a0ca65a2273413d107f45a2d1c004e2511a6a218c1e61747b49226a4d06454064cb084e623d050fa6f1701c5a6b4691c940c0a00cfe8b27a203243213c49a96149802e45189cd3ad6002bcd624083c8329b69265848e0b9e82891351fcc82a0309cca7d45219de4005048048d238fc820f1a85006197805c8a2930001386b2109020f1050fd1241469e828880b1f5868b339fcc89a0c8a80c996889cd08c0ba3cb42202a1c7c211c03804912484c6e004e10850240c841e00a20a347e4144058280345900323700218841609bbc0c27328acc8860b1f82889469f514400510d104e061352c6a089a4883f2085006191b848040f1c0800a293488cb417242382e917722da06d5a92cd67b370012e8c1689020ee2110014160190d1615221f82868089f4c66b300a00c3f4609cca860b225da2b35064924b359ecdc6d5aa2da0004ba445aee0510d103f209381814019352c17229a822692f8980c41468a4cc19248acd40048a24d84a7689008003b04c0e2b3caed741e5406d72e753b79882063bb186c80189800b652204e8ec1281800780981454775d2e03ca60daedd0a96f8018eb6521d004ec,
  0x134acd24184bb1caaa042055070963b7d501b59af54eba3b04cf2791b021123f1a8f046390b8d99af50029128803a0c83411840041630048b0e0121601ce69a189b49c0c25c2c007a37130842e064402471181cd340a0093818091612e162c038bce431382b0387e0a2ada87b61260329b529f514580710014572b0fc822002850069d69894b619248015c9137168984211058190f69a7032900ba6d4a8f34961f828032bce6996109cc430039ea162d35928184f4d1c82471180bc5a0a868013e8c371509842154380a212e094b6c810a4214cb6d88c720066285261185048e29c398c4a40d06004a2a1048c8009f37150150d018648c15209b0223e051ad2c4143800d04d2105a18143ea28fe702002860071fa185a6b001e896421742cb024029681c212e15d48c810a6210cb6dab5b0595408c720066285269008c283ab1702d4aac21007808c564874a200632c9061a84844da4635a5830032603096860a9049e6d1f0286007169c4828a179bd541c3e0515ed63fb10f6624e0644c064db4852694705d1b0221a385667450590ece34acc2e36448fc00ac4c24d201184044d6603691850060c00c4e680a91c008d340a82d020694542555027834840aa85b6836600196a240149fc2061b818edf58075501b59af54eba3b04cf2791b0206a3c083d16a550f0118ac94ab18a69f0e945041551b710acd1297800cd52200e8320d3d5a08a0b25830877c24d661522225da68089b52e4e061360e4b7b1ade29d69a402e8f691f5869a808b4e2aa0e2b5b0a00d27dea4381235fcaf7a00144942909020f40a1ed127f380f81430039050e2f36000f84d210b20f012bc1000ae50a69182480c0cdc12349109e6d388c028f81801c1500434145a6e4705cf41448b4cfec44e3d4fb06179c8e69d56070a80d55b5ca2a157bd11afe21c0800a24fa50a424083d42269599b52e920c139ea97770b00e31381f8287b61260326b788bce49b6aab038ab6babde87d831cd3a5406945424381235fc005127d38942909020f5091c5326f81930184f4b9b022692f9ade22603275a62b352402e8f82a1d184b430f81441450a4c6004a230fa722109021061c03804200284dde232d05c900047a1884240841424734e9c460540682a005150a7834a18095e086f81a6d867c0a1ecc4692f89a042d7a9fd164f442bde88d7f00144942910c48108105d22d34796938191101532a410958009a4615c4904089b56a6b4b258304c0624d6c4b4c001286f3413a061239a74e2302a034150028a853c1a50c04ae561001536d2119691c1737a61226a25030540626a585260353fd5ef416bd49e8846bf800a24a14886261204204194cb513aa655070b40e56b60b2a8002b9429a2b4040e2f390c45cac0e03002ab6b82464005727c580a8035534195607132c255b5cf4144f068fa6350bec5006048bd3ad3159a8dc124805ce299179b11e48260302c0325a542a4434044e6b836ad52c1849bf4324327a20fe8b45a3800ae51251186a21899fe2f3704810fb38a645e6c26030969534044e6b836ad52c1849bf5401a4fbf0d6450b00d168e27a203243213e8b2571101532d1139a042590a91d5ef400289288d,
  0x1130422ef9440584e5f43a30d0111f028d64520908dab545b4000973e1082f1553a78345607285445952949ee9a0ca29fa996889cd08c0ba3c906b2285a3c9d6210d162b321fa2a7d8ba44b65b2c0923aa38a335ea218c84610005225126803a0c835140aa0d988550328425487325b49e0d28550580715d484d862360498891a5666f5b00198a249a00f85a210a82c108f4542f1c4cb08f4140029126803f1f0e8320d0422ada640853c1a6597542a211014a4f400331449412080211d07164ae578d8880a252da402e8d340980c2b309b0228f241ac8a168b835fccd7a8863269599bd6c29318bcde005228926803e9d0b4320d0422e194ca913ad62b0395cfb2caa1401a4fb69902165bf8a69c048b0e0121601ce631188b85e6f4db0c00cc51200fa6e2d035fc143e98cfed51401932d1139a118174896c48051195cb00e2bc74f71c15984d81147920d6450b45c5f1457b64b6a9068d0431908c20d2b300291469449a00e8320d4502e8d34244b626030923629319f0287f6aa65480057238f457170aa3a8e2102914fd1fa244e6220908d6450024cf6178e1a119041301936c31498c007d2b8a8491b0e2b5aaab38a68322c03a758831380015c983f8b9aa07169c4627055070fc1456b54fac34d410ac0e469a0f6622c95c4cfd110151640128e800ae499a8b42e1004e342061b818ade580754c1b599516abe54aec38043c04d8eca0f948ee7842054680841b306e3d650842402649701e3866bd400a4401d064210d042321d58b81665461080380462b798eca0f9494c1b420556abe54aed06cc3c04d94213b9e1925c1a02040051b8f44a5b090092116078d428030c90c85181195cb00e3db08aea44c45d9af50029126803a168642e0d058200c8bc409b0c34accdeb60024cf442170581918459fa2a42891f62e005226126803a0c85c1a0b0401917449ea203e0513618432186006158b245a69c0ca6d8641451a5666f5b001489849a00fa74190b83416080322e1d58b81665461080380463b283e5262b7908155306d06cc5aaf952bb65084f01364970ee78100146808119686e3d128e91c17090091a47078d59af50029120803a0c83415084583ab1702cca8c21007008c76507ca4840aa0d98c56f32842a60db24b8b55f2a57620029e026232d1dcf08e0b8d01091350dc7a251d0a80c12010a4cc8d2383c6a880b05006273122d1c19219e8284289335ea8767001489849a00fc7c3a0c83416084543ab32a2c5c01c0230840c76507ca4c56f2102aa60da0d98b55f2a576ca109e026c92e1dcf020028d010232d0dc7a251d2382e12012348e0f1a85006913505c8a2a031a9fa293309cc4880b1e8288b471fd16192190a26996a2a838ad391f4de4d36335ea118421d9c00572912893401d0642f0d4512e4e061b0224b7b1ac8a16891a566004c251267c26108211333a282c2a03225f227311e8287f888a4c06a08a44926d2306006151a8380413779a566876700130933e1082c10893491c174d0651b024eb10566400261207f3405a22d44c421541c569c85d103d9884c06149a51c1748c3d5ed92daa41a34510693f0e50c289b0c46c08868e1599d141643b38deb6,
  0x10d0a80c9f840a4d28e0ba36427d8ca4492a18a06006091789cbe15221b82468089cd346d4b90d1031368019888381a8a84f0b489aa9968884b200662811a7c18022421643a3116671f028540620a28526300220fa421346600af6b02c5a9c0c8b80e99610b4dc7a0a1f51440050fd18860b22cce7f320a80c9b690a4d2004fa3d10421809a101a4fb6946a964084b40e65974b257110144a5b4805d1ad12ba9130d5479a4fa6350c505006048bc4e5f37048d01139a68da97189b49c0c25c209a2c21a385667450590e3e0a8d41c0210c659af535ad0e2b744b3caaa0098f46c081a9e0ec133cb8166540e0103e5263b29081541b1928f10029100741906820d70a1ecdc7f6a8b00e2f16828020d1a288349f6b80198a04c1f06020043540e2f390b4dcac0e1e828af6b1fd889c0ca6d4a580716cb0240288cbaca10b25b4ab6b95d4e006627d307c18081ae030c9182e4236044800a34a547e86001a896420a4200e2d160c4e6088a2ba02a00d27db4a354b20425a0732cba592b95e362202894b6900ba34d0260326d8629319f22c8f840bcd82b3390d1c006622ce05426880581a4fb6946a964084b40e65974b257110144a5b4805d1ad12ba9130d550c50122c1641cfc14179b0f6891f0288287003311c7c381509a42104580a232e894b0ca109681cc96d15d4e9e0d1654aa36ca6832ae6aa75880066281307f17081aa1237a6ce63128034180129a88163300284e05404450be26031a218293485c902b3390d1c0047a2c9b081030dc0c56f2c03aa60dad57ca95d8018cb2521e5c0a351068a80d50beca29b048bd5e7337048600738a645e6c2648884f1169b8f4143ec84ff174fb69902165b30a69f410550ac739ae12c1849c50230866bd400a44a200e8320d3c4742478a75a66a08a422c692204804147c03c7c860b225f26d5aa2da027311e8287d909fe2e9f6d32042cb66335ea534fa082a8563a5830938a0461000522510074210c834f1352422c2a0305006293005c8a6a089a52a4a0613d1019219b56a27311e8287d909fe2e9f6d32042cb66335ea534fa082a8563a5830938a04610005225100742610c641a91038b2572daa4af1b1101544f4159a84a5b4845828030b914d41134a54940c27a2032432147c9a9938048df2010c64230836ad4e6b829a7d3eda6408596cc410550ac74b061271466bd400a44a200fa741906a42194ca913ad62b0395cfb2caa0b65850068491d51a8ca80d28a6c122f179bd36c3003313c943e9bca42008480329d6b26548ae0e1581cab38ab5b0595416cb02c03a8034248e8c4daa38f938182f37a6d864b431ed123e05105140066279287d2913084200847d3650069ba2055518346800519e8a44c210ba3e9b28034dd102aa8c1a345106942a826a58b00e2d960d4112ba9048ee469a0f6623497d30191601c4c064db0c5e6f1498cf9174eb10868b189c0566436ad4009e4b9fca4108bc405e7237a6d581c280355ed92aa8c1a345106942a82c03956d42ba9131114896cb658123c49b0c35044f6623497c4d170bc54dab545b40868b4eb10009e4b9fcf8520845c88147c1a022860b1acc0897c8a00c2b3210d1600451fcf86c,
  0x16c96d520d1a28834a18508c726f5b136186959801989e499fcf4420b044e41c55b515a724c4445d0b3f050f6621301852694705d230f57b64b6a9068d1441a50c284639083d8940c27a5cd81137ad89b0c46c08d2b3003313c94499f0d4421505a1728360447c0a3591482420033116682a1082e127f458e299260309e97360451e48359142cc425a1842380a8d4f6621f0281c02133e4828d14998223f34acc00cc49a25007c2a10824f0392b0382e8c2bdb20d1a28a3c5b2c2ada824782622418018acc89d621f828006624d007c3d10850160a0418802078d4223f0a00d10160bc710ece490612af23d051168e3fa2c3243003312c7c2a10c24f29308c72171b040040f1f2182c89679c56e6b5a13d108b4700198953e1508612790082236078f82d274305912cf35ad128f245a383243210b05263003312c803e950242c0716d52592b95e36a28e8880a252da402e8d340acc2267e9b0228f241ac8a160188470151a83804111fa202c87671a566920c00198964a228fa18093c81c5b54964ae578da8a3a2202894b6900ba34d02b30899fa6c08a2c58714ca3c906b2293220168c035fc6f5b1a566211c248300e012559e111fa21e47b448f8142f37905140066259007d2a108242c2c0923a5a7f28c680066251007d37080200d7f0612ab449bc8d41136ca05667469a0d25f450584d1943a307c0a20a2800cc4b221007d2a10824f2792ba021185094b0a00d169fca31a27e1c0c8c1bd6c2f37a6d867b448f814414505c8a4d4b001989346200fa6b2a10854f21c0380420161c532111b13018160193d2e1923054824b43001988b369507e129402472801d9f96c1e5306d76e854b7c00c75c29079095d9e026a80d9dd80a73f2f83e3a04af5c639402d9d8807a86e123d42b05d60069a90e8f5048ecfc393d2983662082a57667591e0267755995205e07918165d26914943d42925286157801a6a43a06e12091d9f8727a5306cc41054aecceb23c04ceef1410550a520f010ca900e92c8c0b229d064d71ea1492940034d48803a069eadf63425501b59af54eba0029106770d3c4184d8612d0c692f8f814268c90e4e41450a4c67c9313e44231c85c6c106b95540840aa259e83631c56e6b5a251e2cd7a80148803a0c834d7308a80c6c0889cca69222182c1401a2d1c1921801106a218a02d274c128186e86934d80b168b80e3139ab9f89e0d28d52a16d9681cca109654ac92e15cac9a0c8800a9d69894b6900ba3cd228030acc26c08a65842d3709cc48d239a4887a0a050067f45864864293001987c381a8a84e1105a4d2515c8c00cc3e1c0d45427108441693014425c1296190212d03996db2caa1401a51b655c1c55b50aea4569c93f0e4c0645d0b37a613ac425030fc1426c311a683d988d25f1301936d2149a51d2500330f8702a138842a1105a4b0f57b64b6a95106942db65085925c068c440054fc38e4121296cde984805c940c46c089b0c34c9000cc471f0e0542710854220b494b28c0b8822c912493018180192d2a1522001988e3e1c0d254271082d2483930182d3712d2a7a0a1a0227f321b4c2003e1a89c4215c8c0e2f168b4dc0a009e8280d1a1fcc8a2,
  0x17a128180c00a556e534e135320b181c0246f621fd164f441090e091927834a3519cd3a5459a34b22002a2c80251d24d8a232ea85b6ca10b2596006620426b339ab9fe300389cbe2d771a206960c2559e111fa216c29529ad2c2f36130184b4c13d107f45801449f49231146f218918865132d90c160023114883510c50b67e1654aaf39a68323003a75a699610b4dc900b9e8288f349f4c6004fa30fc2e14a942e913523c902a0305a4e0046220d443140996c1643a3112cf1f02928c420a28f88737048e2b60c8dc4a3a4590000a24fa4918722104d0e6a150192017149811f08350444e65349110cef0a00cdab5448fc2e36188b92c18083d018014aadca69c058c03237128e81232002893e92461c484135b044da97349109c0c0a00c9a870b908800a1fa310c1644b3cd6b44a2d896980c8dd16400027d248c3e1bc8413439a92017150191f0814980626d44be4d4112740c4e65349110cef0a00c2f1536ad52c180c8dc009f4a249187c3790826b600834680b16a88342e03a7e102d372382e7a0a244d47f320a80c29300c4da897c9a8224e8189cca6922219de140185e2a7d6210d6c09179b824735c1b56a960c25566714e1481a514f24d8aa16d8646e8d2c8800a251d08cbaca10b25960066204a8135980c2a410b8d87c0a08418828a00251187d391084818621a854064805c526347920f8b60b00cd6961397c2a4426030d1033fa2c9e880c8dd1a59100144a3a4aacc969800331407037950862209ad82e8f24244d416938a80c29319f16c7f4593d1042598fd182732a182c89679ad688b20234b220028947400662812a702a08826b34c128186e86934d80b168b80e3139ab9f89e0d28d525a071654a9a0ca75a6900ba65842d3723c907a0a05a4c572b234b20066280fc7c381a8a84e110856d2627c882e4220028fb1900331107035150843e1308966133bb00f2255f07c0c005eb8c06290289d6c1e4105576e842b298c2062abd82eb3aae586dd5ca0474091c9f5489a1ea1400d3402bc961c02118161b26914e85c078c8105f558d4f076099e566371e84858cd66a5d8e555007ca4840aacdc283649252861579d572a44d001a6c5402bc961c02118161b299151eb00e98820b55f19d64494a194f63a048e4faa44d0f50a0069ac8f21e598f46c08090b19acd1a9d48c0b2292834044bb1caaa00f9490815419c9025563c2572e40e9397c1f2f03d7abf58af0baaa199dc06233a3d47a8524a50c2af60bac00d3522683cb7732ec56c21001800c5648144e00632e106023907566e15a95588200f01186c80d94000c65820438551c2259e715b9ad68943910de47d16001989640150242c0d27db4a354b20425a0732cba592b8880a252d95d48900ba61aa8d90a862809179b824734d0c4e04e061f8284d8b1ed124b43084703e05038048f2410484111b059660066220f8703515084121c1183003360442a3534c901c0247968223911494572327c8800cc441f0e06a2a1082c12598d428c40700822723f050f6621301852603542d3f0e46c089b0c0bbf856674505912f043b38deb634acd241821bc8fa2c003312c944015024726a2a8389888ab4e491878ba30af,
  0x16e094bccc1a24d8a00408441c33038bcd83117130180c0092d3009179b824734e9501a535102c6600509c0a04e160b8287d379ed842e03a60323139a754cae809681c9b69165508e0ba8034913527da82a0309cca572b2182c2002a247e231c841e8534e1c024735c1bd302d35a348e6922258304a0605006955a1352c293005c8a0051249147e3593848181c260940c370489e6d388c06108054013c1a50c055ed64e06536d24cb085a6e4705cf414489a8fe643ec645406139951a59430584005448fc46390810916d039ae12c184aad09a96149802e45350e126c51297946dc660d000812103860874691d3c1a0a00d42a20c8dca4f409008e6b84b06000a24a24884240b0401c420716d4c592ba70322202a65a2212ca6d865753a302e7c8aa78349176a3e0a1601a85446d5aa1d1815208646e527a12dec960c0f81412012559e41468447e881c24d8a252f28db8cc1a001026a21038709d2a034e41229a88e2b75006928f637a613e5d253b82e424691cd2442002828f81fa310c16459002402088e0a29e49b1546dc660d00088409a8840e1c05d22d347bbd38381397cd05d4f069424946964ae5610014fa8a118e42e3649b144a5e51b7000cd44204d442088e024715b9cd3a940c1521c6f4c25d6a2b30929dc6c0893618004fa49186a341082c5d5b9c024940c1bd30975a929dc6c089a4709d531cd3a5a071501a595414d44514f24d8a0050a31027c35158841624850f6c23f99130191501936d2149a51c174892430031397c2a4400271187c34858701a51a8d3e702a0e0fa8a38b54d63421975123f0b8d8200209acd42db6508592cb00331020e1a3b896863497c7c0a13464828a00220fa6a21059146e1641cf41426030fe70279b461214605d1eef1397d22490c00c2a44343b8969837048e69d2a0e0123200331409f441f0e06a2105824709193cda2a030c21029348013e8f441f0d442133bd2e4e061b0224d86000d468251082cee0ba3e108d90a449231171f632180183002272f8548809191a0229e0d1b56aa351a58305406a556e534e02c60514f24d8aa16db2842c9659ac68432e8019888409c42cd50ba3e108d908c4e6ae80024649e0d28d46540694d380b181c0246f1a0b4dc7a0a244d47f320a80c7d8c89cca860b22da0735c25830955a1352c29301453c9362a85b6ca10b25960066221026b210d034a31a27e100c00a382e0b16a36422e038c4da4e0612d3009179f6320066281208837930842c130d024735c1be06960c255686a771c538520695546a20d27daa6922050064f4406486514f24d8a232ea85b6ca10b2596135980198884090c2c5d319f24c289393d100066220e06a2a10c44167728d44c4370484a5b39a74e2b74805ca8f24a0611e693e98d2eb51449cd81135b509e883fa2cd2444691c28030c90c4e6543059168e003313e924410c2c126a850f6c23e9bd30191701d3ad6188b95d000600536d2058c11c1738048e6b8169ad226a37c0d2c182503054064aad09a961498012320027d248c3f1acd04e13351a48e0ba68329135265842a031e828293009cca9d6b1f4de6a08a182cae800b80e6d5aa247e694a8b4d631172583010,
  0x144058d0114599cda462190c54060c00c52690b9211c1746828425c6401d225b669782a35438f81c02098e848f429a7d2ac6002893c833509820067ca202c7d61a2dee9a0c90de69d6b0c4e6ae0526548560716550a00d16cb0871f03804131d091e8534fa558c00512791a8335098200a179b824087d9c5322f361306468089cd706d5aa5830937ea202c8b47109f4595428034cd2f21c7c0e0104c74247a14d3e95630015ca24f235066a1304014882703084f825a542a4434044d63426a64e01239ae0dab54b06126ce139950c16448291e5a110151640128e83237090cc425c37a6d9021280359adc57b64b6a92aa8ca69f4ab1996cc0028d3c83400400a17489a91a47150182803149802e4500238d6260c0d0c47a0a0980c7d618acd49a822402e8d238500617229a86c7f45908143f1a1051a29330646e8f2d1581c592b8880a251d084b8c810b2d9800662b93c89419b8b41308029324c191c02468089cd706d5aa5830931b2558c212e32042cb661fd1642050fc68414680198ae4f225066e3516826101b050f6623e9bc4cfd174691640002b9267e3516840131b2e12c1839049271a38a645e6c260d0d6450b00c96860a9052ac610971902165b303237003315c9e44a0cdc5a1f84c20344b9b0224e061a464006627912833513094101a224f4141f028fb1f2190c30030b914d411348c89a9920a34e01244058ff1745b40e6b836ad50e3e0a8d52c2c070092ac637a6ca00d2aa8ca69f10971902166b7196cc0028d3c834004820337c9f63e4344138184b4a89cbe534fa558c212e32042cb66001989e44a0cd24c080c81e5d2697d5c1a6bb4044817633d06a53e9855878099dc60d30e0016c741c8c862ec4035d6e80529f470091da107a7c68088cc1067a48c68f0d928880b238b892761b020cab11a9e1a61c001dce832180000629038a16c1e4205572e741b258820618b58ee25a07562534094034045db943e4f6007cc00f5eba4baad1ca0d9c2268a4c3a4b02890beab53ae966bd5fb01a61c001dc8e2e048ed023d3fae03ca80daddcca56e80186ba530e05a1e5bb8d762b5e07c0c005fb000a243b04cf21c0189900af5ca0474093aae4727d5226982eb1ea1400d30e02c8a8f239d4c4101a020ceb21b9e49294329ec74091c9f5489a1ea14663b0700500af0034cf21c2f33042247a32db653512803400642893c940801da2980ca316c9d6b26d862931ab8387c0a2ace27b370b05c89679c56e947a2b5b05351280349f00844666b1c22d1c7f4593d10192190860a36e094bccc1a1453c9362801020e00bcc62734ea995cfc2d038b2571101532d11096518c437048e29c39ae0a4f44b0612a012ba9cd63845a38fe8b27a203243002893e92218902001091bd307318928180c00934d80b168b80e89679c56e4f4402464004fa54d44312004287b371f5862c03a68323139a754cae7e1681c592b8880a9968884b28c1b1fd1657538013e883510c5c2403a9450b63fa2d168e0027d18883510c5c36869553a0b169c8242e529bd889e0d2845c715ba50302d3725d6a7a0a1b0227d31a348e69220a24e1401a247e171b1453c6b1c22d1c7f4593d10192190860a3,
  0x10e001701b02b75481b610814e7e62b847409590747a825aaf952bb5d078f0135cb90eec05f031625363814728367089a20a5b819a61c001d0360c10315cec316ae03ca75d2edca7609b003e79039749ac7028e506bd74b3844d1052dc0cd30e0017c740d83040c573b0c5ab80f2ed043c048e4f4620829d7465589d826750119d22373b1e40e4805afdd447498ed0845251749a812831c0ab703001a21b053d04a5e51a8d98212a03592da28a853c0265b312ac629a7d0415428a00c00028a9701e5db94223c6007c68085eafc66770188d6e06002f900751b009e8252f28d46cc109501ac96d145429e010447834040dcec480591d26d01133d0638028ccee74099e40ebf721dd7acb662558c534fae03cb20ea082abb742d5c48565114945d26a04a0b129b4c38b7030018e1b028899ee968ab9781f2f03d82c130ab1a61c002f8f25c0381c8a4a0d01800b7031f0780933040767e32a414c1b2302d52df249318c550f0103a0e400188a9267089a20c58af14ab931ac0e8031982872806987000b70d018fea80d8f012a76f0ecf6c41019020c77119d22b40e92016b32a11c96394030dcc635829572b15e1d006330511524ce1134418d30e0016e1d0d039c4b40eb1840b32a315bc1c02298361f27aa4fe60078f0125f570ed08394030dcc5d5529572b15e1d0063305001a2b70d03044d17533d5abe0f9701ec16098558780997c9c771207008040007ca407142102a830520402753b83c760314af5c6d30e0016e330d0285c46059d82649261e44a1e02018001d288144e453a1d4ee00418cc340205094f01303000eebd0289d641d410556ae242b298c206281cea7719019625340940062961b9800b72206c0e243b04c08003caf80e285a075081559b8506c90031560803a0080e0b24a448e75330406808329ec6e3d1d024242c1e9fd9acd4bb1caaa05406d081553b7906c9620818e0552ae4c6b03a00c728061b9800b74011064067a094bca351b30425406b25b45150a7804111e0d010373b12016474819020673e0f0123b3f32d98956314d3ea60da082aa96fa159463582957274018018e80220e0640510315c2c7652c83a840aac4a68128068081d2707c985e07920165d5691524ce11345d48313af83e040030dccbd7180c52b60191cea340430582b55f18558373c81c4a78099dc60d30e000e83201b75481b610814e7e62b847409590758ee81ea0962535d07834045cb903a4e0f9317c1f2f03c900b5eba4baad22a499c226880c723130ab152bb5aaf982c1239d468081b9e4f0133b8c1a61c002d8e83201bd04a5e51a8d98212a03592da28a853c0265b312ac629a7d041542b298c2061b7548d740898040062b9c0a2a5c078364d5da08b80f1e024beae1da100e2530ab0223c1a0206e793c04cee301c8c400d15b1d0640331099f27a0a2202c7f8ba2da0960c24e267d8f90c8618019352c17229a80c871f0546a9952038045607334bc5b2c04c74212e16550247a3200ea00d28c0a534fa558c004f20d00100100c2e480c9191c17360451a683497c4c064896c2a3507008263a123d0a69f4ab1800a24f20cd41003048e6b837c80e2994b060f8f9260c926fd,
  0x10591418490091c00000012c38000011c009133008004900955000063819620100070001032824c6020019804bc3a00400b100ac0e8010018c0403198040074008ec1c01000cc020140000000e0092c38042302c3e5224a45081533041067231ac006233a04cf2000d8148a0c32825720763818ee0200200001541b250a52620803c0461b743a4e5206cbc0f54aecc2ac63818360553820ba0000200f2003f0e8100053820f63a04000ca09048f4103905000740856b3800002e80124ce000008a0c41b3800001c829d0ba030018e06412e80c001e82044d30e3440000670003cb7032e40e005d019d4be00001a200722f800005c81d80be00000ee02099e5c077122cca8040107008674887c98a53e98cf448058e012810091d263b42114e80f1db40443201b3dd2755faf03ec774305ca3d412e83cb90006c0ad30e2dc0c005f00016474992522453a3404466010c806cf4198cf475118e01202000f5040715a95ba81642e814c21031c0ec5738ed02051534c38005f2e40003198eceabc07005601d4005566544194438040f93090075ab890aca0d81400c75f2e40e1032a40ce7c2302c780922a48728367089a2ae2f03cc24f0f0103a545907562bc31ac0baaa3a00c663b0700500071da050aca5ab89a61c0d81400c75f2e4900705914e847170c80676039d41067062082a05150ed02005f2e508802401c1e5d5517d5c7409b40447778b3d06a53e8e01279590f4f86127878081d28b4c381b0280106671d030a21c022082a1f27a14506007818005d5500c4674018cce8440592522660117d5c4749b4044cf4198cf43805295ba8164308400515315ce1b02b4c3800632f974b905380f01359950ea020e0106e760f93090073bac4c8100d81400c65f29100663101004e03c04d66543a80838041b9d83e4c2401ceeba339f14c2d1e0240a2a1da0502c852b75842062b9c3605003197cba5c8e0142268a4d9ead2302cb807229d0f0131900cea086987000be401d8cc480201c1e5f571849ed01107808cf49074a24405a082a4748214506408018006358175540311b4c381b02801007533120080848118166408124ec673e0d8043c04afdc83b40ae00a63581d0183941b3844d105204a0452534c38000d814ea46058d01049488dc7a660804858653db359a9763955403a04a102a3d4120ce4ba0f11494812831c0a3941b3844d10500c46333b98d6074062dc0cd3]

theorem accepted : checkW (cnfC 3 35 E0) fk 9 words = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_27418

open PEqualNP.Outside.L_lib_27418 PEqualNP.Outside.L_lib_27418.Chk in
theorem PEqualNP.Outside.L_lib_27418 :
    ∀ (E : List (ℕ × ℕ)),
  E = [(0, 19), (0, 21), (0, 30), (1, 7), (1, 18), (1, 26), (2, 3), (2, 5), (2, 8), (2, 22), (3, 10), (3, 17), (3, 23), (4, 11), (4, 15), (4, 21), (4, 29), (5, 14), (5, 23), (5, 33), (6, 17), (6, 20), (6, 22), (6, 23), (7, 12), (7, 20), (7, 28), (8, 11), (8, 19), (9, 16), (9, 27), (9, 30), (9, 34), (10, 12), (10, 20), (10, 22), (11, 16), (11, 34), (12, 17), (12, 18), (13, 18), (13, 21), (13, 26), (14, 25), (14, 26), (15, 19), (15, 34), (16, 19), (17, 24), (18, 24), (19, 27), (19, 29), (19, 31), (20, 25), (21, 24), (21, 32), (21, 33), (22, 24), (23, 25), (25, 28), (26, 28), (26, 33), (27, 32), (29, 32), (30, 31), (30, 32), (31, 34)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE
  subst hE
  rintro ⟨col, hcol⟩
  exact checkW_sound _ fk 9 words accepted (col_sat 3 35 (by decide) E0 col hcol)
