import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27617.Chk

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

end PEqualNP.Outside.L_lib_27617.Chk

namespace PEqualNP.Outside.L_lib_27617
open PEqualNP.Outside.L_lib_27617.Chk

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

def E0 : List (ℕ × ℕ) := [(0, 39), (0, 44), (0, 51), (1, 3), (1, 13), (1, 14), (1, 41), (2, 7), (2, 26), (2, 30), (3, 5), (3, 28), (3, 32), (4, 7), (4, 36), (4, 50), (5, 14), (5, 31), (5, 34), (6, 15), (6, 42), (6, 45), (6, 47), (7, 14), (7, 21), (7, 24), (7, 27), (7, 31), (7, 41), (7, 43), (8, 44), (8, 48), (8, 51), (9, 18), (9, 26), (9, 30), (9, 49), (10, 12), (10, 22), (10, 45), (11, 13), (11, 41), (11, 43), (11, 49), (12, 17), (12, 19), (12, 35), (13, 20), (13, 32), (15, 18), (15, 38), (15, 43), (15, 49), (16, 19), (16, 22), (16, 33), (17, 22), (17, 37), (18, 25), (18, 34), (19, 23), (19, 37), (20, 39), (20, 48), (21, 25), (21, 36), (22, 23), (22, 27), (22, 29), (22, 40), (22, 46), (22, 47), (23, 35), (24, 26), (24, 50), (25, 27), (25, 28), (26, 44), (28, 34), (28, 36), (29, 33), (29, 42), (30, 31), (30, 34), (32, 36), (32, 50), (33, 37), (33, 38), (35, 45), (35, 47), (37, 40), (38, 40), (38, 42), (39, 48), (39, 51), (42, 46), (44, 49), (44, 50), (45, 46), (48, 51)]

def fk : List ℕ := [1,  2,  3,  4,  5,  6,  7,  8,  9,  10,  11,  12,  13,  14,  15,  16,  17,  18,  19,  20,  21,  22,  23,  24,  25,  26,  27,  28,  29,  30,  31,  32,  33,  34,  35,  36,  37,  38,  39,  40,  41,  42,  43,  44,  45,  46,  47,  48,  49,  50,  51,  52,  53,  54,  55,  56,  57,  58,  59,  60,  61,  62,  63,  64,  65,  66,  67,  68,  69,  70,  71,  72,  73,  74,  75,  76,  77,  78,  79,  80,  81,  82,  83,  84,  85,  86,  87,  88,  89,  90,  91,  92,  93,  94,  95,  96,  97,  98,  99,  100,  101,  102,  103,  104,  105,  106,  107,  108,  109,  110,  111,  112,  113,  114,  115,  116,  117,  118,  119,  120,  121,  122,  123,  124,  125,  126,  127,  128,  129,  130,  131,  132,  133,  134,  135,  136,  137,  138,  139,  140,  141,  142,  143,  144,  145,  146,  147,  148,  149,  150,  151,  152,  153,  154,  155,  156,  157,  158,  159,  160,  161,  162,  163,  164,  165,  166,  167,  168,  169,  170,  171,  172,  173,  174,  175,  176,  177,  178,  179,  180,  181,  182,  183,  184,  185,  186,  187,  188,  189,  190,  191,  192,  193,  194,  195,  196,  197,  198,  199,  200,  201,  202,  203,  204,  205,  206,  207,  208,  209,  210,  211,  212,  213,  214,  215,  216,  217,  218,  219,  220,  221,  222,  223,  224,  225,  226,  227,  228,  229,  230,  231,  232,  233,  234,  235,  236,  237,  238,  239,  240,  241,  242,  243,  244,  245,  246,  247,  248,  249,  250,  251,  252,  253,  254,  255,  256,  257,  258,  259,  260,  261,  262,  263,  264,  265,  266,  267,  268,  269,  270,  271,  272,  273,  274,  275,  276,  277,  278,  279,  280,  281,  282,  283,  284,  285,  286,  287,  288,  289,  290,  291,  292,  293,  294,  295,  296,  297,  298,  299,  300,  301,  302,  303,  304,  305,  306,  307,  308,  309,  310,  311,  312,  313,  314,  315,  316,  317,  318,  319,  320,  321,  322,  323,  324,  325,  326,  327,  328,  329,  330,  331,  332,  333,  334,  335,  336,  337,  338,  339,  340,  341,  342,  343,  344,  345,  346,  347,  348,  349,  350,  351,  352]

def words : List ℕ := [
  0x139084316f1134e40d1732b83870092ae306f710019cac4c9cadc0106914123d2d03828032c9942e53001584618055b5a674b618820e59c19db6cc10b2ed4c9922c2cee16fc455268088f8146d5d10d4a4eb3404e2280309ced1c17c7e14f5821adba656b9054e2b37bad9921a08011261b30a1e7457bd11cc2672095d33a71cdc00f475381976a12b8dd8e5709d8266c089d576695c128184db29e5d4e19b18db2c810b2e74cd933a04cb40ea2d50e7a42c64e42053fad63f54c405b15b13ad9841539adba8f7dace031983b567f133a0a00c273b4705f1f85486822b378011261275982e9187235d0d8119d026d75f9dd78006a238f04db28309abf25a8dac231f029b33e21aac01156a13881620510d563f51c505a4a0644e7a4d5fb5846d5b213ed911b5bfe4e7569ac03a62084660eb380a3df66b6e995ae4153a202c87b52d64c676db3042c9b332ecae5b1366828b858acde0090986822571bb1c2df3b04cd0113caf4daba00390e86a27db05503a9c04e31a170a00d17ad09ce6008c445fc2ab5c351cea6b08cf0136aaf8eabb250309b6827da4eed432040c6d645c2db34133b6d982164d999765004850e61b556e302e890b6376888cf22aab6a08c840a6bafc82a41fa9a2f06003610e6126da1c0e2b09a822795e9b574636b1a5b80066a1c9f69030a4e827384485afeb0456b82b37bad983f5318dac696e2c6004b5f44678008db550e61b4581fe708d0b84c068cd6c5274890b62aab2102882a4260309eba360462f0634b707ea643059136788cf096be6a08daf6680d24eeec35b81d02671095cf3970cd9632431b64566f75b31170b6cd05cb62004859261b30b62b5c899d2342e1401a2f51139c1fc2a81ca5681d8cc1d67010044200b0448aace2e8bd46375c7f0aa282d81ca622a95a0747c0a8cc1d670120a9d101643b70d01136ae886a52703096bb3a04cf2ea89cf51f0d26afc01006bac114763518acc1643be912d74605cc81048ba8ced5002391479313a85503a9c04e31a170a00d17ad09ce71016c555642050fd464a0644e7a4d5fb5846d5b213d746c08c660e8f7d9adba4153a202c87b1bfe9075759a5bee6133804ae99d38e6eb3928acdeeb6622e16d9a0b96c40090b2cc365099e5d4775e2402e4c06236184b5f001aa8e3a13ac8236bcf5aabe890b495608ad7222738d0b84c068cd485271800aa07295a0762f0658c00c6d61fa98566f75b3000fe6c2c90e6830d8c46d79eb557d121692ac115ae444e71a170980d19a90a4e3001540e52b40ec5e0cb1801a5b8636b0fd4c860b22608f4143fe90f3a2b984ce99d2ce4aca10b26c4f7a2336702b37bad988b85b66820090b94c362061357e4f52b58464205356783f54c405b15ae44ce91a170a00d17a889ce0fe1540e524b5c2d03a6808c660eb3809adba4153a202c8781bc85101a4bd68ce81339e72b1920acdeeb6622e16d9a09b5c2f7a200242e564986c4133abaceed470094c81072ce0cedb003899a7831585d6e0129d026e5709e5aa6c0899820775e1ad72e39b995b44c06328424f52b2672cd9310814e6132d03a41553a692b3944485b0015456b903a980237107f3a96068311287d60,
  0x170df04e6d73b29eb048fc2800e266224ba4e838b6267488dac5006159ca042a80d25ff2774099601d75ced6b26139b5ceca59c063307004519a892ec04184b5c136ca68089e5da6d709adba8f7d801cad44493afa2675d1dd33a7b0a1942179d099336003d1cce1665f1b26275320427809b2e6e7776001c6cc47228e97b02886ee2536205e8d21126032d17326dc670091cd323c04b3e5a394ead83c23bcae6f00082379749c371508c3a18062f01a4fa69424d1c02421681ea7c01045da88a8461d0c0317a059256245563f0525006bec8e532082adaf94415cf22c038beead135802089c371508c3011862f20b24ac48aac7e0a4a00d7d91ca641055b4440510ddc4a696007df2885ea15027c2b9e4580717dd5a32e5fcac01046f2e5386e2a1186018bc38d356f38048e6e7690899e6a00379a0803708431770ca6dc699b71c0247373b4844cf350800a25332b4ac5a0708eda160195c86151e820020d2402c82fc149481af957945584405925690815c1d18fb44964f40082341386e2a1185e18ba99848052d038476d2b90c10010692016417e0a4a40d7cabca2ac2202c92b41099e102b5e07e0e8c7da257e862c9e85c07169241c0260cb02651004117654230c03010b45da22737f9c04c06149ddb1688f0bc9f4466dd63b098bc19630046be8d2dc31b587ea64305916ff545dd136690d05d6cc159bc012b6f288c25418061991a57071381956dc933155206d4e83419f45c0716925571e070099c2208935a2e64db8d401a380493e9a37a5c700969cbc7a9f0994575631da848eb639b24012b6f2a144612a0c031771236e42dd7c2a838820aabe34857b2703299b733e5ab60f2e656be0fb04d22402886de9b8b2b4aca60d88eda1601af50aa541204f857218547a2c03820022f4602c8306159481b0559145584405925620d243f2e87364c259e006f2e950612a1186018b18a1eb467bd11d02672095cf3970cd9902165c9565637f9c04c06149ddc6e08f0bcd41166da63b0979c0cd2dc159bdd6cc90d04daba6cb0000873093e88da65084c81064ce4ced573098f01374d24eabb800a8956081d4e342e8cd6ceee9890b51c178acf9230e0045a20fe7536598b0461a0c43ebb2f8940c6a08c9b686bd023c2f8ec264341003610e61275a17c4a06350464db43667d1416c4eb7181746ea7021540650b20e93ed2b5932c601178335e80ff38444e626030a4ef1e17c761321a08acde0066a1cc375008348a0b1f1681c160195cc815290800a2335b404425b8b3dca6e091c5c69a0cb4e409d8d2b838abb9ab6e409232662af814a9036fb44afd0ca741a0cfa593d0b80e2db8001f8de5d2a0e4300c5d01c573216c8a200283002232982c7c25b885806cf8f054aa005f2e956580c022e61540bdd0af66d09138196ec893719003795a98415c83cb9972de54d0112f03ed336304d200672f97425b8891b7216ebe1541c410555f1a42bd938194cdb95b1f680899f2d5b079732b5f07da66c609a4480510dbc476d0591d37167d0a54c1b7ca217a8552a09027c2b9e400fc6f2e9507216862e0246dc85baf855071041557c690af64e065336e569582c03679a82a52003793480,
  0x188b809aba7fc9cead358074c41071cdd672532b6994c0149b9d2cb2f03cc2bf90c2e37085ac0952ff48bf0dade33b6000de5122cb8541c0c030bf099ddd2795ea382e4e06236184b5f350ed1416c4d471170135747575b804ae3a1b9670f41433042ffa43ce8ac99cb99be6d6f245f8f782c6e112185801d0ca458a1801746c311ee96a08cec136cb00f2bd2703096a31f029af3d20aa886a848bf00113459d098a315406a503394605c2a0345eb4273980235117f0a1c02f8fd023a766b08c4c066ccf85675004822ad4141d83ab3942c64900153204303a533676ea133fce026030a552e16c9dda82b6b90d50676c1b5bc917e2d604f782c6e100074399948b6f891b7216ebe1541c410555b1f57c690af668089381967b9532e237048e2981d5e9a72f5d58c8eb3830ae0a8b409f058074dc585e835306d4abf84b3ce6c90037950a23095070300c2fc0a2335896e2d01133dca6e091c5c62129268321401b4e409d8d05c7cae0e02802abb9824805006834905356bf2e846b1aed70adb92fd0c833e964f411250b80e998a8b5047364801bca852a88c2541c0c030bf0d285369f260e8120e010f53e132880176a21c041702d8acfa22a96c08c7c0a6bafc82a42636ce8133cae1ab3f8e0be3e77899d086a836b7922fc90c2c00e0459d852a916c567d1154b60463e0535d7e4152131b674099dda8795c385b2cb6eb567f1c17c7cef133a404e228030adaf2185c6e10f782ad604917e1b5bc676c10d508a53a1dfaa40da9d062e038b4f8800aa0df0dc1236e42aa0e2b4ac16018547a080082c825206945584405925620d243f2e8af8d2a62e857b1cdc89cbc2eef50566b9d946f6389cda5c07985985f6891d6c3b5080256de511506018660b622a98ad887c0a20a90980c25ae0d01135b81c42572bb49ebd00449c0d43c9b084b81540e94ff93ba84cb00eba674b39280200e665ad1ba1135b80d2b871094940c72bb49ebd3c04ceadb70b64eed465c95641d58c9dfc2a80d489aa48c0b8800a8bd69ab3c1faa6202d89b5e2a75819c8011a7b399689036198842b6b88daf0d6cb011c17270311ae825aec00d4481d498db133a68ceb9dbd050cc10bce84c99b001ece670b29b2287ad19e74274099c02575cedcb386608592d931041c6ec32b5000f673328ee666a05d1b0c47ba5a8233b04db2c03caf49c0c26ae8ead331041c73732b69942166ced932475099601d74d256728800a9ff5125a8e2c2e1f02a335b6bcf482aa0046a2702732d1206c33109ae2572bb5c2df3c04cd0113baf0d6b900388e86c26ae9a674b618820e59c19db6cc10b2ed4eba540854ff93b26490138ac20228030ae0ee16fc455268088f814d9601b5744352939f71f853d6086b6e995ae4153a202c273680114862ea9c46d59fb5e7b1c17c485b213c454ea008f441b02b839c60167140180110582245426809c60167140185678900be3b3f88cf1a9653cba8980c58c90c6d325aed90213a5ed97377141d9b01139b51efb8fc28008a449749cfbb21d5a6d4b118821148099db64153995ae8f7d8019a892e93a034a755aa042a65085ff2764c916167809c45006159e2402f8ecfe233c6a5f5c825,
  0x14225d02853f07cba13258c1981d31256260098cadbca4511b8a818378aa0328819c9641d150196b26149b998212f03d97377fd2193392eb29c425730996300308a23b09003a1c8e0439d84c25099d5d6796ab804a660838e6e656d32842cd932d03ab39440054ffa432672e613394227774a382e918736046d7a04785f213c40ce42a033a59629371781e6114356782739c4015153ac7612b180235f4696e18dac860b226148b5f975a0455a8e5412818cad98192d37cc0312eb18401e0230e661b30874c4c59a002632f96288a82e6d9357274099a82279769b5c20072b51207634044ef1e178a00d21a08acde008e1844c280309ce02b37bf8546007c06925f65ba05103a993d4b1a171081519adb5e7a41550a4e912168fd4d178300229104397014133abacf2d570094cc1071cdccada650859b3b75581ff4864ce5cc2672b84d8113baf0d6b92603096be6a2ec7ea631b58d2dc58c00011b883a1ac87270a020676a995b47809b29b27575b804ae3a1bd050f7a3ba84c636b3ce060074399c8873b09a90feb03984ceba3bd850f5a1b884ae5709b0226b5c931b6e17592d7674099e5d47774a382e9187360463f5318dac696e235f4b1803ce0703a9802371074359a8875d895c74370b65e8287bd1dd42673d21fcea65b68c81072bb4ced531b59e7030044204e86ca1cf2eaa1b884af4143866cf7a3b2042eabb3364cb40eace5100150fd4c696e235f4b1803ce071783395dacb6d19020676a98dac0088409fcd9439e5d42164ce5972573099641d75d296b29810a9fe7013019d2cb149b99b612f03dc6ec30d04ec13900bcf2ea8fd011f0d6b08e03526aaf8eabb8c0b894a48dd71b33e159d4c6d658c022f068ec2401154521cb87502894cc21291681c140196488171f028020d243f052097dbed60460592568233442056be0fc1516f9442f50a573c8b00e2f2504170c1962ea0e9d8baa15707671c5905e07986cca77f001bca244970a8441c0c0310a0ca65c49b7a9b82482809cdced26fafcd02202894ccab2a884a45a0705006592205c7c0a0083490fc14825f6fb5811816495a420570545be510573c8b00e2f8233dd00083379749c381508838180620e0106914163e2d0382c032b9902a521037da70155dcc12fb7da257e86419f4b27a003799cba38150882f0c412e499712b0386e092be407373801bcd355208e10105925624756bf0525206be48c5120001f45422025f6091da787a995c078e4125bcb4dee50033d74701c3a0123b4f0f532b80f1c824b7969bdcace6f884a41401b4e40171f2b8380a00aaee609201401a535691816495883490fc55ab6e4bb5c3ed12bf4320cfa593d044942e03a662a2d4129036006f2a14ca2381508838180615605119ac4b716808800d2672f974206f8041a45058f8b40e0b00cae640a9484005119ac4b71680899f2d5b079729e1d024124669b9c7a997c0a4e574003f1f4de5f2e950581c0c030ab10b2672cb92b984cb20ebae94b594c0854ff380980ce9658a4dc5e07b36d261a21381901a91354918171001517832c6003f530acea4355c6eb8008aa1cb84a5204ceee93caf51c17270311b0c25af9a8768a0b626a3,
  0x13f9cebd3619c906135a748e96009c499da7319cd6bb371dc8860040049e9a071b3c04eed12c95e4ef779f0293913000fc7a190084a081aa546e939b0ce4c259ad3a7226003b4fc3212dbc325a6f9818c200f011873040bdc365e6d2a936e3380495f2039b9da42212dc59e6a0e9717e8637b1c628d840ae0acd83a314afd4329d16060034188ba51174742f109c552e16c9dda8cb6ec04e228030adaf1b843de0ab581245f86d6f19db0435409cdae765001165d032a5c2d93bb5196dd809c4500615b5e37087bc156b0248bf0dade33b6086a84529dceca139b4b80f43bf548a64e06536e32fb20e0124cdb8e6e769089a32e5c078de975b93c7009070087a9c0993800da672e958a3300e8601c081c816475b115652a18c10572d694259e0094418c2483807d7a6760cb040055d0784a665b93cb40e070097e862c9e8224a1701c5a7f490612f1109939441a5ca79429b0027928561d8c0442f05454eb1108a182c8b7faa036a78b268329d53295042c038bd190615a26cd0967c15646007910165f6891d6c5d63a65c40095b68de481807054f1910c0f41492d30faef7709dda2593d7de350004e4fc2679490607c0a48e967b770024ced3f0943cbb97ae656d2112f83ecf352f4ce200288cca580715c860800894a80d1f86006d18f85cac00602d95a5a0a028470d6b08d1c176aaf922fc2529114756ccfa280a88844ba7052bf51afa004c658a243950421174b2ceee94705d230e6c08daf408f0be4278819c85406149b8bc0f308a1ab3c139cd1afa8ec24011143970222165b699b2632041681d33b5567283c04e002a3abadff4864ce5c02573099ca1131b58d2dc58c0001027435120873b098222269cbda31f5d079581c5b93d57185ccac1c024c1c17c1f089359e6a5e99d401a100153f0f1199524182c03982874ba04b67b0992c60aa2b90c100105904a40d6dcc0a2c4610818e5a5795c4a54068fc30741da86543194b420acd37b1c3a624ac4d8b34004c658a451174a870038bd0c2d24af83e0e012f4ce11268800aa00d08cd69f4d34044c19604ca23804b3e3cba3bb4dce3d4caa83872092b6327171a68329d532654a006d2b948a2370e860240e2a848dd7c37cc0820a87808813e06cb62c038bd06a60daa62e857b001b4a44e8c038a6038bcfa2d2da082a1a02215f21f3037848dd912b038ab8c205e8006d2b932300e2940e2d2d8bcfa1a022082a857c87cc0817a37848980cb76449b8cab038ab8f33844d1972e03cb74e8e012d373a75c83d4c801b4ba571cc74300e1dc12394e8f532b60f1c824b9971c5c6d0baa68329d8baa036a7418b80ebbbd0c4e0cf8f26630aa0e2b4ac232985806152c0b4b6c21006808c7992be461f30378de1d3125626c59a0ed42475b002632b82291446e2a060e81f5fcad7a675c07840055dcbc4a6c69089a2e65b93ce01207008e6e40893538195006937164fc3d4c1b49061828754a112e810992c00ce522893094370c444700fafe56bd33ae03c2002aee5e253608ca6d21105806cf8f054aad1732a83870092be34737227032b727a65e80e012002a1126ab644837c28034dc1226e2c9f87b6cbca60da48301a023050ea9,
  0x145220b80a1cb44dabb108ed432a18ca5a06f63cb6ac008797442ac2202ca00d24ad0a6c5840ad882083a318e3b1701c6281169252c18070092b1008935401a4fa6870091ea7c265182b3476a123ada543194b41271261cce5c32988850ca74581a5b5651c74aac33f09a703599d64010f5d974420d29b14a240620801001639681a3f0c00c2e9005910b00e2b9902a52100155f20129b04668690897c1f67cb57b2a5b0797250080081e4c4f06943106e97d28180e0112e812d9ec3e5d0992c6039609c4366149c498733970ca62214329d160696d59471d2ab0cfc269c0d667590043da0ba2e8e448df9936e42c6102a838c52cab4ac006e3095c174800c323f0a9481801100141647129b1f42969089fab167cb4900b5b0788aac04901732b119a0a00d5f07ca6c50b965f2885ea1588201601d8e3b178e4dec782b3476a123ada543194b414afd0d9858733970ca62214329d160696d59471d2ab0cfc269c0d66759609c4010f682e8ba301c94840050a00c476d0c8fc18010591df4297eac4900b22ab0124028034a6c50b9658820638edf2882b9e45807178e46287129a4dec782b3476a123ada543194b414afd0d9858733970ca62214329d160696d59471d2ab0cfc269c0d667590043d82ba2e9c598df99064b4a38e955867e134e06a0095c3d8e301db14a40d62080a2ac63968880b0c5e092b44ec5dbe60840ad501b0f0120e8c53a0c3a5c0041184ba521b8a8461d0c05e1a1cd364c307809e4691768d06408010006a95028ee6c339aa4a4a71778d40e391ba400138878d69b26183c04f23aebb69c009ac91dc924a4d06632044debc354900271251b1c47534198080137a78146a009c3bc0c35048e53a3d4cad83c72092e65c7173001a2ba370e8db2c5d1dd801f1daa57a672b9904005119ada02267c79a6e755070e41256c64e2e34d06532a55795c4a540c0a25f336dcc0dec794b403a5c4aa017e8618a113b175406d4e8352bf50ca74581800c32e9405e28972e03cd038a8ce4b75c8ed52bb963003ecf352f4ce2002894cc5a0715c860800834845454314b2ad2b08ca60b1f058072968184511d8489cda1125074b8593d25500bf430c508a80da9d06a57ea194e8b03054b0db984be660061974a02f0c0a02471731cd32d0388f012a32704804394e83c9e6f6384494bb963003ebd33afd0c00622dcba3a17885723298d626714860b12c1887d5a171b49c3e58314f0be56a1004ba50942b0ec6022548ca635899c52182c4b0621f5685c6d270f960c53c2f95a84ae431d02410011ca747a99069216c1e39049f8295ccb8e2e67cabd7768685d4880b23ab4a40d37b1e52d0089292a807da2462844ec5d501b53a0d4afd4329d160624ad2102b83a320acd004b8ba54280bc4418052a15a46ba9481a5563064b46f63c159a9d8baa036a741a95fa8653a2c0c006831cba5017a915a520691af05563064b4df30318401e0230e601b2f1bd8f0566874b831422762ea80da9d06a57ea194e8b03001b6c45d174a03a179e29722183b04f25493bc6a340401000374b01c793839c9de6f17800c6e3347002167f3a5766833910c26f4f92d31dc27769cde2f093bcc0138,
  0x13aaae306f7128e3b2dab17442f944415160087a713244180b42c080e83cc2c92fb38e412830ace29884ad0757a2402c8eb07d0a5fa485d07818015ccac16445f07cb00e609a4b666121d96f2d67089a67568c7c425256070280357841471d2e884aac33f09a70352b9e57a857ca220a8b37b8957180043d3899220c05a180b020eac838074bc0f1ca80c2cf940c6102b95ada0eb3235e4440551c765b562e884aac33f09a70350043e08cf4e1b8602410060eccf840acc00f83accbec8235e4e01211014e6e7129b0ba212ab0cfc269c0d4010f8234d386e18080307501854a4191f8800a0c0088cd60b23b40dcfa14bf56248059155809201401a5362b1040174830cdedd7c2082a857b204f8a5413e51025362be40009934d8c9d2a118602d3898a60320e29a5f336dcc0013261a913a30378edbf320c968010f638c076900b05986c4049015f205dcbc00fc6e34da051169b836a98ba95049c0c8b00e99710bcfa6e0920a027373b4844cf0eb463e9b8cab038ab90b6848dd98b1040c3621401a530bc1d9c71641781e61b329dfca38e955867e134e06a5d108347e252a31cb418098021ede572248838180b50a2c03af03e2f252fcd0105c306582202ae9d021350019ea2380e060240ea2c5807820ac5e8984ad1f4fb2402c100123ab4164100418a853220c01817851156a88054a0628b5fcad98a38ecb6ac55619f84d381a974420087b7870300c04c14898522d7e455a8e5412818cad98310837e46a38ecb6ac55619f84d381a974420087abc3010048e5403d4cca06272094acde6f099c5c69a0cadc9e997a03804800a8ed361126a0df0a00d370489f87b6cbc920c068089589874c530194bc209740a14fc1f2e84c96a38ecb6ad33aca7634d39037e460087abc6218084b9701e6808976b867b947297003496ca237840261e5bcb5769f67088780968b98769838048e6c93003cbe0c4502912fe5306d4b1537b8930195c94136f50800904151ca681e4c40bdd3c1a6d09143106e97d28180e01127120d985471d2e8853b1a69c81bf230992c3e5d429f92e8154a10012f87abc6210099ddd2795ea382e4e06236184b5f350ed1416c4d47117013574ff939d5a6b00e98820e39bace4a656d32980e9658a4dc676c1b5bc917e2d6051b8448616004597c180a44c2916bf22ad472a0940c6563b51c765b562ab0cfc269c0d4ba210043dbcc71806076e338049341939b2533153003d486f2fb45471d2ab0cfc269c0d4ba21004c6570f6f270dc18378041644068fcb00e0c00cae640a9484005129b04668690897c1f67cb57b2a5b0797250080081e4c4f06943104a06182874ba04b67b0992c603916859fab12402d271222ab01240970c8a00d98cd0a6c50b965471d99d64aac33f09a703523ad8012b87b418aba1c81c5e11004ae1ec5180b0721e5bcb5732b670897c1f699b182691201442520a00c476d0c8fc18010591df4297ca217a852b9e400fc682e85a160405838af2baae42adb906198da122662adf30290361e0229d06833e874b8a38e955867e134e06aa97fa281489b31801e5f6897442dd9886cc32e194c66933ac802570f628c05e1105454eb1108a182c00,
  0x1091cdce714c348443a04b3e5a394e801a0b7370f18005109a84668670897c1f69cbd832c0034178bb122f865319a4ccc6c41007808c39806cbcda52abcaec72d0025c991807032bd58920e0fc14c1d18fb448b80e2d42af03ebf340880a252a06006f9230547a085e145827a129fce92fab8cd1c031bc28590daaca8632d691801e5f644a54070090e0ec735185cac9b8cb065821351bdcace1134e5ed18f8021cbb56aa0b8305e0144668129997c1f2d0397a852b9e4580717a30b244831c0140124ab81a422a2ed832c109a99c2269cbda31f950c65ad2004ba50bb56aa0c2501802179155206d317253a0d067d1701c5a7f490612b134bc4660325133267356fcc98c206196028030c8fc180162b141641290342e56004ba56ad54150a030042ececba5c9cd46a90e86cc32e194c668c41030d8845561401a5320828020d1f86026c71d8c55255619f84c5d10ce06b33aca6e32d18f8e5340087ab53e085d0103a5c0f9805c076f0b45a1d440293b1745bfc2e564dc64ba21578408aac0d9865c3298cd1882061b10a00d299041401068fc30132ab0cfc269c0d58e3b99d64010f56aa4703004076e4998ab7cc0a40d87808a741a0cfa1d2e0b80e2d5c80174ad5417088300d02172cf3003e102b2f8320eb3450288c0b44bf892b15306df81682a2d4a820b959a31f002e95aa82e1105a085c8041644068fcb00e0c00cae640a9484005129b04668690897c1f67cb57b2a5b079767639a8d725008009828754a10b67b0992c2e564dc65a31f07930729a002b53e5c1882152fe5306d100a52c55160c4c064bc0f4eb90c2c9002a134732e28e1e920c278349589a849b3019040052f9983c9ec2102d846c56282c82c72d1481a180194480151ea8e3b33ac955867e134e06a132596cf69740b050e172b0021ead188252a2062b158e5a290343003289002a3d04059767639b2587331ca68c00f970c93c1a2fb3a6262509360c2b0e010200282a2c365b07925471d99d64ba212ab0cfc269c0d4264b0f975fa8a84a342e5668c7c010f568c45a92091bdca714c338443a04b4e5e3d4f801a0bb390e0ec9838048757a37b95741667089fab1699c4900b23ace0c2b84b3cc00f2f831140a44bf94c1b54c5ce6e44e0760a8b52a0858071797038040d9848aac970c8a00d98cd0a6c5620818658048f4280368c7d37190b959581c559d83e606f04d8e3b51c7667592e8855e102ab0cfc269c0d4010f1806026194c874010f4e268883016858101d0ca6dea9d37a082ac21029504813e314b22c03858062f3aa6630152acceb2c71da15f2de098021eab18060ec0f2fb44c270950c492b194ad5f829223edf246045cd76b81c9d60e8c7da257e862c9e8224a51c765b562e884aac33f09a70350043d562f0c1d6e6bb97825f6d21111564d1734105670094259e73649801e5f68ca86329501bd2f2dab1744255619f84d381ab3e3c593d2fd0cfb44c1d180087aac722f0c1d46329504ad983809a8e3b2dab155867e134e06a0087b7860180984032570043d5e1073b4844720933c3a71641781e39501859f2818c20572b5b41d66460592562fc14b463efb23ab0380a00abcae252a0347e18,
  0x13003c981e0227834a741a0cfa1d2e06cc2a3888b80f2e192586c2d0b4cc750baa175a12818cb52731ac4aeaaa18e3463e0086ae95a300b0ca666397c483c39490612f11510693e4c0724d2a801701c5a9230b487aa250c726358004b61aba568c1263297986663a0d012171b0f9813c1a6f5c9464e4cb88240237329a31f98d607aa2089283a5c419f45c0716a49431c004b61aba568c01c937f2983688052a62e8b06270325e07a65c45d639b994a54103c929b8cb463e3d51185a40096ae95aa016a49fc8805298368b062a62e9c0c9781e99711758e6e65295040f248b00e2f1c985a43d514b06c978a07cc69b8cb463ea18e002670d852e95a301d29d16062e03cbec838048de971c024769e43bf5701e52298e6e45b93d38190700932a5099395f2351069bc244fc3db65e4906034044aa003a5c0892937196ec8800ba56a812c601e0c05e1e1c879729e5b93c7409070087a9c09939441a4fc3d24184aa00224a1ca805c07940c45a1650c725755004b21b0a5d2b52c301b4d26032620825e6161b1034b928035521d2985c12fb22ad472a083a31f689940c45c07958d81a3f168583013638ecba2199d665b560043e14ba56950601d7d8217645594be66516241056c21041d18fb44b1c762e038c45ca97fa281489b34259e55619801e7e13314725d10ce06b0e16436aa5f68b463e0095c2974ad160d8825206828465162054b0c21031e64de1236cbc1a02074c530194be24b727a48300e01256201126a80349f5d0252ac143a5d025b3d87cba1325b7644a38ecceb255619f84d381a8021ec4568c45c194caf53a6f978b83a622ab0d8420980d8fc260c04d8e3b9c0d6675951c761c2c62b521b552fb46543194858623a52a093719004b214ba568b42c194cb893b1737049501b39b9d4efe69089100a67ba1160c38b20bc162eb4072a04dc65a31f52a08012c94c2974ad16858c0de1207808db98074c4c2104c06cc72d06006151e8202cfd58920164756949a6c56a05cacd18fb76441b2d8c474455a8025929852e95a5e1685a9924183b84f2348bb468320400800374b01c793839c9de6f1781f8287d611481a555712016455aca0627b19caeaa3547814704758144810c163e852080b43d24fd4505cacd18fbe510009642974ad188b4754c920c1dc2791a45da341902004001ba580e3c9c1ce4ef378bc0fc143d8ccfac22934e503195d546a8f028e2182c87d66643297ccd842062b500130964298cba56978602d1b53248307709e4f5f78d42703391bc5daee00434f63319cde9f354a3b84e32043c69a3749c9861251b014703547bb5dd2378802710d3d8cc00031d01c6d3419bc04f37af3be98009c495d8041b0b21e3986d56543194b4ca6c568c7c012c8531574ad2f0c05ad406944805557021724805aa5fe4759a28150615a26cd09679801e5d681156a1b2dc15160094ae95a5e290c05ad3b31801e8805175a12818caeab0c1642e365f642783470094b544a34e1cd323c652ed7ca188250310faca5e28bd42a4cfe0f24cc8642c03cc4c42f2e0717a6f71094a80097341328a18065961a4fa69464e1c02424021da7822505c0796ec00034174a0370f01cca,
  0x123ac08aac7d0a4a00d7e920aa420600492b405912102b2c0d20a8b7ca205807178e20ece52c54bc0f4c064c2c94ec5ce4c0542f0ba3c95d561e359c898a6c23e050fe003d8cd37191ea7d832c109a99c2269cbd741618821a31f004355a081e02c8eb022ab1f42928035fa482a908180105910b0347ca205807178e092b752bf658314329d160694b42575529b08f8143f800f63368c7d741618820010d56974103c0206cbc1f31b6849321937df32f892102a920c205e89788a6032a20d2762e9f262a0360e0129d06954020cfa1d2e04494a18e4c6b09b8cb76441328ae82c31040021aad520bc7066122f8b40e5ea14ae79003417658168d158501391016495b91d672c18c185729684159a5c1a024110946bf5152baa94d847c0a1fc007b198021aad1882138a20d0f1809f549cd46a18e4aeaa9b8cb463ea9423050e2118024105b3d85cac0086ab4b8311a0041644068fcb00e0c00cae640a948005a10858103000834840b579501a007e148a0460409c1647581255cfa149501a4569be48c51200547b2baa94d847c0a1fc007b19bf5140086ab462090453248307709e4691768d06408010006e96038f2707393bcde2f0028e06a8f00434fe0007975a6616917d9d2c18c1857295ac1565094680254ad228c428d34a821740087ab53e314acd26032620ba675997c4a1c2c490621b1c4ac412e818588c00ad508c5a83196b4a52a03003c70092fb20769838048de94004a9a0c0391707820601c252a03003c70092fb20769838048de941ea71441a50c72182c878d672263fb0c92ae0042a0cd060278e45c2a881721f5f9a17b2a110156c1e129b1729e6908976761d0259ee51ca5c00d0601c8de3c10251285d66984e10415c1d66465782802495703484540694d8ac41030cb0091e85046c75c945827a129fce92fabca6a8334700c6edd9107cbafd454251a0085ab462230d28d38a1268f01210010e53a0f27ad8460b5791d6c3b50ca8632d69181285d6004c965b3db050efd4527e3729aa145827a129fce8031b8cd1c0085ab4621411869424d51a7020021e3001e4f5b08c16af23ace0c2b82b34dec768c7c264b2d9ed82877ea2a128d4fc6ca2c13d094fe74018dc668e0042d5a5d18851800b22abc92ae7c0a4a80d7d91ca641003f0a04605abc52fb23be55e0a1191016b7601256e3d513463e5b3db050efd451bd8e4759c18570566c251a0096ab4ba310a34c081d3106cbd301936849339ab7e6400973718e1e5c990ac0e10014b244119a014015f07c1246069097b2a7c0a4a80d5b079f6b029ab44a6c5ca788c0b6908874095d9d892b71ea888ab267b947297960c6082b3704a56d183b38e2c839a8cbc0f4dc65a31f2d9ed528460a1dfa8a84a36535428b04f4253f9d0063719a38010b56980b8314a599100a3003cbacd825d4323f4ec5d16ff0600550bb048e98ac505904a40d0b959a31f23ad8bed1004ba5728569b8a850180bd260f2e8a0c2706108092b163969f8290c00df2460a8f5f68983a30012862178a02f0b024741d2ab0c62953f09810ba9c0d61c2c85c6c010c5d2b53e3607986cc5f6422014700922dfe734caa0363c652962a6f71262e4df,
  0x191a7634192b9fce92fabca6a8334700c6eae54c283a315d8ed229f1b43410dd9126e32172b044941d2e00174ad178da3aa20d43858a16a42c470d040015a9e18aec329d8ba65c4a85d9b92609234a862f814cb56efd589555c4854945827a129fce92fabca6a8334700c6f0a0ebed129b8c80174ae568c05ea9514b1a63c54c1d1929aa1752c51609e84a334700c6e7f3a4283a005d2b95a48180bd52c33f098a81d9c0d61c2c86820010a5d2b4601d689781f2a18984e000964a20c5c2434e693019310e73331cbeae1e02428581b2f43eacda3bcb06272094ada271641781e61384a5406f4b8e0121d2e41d189b8c8ed229f1b4341011251752c005d2b95a50240f0602f54979b4a50d01130190f98d3b17990c9501b98cd25f5752bf58820850b10ca7618a18ea48788516060e9714e834dc65a31f8682000ae56974a03017a58040f2784c9cb60f28834b94f28536005d278761048ac8880b825e08ead29034aac66f9818c200f01032bd61cc0365e4c065b4774eb90e41237a5c7009004b988ba57268e050240f074300e1cd363a04a8034394ba8e226e09258727372270321f300f5449952b78492c188c446dd9126e332b689c590ac0e1781eaf47984e129aa27e370a1643c6b39131fd864957034845406974505162308410dac3166930194cce707464bce41d2e001b4c65d2a8a42f1ca9d16062e03cbe3943bf548a639b9138194ca9462234dc65581c57a3cc27024ab81a422a034a2c13d094fe7494d50668e018de142c869cd3f0f490621f594bc503e630e9712a8083a3001336d31974aa290bce69b500e474091ea887297960c4dc1295b44e2c8004a174ad4b1c8c05f180bc3c39369bd2ed0110e012cf350ec5e20028c4f625331681c3d5115c872c18820032b6888ca60b1f1781e160197450152c30840c598b7048df91b4e40192b964f4954000250da632e95e9e301405e0c47838ae432d9981001120141a421194c163e109a8a80d0b00d9c1628b102a5868cb984205c0798b315b93db82407009bf230c95c264e57071441a56821431c08928b27a00435b4c65d2a93c52179cc570566c251a5c078c07061691256e5f644b06270094a5406f4b8e0123b4f2e03cb727838043d4e04c9ca20d27e1e920c25e2932194bce4c71e36e42aa0e2be407373b4844a18e4aeab31ac14d847c0a1fc007b19ab4101125074b8954041d18bb0b0021ad0670bc2c246ecc5be60620803c0461ccc3661004bdb4c60e1c83cb727ae53c0e010e870132704494006d33974ac51920602f1c100a00d045ccaac60c968b27a5fa1800c75d2aca42f1e28250701c024c0721ea70224a0e9720e8c003699cba5628c903a180bc700e2b90cb666040044805069084653058f8a80d0b00ca2c40a961842062cc5b8246d978340463cd43e63990ca5f1249061bf230c95d2f1157071441a55c7842674f9319c225e07c1c0269cbd832c09945431c98d60a6c23e050fe003d8cd5a08089283a5c2c9e92a805fa18010d682ec5e1653a2c0c5c601cdc89c0ca662a877ea90702e038b50abc5f094a818018547a081e084d4ce1134e5ec1960f53eba0b0c410d18fa6e32172b4aeaa0086ab4100b,
  0x15d245a0160c00c740967c782a551ea71541c510695a0850c72182c4fc3e17541ca812418941c21f594bc5092ae990c8a80d98cd0a6c50b9665e6162080340463cc83e606f3655ed84cc55481b54bfd14d53003c224a0e9712a8053a0d7e8683a3000c22f170a02f6c089a72f68b9975733835c12fb879d4aac60c9698c2062cc5b8246dc859f1e550715b722c9e9067d5fa19f68922aca082b84b3e0e8c57b6000de61260c25017b6570a388ae9be960c084a49389050072e6a05cb2c41031d8c546bb3dca394b9b8247171a68330f0837e46d39027634192b844941d2e25500bf431cd9200612bd3061280bdb03194d5256a1850b07409868007a9f3eb097504290365ad222aca082b84b3e0e8c1ca5d9ee537048e6c900439bc7030950a02f0c35d5a46b41481a556331840c3144159a112500188bb2e940602f0c35840c31431d485c6aa2dfea80da962a980cb45cc9b71a9d060062270e25e280bd496644028c00f00228bc5c6a8103e630d97a64326d09263346ecc4012e6f31438d4b3220146007975a12818caeaa8b7fc3058a80dc2d1ea7418b80e2d662962a980ca6dc65f644b54470740f0129d8d43c2021352fe56b80f2de5a0067ae95e3a1c0c1982b84b3e0eb33003c8c0b2eb408ab5940c65755860b2171b4f06942cc24ac5f82961961f6470a00c156d0b94c4405129a5801f82a2df2885ea15267f2b9e4325787841469c96a8800be579787a301688198c663080a8cc62cd25431980ca5f5794d526714850b12c1886c712b100c95dbf2387841469c96a8800c257a85243d1833256be0fae03cc134ade5a2402b384421bbb44da6f154a8632d510f0123954b6e60c21031d8c54198ec5e9589874c530194cd2623b692428bd42a04f8573c86cb651608b00e7a128bd1e7f3a4beaf29aa27e36334700c6f0a1643400c5629f5840b20864aed39037e470f0800174af298c0661f609a57f2b12015701e10ddda26d5ba74de970c95dbf23002f174af400e8722254a5c7009375e07aa2960c656334ec688ead94d520a8b1d8bd2b13980ca66930d96d8ac56fc8e5f5711db416410c95d3f1b2b9e4580717a3e142c86800fac28784000ba57950a63019891b7306e97d84200e0118f350f98c01336f3103493048e52e3d4e1baf0a2660ed42192ba7634df9180257045d2bca846180cd2e38049baf03d4e41516a2660ed422c03ca8622f47ca6a90a16434007d6111d5a5206cb56e5557064ae9d8d37e470f0800174af2812460140a1fc007b198021a7c003fd140a5458d13663003cbed12eb348ead950c6082b290365ab784ad0aaae2423ca2c13d094fe7494d50668e018de0e8c0c95dbf230042d74af180bd1ea29634c78092eb1c72973724caa8f309c20e8c94d5076914fc6c224a28b04f42519a3806373f9d0010b5d2bc903017a3c65319a4ccc6c41007808c39806cbcda47b1d8c0d21074b89f8dca6a92fab945827a128cd1c031b9fce80085ae95e602a8bd1eb22202e097823ab4a40d0c95d3b1a6fc8c00ba579b8a850240e860930591564495bc12f12c1891d5b2b499481a556331840c59a4c0653331878081b2f1bdc4c32c14582da122603214019e84adf,
  0x12d0392a802c9e8010d62288ac5217828ea3955c79b65e67058349363cd5a32e62b5264325c07a635897c496e4f860b124180700a168f4aa003a5c089285c07169d52f1109939bf2387840a633002e95ea3180e5fea8b1a29aa6007975a12818cb56e480597d9c4759c1a0e45561401a556331840c399cb8653349b14b2160185512714c0e812394ead83d3189ae4a0940c04004933f86cb60f24864ae9d8d37e46531984c9c9788cacea3d4e00174af518c05a7544884a4091e864ae9d8d34e40df9194c672b3a8f5380f2495cf2f94400174af518c05a15449241cca1601da26d17a3cde97850b0700986d5476a1878414214004ad74af1e0c0ea2a950c4dc6d96a89a0221e0259e751caa446530b00db7300a961842062cd03a6263b1a60b824850a80d5ea15267f409f0a2c11601cf42517a3cfe7494d50668e018de142c86c70769b0c95da72087840a633002e95ea118052672e19308413349b1d8cc52c9501a160194480151e820faf94415cf21b2d8b00e2f434c6b12baaaf9bf0c1633ceb0b8d8e5349e0d064aed39037e470f0814c66005d2bd44a018080fa3297d5e6714850b12c1886c712b10004c21ca1492e1fea8b1a29aa6007975a12818cb56e5f6712017068391d6045563e8525006bf4905521030020b221601c5b330900a23359c530d0110e812cf968e53ab60f2e4a010010f538132700254f86f34974a34e158a430100601c0844b5516bf2eb42503196adcbece2402e0d0723ac08aac7d0a4a00d7e920aa420600416442c038b66612014e2e6119ada022679d4729a4f06832574ec69a7206fc8c012a7c2e95ea250158a43010020fa981d330e0e80033d74af1c0c0ea981d330e0e86737d76b81ca693c1a50c71471118976182c4b0603c0485d5d27120d98442529735028036fc8da7200c95d5c2e878457e864aa003a5c089282e5900315542f170653b174cbd150bc40054ba9642be4a2c16f350f4251888cfe7497d5c668e018de142c5d0da1a084dc65581c0e971067d8784400c5572a85e2e1b2ed70ac0e0e540ab90ca062da124ac22df300c4ba1e0206cc32e194c668dd98b105caf084ceb32dab28e3a1125074b800878bc221c568b956751804c32e004919f0297eac48eb62434e543194b79f68983a325b562e8855e100043d882f17310a0af610801401639681a3f003f188460c821c00d28b10a641610801401639681a3f0c5cd541c568d812fb5dae08ab51ca80224a2c9e97e867da25471d57840aac33f09a7035004a61ec417b78020b20825f6520695586455a9f84d2818ce06b2dab439b8cf8f2a838ad1b2edb2252a0347ebf433ed132b68cbcc21a0207cc01d2e265e8800aa15f2833e801beae2f970a02f0cb75443c04cb0623b48ca6a89f8dc28590d6da8c9c12010e53a0f27ad83cb997341b41125255012b688025d0e672e8be2f6e0612f1449c3e64324f06a635850c70012e86a8928db510f0132c188ed22394bca6a89f8d9b8250a161cdcf0d0b3484411251c5912b688021cd0672e8be2f6d4653419560713ae455c78e4c067089a26b1101442675e07da72f60cb07a9f004a97cbb57260b8246c99d781f10015832c119ac4a54,
  0x112cbeae192ba7634df9180216af3abd130194005536e341be0e08f6e090c00f6d978bed10d1d65431290365ab72aab890bf83b313b1a69c81bf2394d50a2c13d09662a70992d0a7e181f4010b579717e3d0a00c10270b964a6756224c365e6d091baf84105502f44c06536e33823cc00f2fb388eb30c95d3b1a69c81bf2328b04f425990ca62a797d5c264b429f9fa8a181f4010b83abcb8cc0522c18897f1781ea654984e129aa145827a128c0fa0085c195e5c242fda81d2e310fa2e03b7e462d19cbeae0085abc607d1b88460592205c7cc59882802dc120248c0d2136deef8149501a800abed605356a0dea4605a683245592662b0415a90370946bf514a942214fc5b3d864ae9d8d37e4600832bd4c50240c552030b8f82a58050058420049198ec606909f0292a035f6b029ab48c0b24adc8ab2960c6082b95b460ece2f03cc28f2ea390efd5206d4f1638b8d34194cbd1001541be1b8246d978340484a35fa8a54a110a7e0f974264b181f58b340e98832574ec69a7206fc8e535428b04f425004c616af53a847489950c4dc1296b48e6c94fc6e53540042da470308491ea74581800862ea38040f278449ab60f28034b9972ed3ea34e340443c04b3dca394b801a49e378e824896b9801e715217da32a18cb56e48059156504b411d5a52069546e2133af03e5d6b2fd0c593d04494c1960b80eba0a064ae9d8d37e470f080b46729aa145827a1280216c4578c0fa0e2d998ae431201410011194c163e0b00c2a58610818ec60690800c42c15440181b94424025d050224d18975401a4fc6d4711850b12c180f0121b584ac4c3a62980cd267f0d96c1e498784000af168cc40c76330e665406cb864533a944813349b14b216018547a080082c6e0d19864ae1b2db7e4600982bc5a330a2ec68313db44d65a07088725922064ae573c8015e2d058dcecd1732eae070091cd465d680e5412818caeab0c164b56f0b12920167b60915586f711401a980c94cea9b7acc4c4820a87008a942214fc1f2e8c06647583e852fd2415484192ba7634df91c3c201b2da04f8f9440015e2d068cc329b8b265c4a60d9b824a97f9cd92714c229aa60078e8125d680e5412818caeab0c1642c4a5f67418572d5bc256848059ed8245561401a533acc626940c25e22a2198f53eba0a276350f0806cb6933fa950505459548447583e852fd243e51000578c05a0d19894fe7419a3806370042cf425abcb8650a164cd270d003158a7d6137e470f0800260af29868eac23e000a40d860b0a2ac85c6c880b4f068923387841424d085a1741482a2caa420c95c8eb07d0a5fa487ca2000af510c05a0d198144a6610948b40e0a00cb2440b8f800561106016396aa2d7e5d6817d9d2818c18572d5bc2568192bb7e470545cad423a048e5349e0d2849a100103c9213288f53eba0a0015ea22a124602d19b5516bf2eb42503196adc900b2fb388eb38341c8aac28034aac6630818733970ca66930d96c5807179d6635895d54e2e662964163e860b1a0220b00e171b1ca699e6a2b9902a524f068407d518e54214298cc32574ec69a7206fc8e1e10002e95e300a034aac6289018c20040058733069165cdb,
  0x11f05806193eb1e64de1237428152ab3e3cdb90a8d38bb4fcb544af08001566f2e0f458200a0818b3461b126032280ce6759870b2167597c49241886c712b10500693e4c0700822505c07814015bca812435e07cac0e7ea2982874ba04b67b0992c602a689ad7e682c9944405129501a3f51a71769f96a8800ce631707a2c10064faaf23ad8a2c1950c4f42594d50012c85bf016750b9481a45591555d04159458248384259e7a12ca6a86007c28585f6d4342d0f08c1d182e03801a0ce5d170602c060a9c0475b02474fd58ca8625162120e129aa308406007c2858c72d17db50d0b06006d13585ca62202896e30f08c1d18bf430b80e312584828c598854aacf8f2ed3f2d51001baab379707a2c10051c0fd588247448150b80e312b97da2475b4a86329aa428590f1994588c21031cb40d1f86006593285ca62202894d8d244c36383b4da80349f0a054aadb90a8d392d51074bec598801baab378f45820090508608701581cfd4516cf600621608c310c95c02092182c8256071481a5b3d9558630039f84c2f08ce06a0087960a02c060cc52fb583e48c46058200249570348454069156a53614a0620b1f1f0012baa945881601c3058c210064a90facb1e6a2402cc86423344c6272f30af83e940c06808bd953f514c143a5d021f2ead83c3003ae4a02f25040050b8da4e1e0f262ed3f2d51074bec598801ba9f1e8b040140905065339acbcc2c61006808c598874bedc1236dee801987cba300a30d88503ecc6b10c1642ceb0f0837e46005784004112803c98b80f27834bb4fa8d383c19ade5a21b7b3adc7351a60329b7aa082a192ba7634df91a8638ad04430590b3ac3c201325a14fca9420c0285d538015e801982c92b723ace5831830ae52d082b365755860b21675878408aac281f6128d1805000af2ea9dccd0601c0247351caeab0c1642ceb0f082a508c1438c0286f71260329d8d0015e9a2e0f040331031e6ac56a4c8652f89248309788a88349f26038049540074b8112504ca22e03ae828df918b466a18e4c6b10c1642ceb0f0830d88503e8015e300a19d781f100dd7e862c9e9832c1701d7414189f58b316e091b6a72a03432576fc8c5a3329b08f800860b216758784000af281f432997a26e2c800aa9952853f2763449571501a53611f0010c1642ceb0f0841cfa837c37048db53b7e460057940627d2804004b80f03c98bb4fa79723c602de5ad17333adc70091bdc47351a60329b8b29952c143aa5081325884a43003850062f1705cb2c41030e60ab90864ae9d8d0b4672baaab410495731d8c540694d847c00430590b3ac3c21073e9754e006dabca0a790b6848aa1737662c46b0b80eba0a0c51b0815c159a192bb7e462d19c1cfa0057974a0a77a2002a980ca0df09b8b37048a60db6e60a57eb08408647314b25c078580661690547b2c188204f295abf514a942214fc44058c00e5f6711d662f46064ae9d8d37e462d19caeaa495731d8c540694d847c00430590b3ac3c200083abca07d1e85006081385cb2533ab11261b2f36848dd7c2082a817a260329b8b298364759a95fb0615a191d05669717f0946bf514a942214fc303ecc8653153945827a,
  0x1100b4bedc4807008c39986cc32e5fb14b20b1f05806d336064a87171854aaaa0e2b632af0800210fc4da58b83c1287824cc07985a45f674b0630615ca56b05591101647583e852f92302002495703484540694d847c00145890c16308410facb1e6b32194c6272b50a50303a04a4e1e394d2797f0b368025d087e3498896381707812052fc1e616917d9d2c18c1857295ac1564445fcad730b368025d087e349889e381707812052fc52fb583e48c460582002495703484540694588c21031e6a53614c8647c004c6b10c1643e3aa20d285363a048e5412818cb55200974aa14fc62278883c052fd9272091801e6f4497da23b5080256d24f1c0b8125c834a2c42a9098420060058f350491a64327c0a663587dac0a6ad860b08c0b87d5892b7004ba5b0a7e310880a54804124606909f0292a035f6b029ab48c0b24adc8ab2960c6082b95b460ece2f03ca2c130a3cf42594d50010b843f1a4702e048146d5bcb0624805cada245591781f04b41851e475684ca25206aeae2551bafd0c593d044942e038b45ed01134cd82402b14b2232985806195c945827a12cbeaf29aa27e370a1643c5b0d549c5c6837a854aacf8f2a838ad8c8f4fcaf08001365c180805a0209944224d5d1b5401a37a5d47111c0252c181d8bd2b13980ca66936fbe50815499fd027c2b9e4365b07924012e68b113c821e0c05a22178ca631399a4d281862cc52f116e091441a6fbe5429b420547409499fd027c0d96c7297160a8dc125dcbce6e769089a26b110144a54068fce2e341bd59f1e6dc85541c56c647a7e4fc6e5f57850b21e2d86aa55e100026cb83010065722d22ad47297940c4dc1295b44e6e744028bcd56908916ff6fbe5a26b5406d0815110154a82409f04a541601c3013178465b5638b8d06f553c599f1e550715b1957840010f4d97060201686127124bc465c325106a67354f9318c200700986c409944a00d5d5c4aa375fa192a802c9e8224a1701c5aa7120158a591194c2c030caa4a6c23e002635850c702a5567c79541c56c655e1000435365c180815272970c83a5f63b1a66936e090a80d6fbe4a2ac4205488a7409f0365b41bd5b721550715b1998d60a6c23e0018a5957840010d4d9705a17538ca6693979c98b310e97db8246fbe50815409f0365b160a976d9689ad7e68110158e5a129501a3f41bd5331867c79b721550715b1995d56635857840010d4d97060200caa490fc1483002fb580248046059401a495a1558d0815b18e507674b8641d2f979ab3349b70488b7fb7df2a80da102b0545be510a541204f81b2da0deaa78b36e42aa0e2b63331ac14d847c0002c7cc52cabc200086a6cb8441685d4f072ab18325a631ca5c3298d62182c878b6175422ad6503199a4e56d183b398b310e97d100a2f355b82445bfdbef94ebd8627e5406d081552a09027c0d96c58141ca5cdc1296a89769f39a64e2e341bd54f166dc85541c56c655e100026cb83d101f852fb583e48c46058200249570348454069156a53614a0627c004aeab0c1643eb332194c626940c42e369387a7834a126840040f27bf514974084c96b60f0c00eb9958bd0cbeb8cbe6651620900ac24808ca60b,
  0x14516cf6303885d20dd2f8705b0babb0e669b142bc2000978805a1e5bca976765e07da26b5f9a044051295030030a955725055070200256a54729a079313c1a51c761c2c86aa0e6a385d5c2e906e97c382d4d8a187330992d528460a1d43104a0612e81181c5271257840012f2e080987d169e478c02b039a26b2c9944405639684a540c00d9f1e0a955541c5682257550ba41ba5f0e0b587332d9ed828739a8d362854a10607157840012f8697040a8371401afd589555c48059156a4759ca0630615cb5a50967980145d064aeaaa15c430590f3034844bb1a225fc5362b44d65932a9836c4100880aa98bb1cb4252a270321801b3e3c998c054aaaa0e2b43b0545af50aa54103c922c03a4e250bab8bcb9313105d20dd2f8705a9b1430e66af080025e30101c5452c188f19529681bd8e009534174a02e838180c2f03d140a00220c05c050ae12cf83accc00f231c4be0c2ab0d140a3f098ba219c0d6675982a2d12fe5306d531752a08010f69b193a3016980a818098917d0e162e83b0d043463e00852f15a300eaf97a851295058070c04c5e11870b1741d86821a31f5607157216d0b4625d0f010366185d5d5e10004bd341c16a5c70ab37049471122ab0e2e64b060a00d680594e834aa00a6c21701d9f1e3e0005a8255072182c52299531739b915b22878ecaac60c96938196e0918c724ca95271285d5c625d6f9803c040d9855e10004bdb49a0e0b53ab60f0e20e455637e64bb28941aec639049a92e143f490552103002095407599074a314b20b1f05806192a0900ab99708cd6314234044a80db4dce9d720f532a57e9c824864743c4329681bd8e5c16b6e42cf8f054aaaa0e2b632a78b20dea7171abc20004d8805158860b2603285aa25ed79998c3c040d96c5807179e8b00e2b90ca24094b421e212d9984805119ada02269b9ce41237b1ce2e367c783acc18a11501b52bf50c8e2e0b54f166dc85541c56c6506f557840009b10025500d29ab4aac6231f98c72004be510e6d14038d70d28e229f26258300e012550011250b80e2d443e052a18e3ed610c16118fd0baba4e252e144a5a10f108759831422a036a57ea191c5c16a9e2cdb90aa838ad8ca0deaaf08001f89b10049a82885aa0163e629642c030c9504805119ada02269b9ce41237b1ce2e367c782a550eb3062845406d4afd43238b82d53c59b721550715b1941bd55e10004b9f89b100a02a857ca04f8de120b00edd2f8bcb8006d208601d660dca8a82c9e85c0728b045a2f3d0953f1b41bd47a9918a11501b52bf50c8e53c58163e629642c030c9504805119ada02269b9ce41237b1cb82d38b8d9f1e0a955541c56c655e10004ba169b102a00e2f140b4b6c21006808515631e6a1f319115332194b06331ac4aeab0c164a5a10f108025d0a7e310ba300e028502c86d62171b980c93c2f979f83a5f99a4db8246fbe50815409f0365b1601c8eb317a30466b004a21d076d34588821e0c128ac2202ca00d24adca6c2960c4f80095d54aac6860b18c7285d5c012f94439b4460e1f9286e091cdced211344d62202895990946bf514c143a5d021f2e84c9630168f4fc7171b3e3caa0e2b632af08001365c,
  0x1248025cc2602d93c5016888300847bfd50bc45355741e2fb39732b830ad7c1f82a2d7a851601c5e762e89d82695bcb46223850b21e4c0c9521a0856071571e67089a214699b15e10004204a203b02c92b723ab6583122ac8a40d95b46082b2a8dcbcd8628ba0e8c2c9e8ba276196028030b95a535428b04f425850b21e4c0c9521a0856071571e67089a214699b15e10004205e25101d9769f5d0c026091e85006172b0021ead0c13016455a91d672818c18572d694259e6005225fca60dc1516a5410b00e2f3d1606e49571501a516230840c79a94d8532191f00131ac4aeab0c1643c26310a42c98a98bb14b29c0c85806998c054aaaa0e2b63e9b144bc5a5d13864a8af08001a225100515c48059501a455a94d8528189f0012baac30590faccc864516211d61313130840fa1487008c7993e5101b2db7ae02c0a4b544bb4f8f17f0946bf514974087cba1325cbc5a5d13b4cd80b1f314b21601854aa192a2a62e6e091cdc89c0ca6630aa0e2b63e9b141c5cd0b262bc2000688c44a200a1b6128d7ea28264b18130ba27699b0e2e6058f82c030a955541c56c7c325457840010b68894404c270491ea20d18014a15c225fd3131298361c5329504933f8b00e2f432fae2bb261744ed3361c5cccf8f36e42a98ba7032998c2a838ad8fa6c509f8dc3c6b39131fce8af0800216d118094404c591101704b411d5a52069546e593d044942e038b504a40d9256ea77f4b06288054ad72614784ca25d13b4cd87173314b21601854aa192a2a62e9c0ca6630aa0e2b63e9b1427e3729aa145827a12abc200085b4576301288098194cc613ae455070e41256c7ce2e6680899e76699b182690c950480511932142c8689e1e2137b1d3628978b55e100017440270c256269788cc064a20d4ce6aa126b184010013158a13289481aba0f15484b99583002be0f82c72bd42a4cfe573c83c92c32c0247a2c03850062f4b0c446172b2b038b796aae3c9f8d945827a12abc20009742d9ec02e88830760694c82551b82ada193b31669305c280e2bb1a24cfe573c83c922c038bd2c3111ab038ab26344d65932a6c506f63c159aa57ea191c9f8d945827a12c28590d13c3c42af08000ba2310130dec210270329965b1cb52f16a2c0cc59a4c171338a258309588280e2bb1a164ca0f24b44d6933f8b00e2f4b0c446ac0e2ac989f8da95fa86474159a6f63a6c5051609e84b0a164344f0f10abc20002e88c40193b27078ca5106800d05d2813c6e071c5383c6528834a15c4c4c4933f83c921c530b00e31260bd06a60daee5ea98b8347ed211270321801b6e42cf8f26630152a85ca65932b44d6008741156a44f268dc50119315e0a0091d660921c185656074251afd4516cf60082160a031061315844059404e47598248706159581d0946bf5145b3d8c00e2d24964ca0e060880abb97894d8d2110bd06d1732983670092a62e737227032cf8f26630495b94d84aa0e4b0627c002b4112baaa86389b141bd8f0566ca5a0a57ea191caf080021a5d1009c1c593295c8622028204e252a14558180191016152a9256e53612a8392c189f000ad044aeaa4759c30590615c3c4329684159a5c264251afd,
  0x1609e84a3b5097da32a18ca6a8cf142bc20009642d88970e0b964440b9481b04159555c0d22c259e48699681c6007c1d18593d1751c2e03a1dfa2d41145827a1297da32a18ca6a8570a002590b528c05a821601d486f178d9381961081772f4caf58e5a69088300368c7d37190b958628199c519e280a820012e622b52e1c151a840050033c50671001400bd1399040050015c2852100140015040dd8b342a03660b828b0540143d0965a2785075581c2990556558784c156d0a00c3228189ecb40e5ea15267f2b9e458082c9942e53110155e10000800a6f4e06584204caf6671462cd03a624b06260b84ac4140149689e1e359c898fe7485075581c558a98e5a4d8a25e2d499fd4a825ea14627b2d038ae7916020b265110155e1000080322839b16681d311c591305c0ed365e07a812461691256e3d5126c512f169744e933faec68d135945827a12c3c6b39131fce90a0eaf50a313d9681c573c8b01059328880aaf080025aad1009c1a5361144dcfd589555c48059156b28189f0012baac30590b0a11d670615cb5a5096798014897f285713131374bea60dc3cc01c532a62ed21127032db90b3e3c998c26c505d13b44d6933fa950505458c4f65a0715cf22c04164ca22028018cab100a8123b508f538394bca862a20d1b8e329aa27e360f24aec682c04344d659328880a009642d40200a34a5875850b0c00f050061b552fb44124395300ac0e7ea2982872d9ec602a5dcbce6e41e9f5a4224e0659f1e4cc61541c568221f59990ca6334620518e5a068fc303d4d8a25e2d2e89cb265689ac440557840002c1002074db909255caa171501a2e039458231119e84b0a164341053628021cc5569705819040b2163a86821581c5593092ae2a034a614878cdb73028b1184202e89cb265110141a3f63968303d5784000c41608028b6953008c5760a1c602a5dcbce6e41e9f5a4224e0659f1e4cc6136282e89cb265689ac4405068fd8e5a0c0f400c4558b0404c381801f074617dba2e03b78483111b764529aa2bc200085b695a5c2812058191d3959c2a3704976d939b9256d138b2138192f0e932a594d503a5c850b05c0786800625704004fac223ab416414d8a0ba270b94d7e68689ac4a146dcc21e3328b11842063968b265110141a3f0c0f55e1000310a62c10051644405c12ea495b91d5a6f72cb0625206a762ece114ada2551baa178d397979b0c5172e86c2e039458231119e84b29aa428590f2643410ac0e30cb0ab2a850065d1385ca65932b44d62202abc200016080303d591101704ba91d5a5206945827a12a75c8551bc285872093145d0d041c5902e03ab0385e07c3c266f728b4f2ab2a9859e495a0c51ace111581c1401c20ecd33616ccc192a1744e1729964cad1358880aaf080004a200a2c8880b825d48ead29034aa37628b8b27a1701c5a8f4eb90e41238b20bc0f30b3c92b4841d8a2c11888cf4254fc6e142c879318658048f42803868202e56560716f2d55c78dee567089a214699b182690c9504805978b4ba2757840002210014309589a5e23301928835339aa849ac61004004c56284ca25206ae83c55212e6560c00af83e0b1caf50a933f95cf20f,
  0x14c1b874301688c54c59a074c4960c4c170958828194bb97cbeaed2114283ad18f8f5452c0303c92933fb3c50bd138021cad370c05a166586006d18f85cacac0e2ae30981d0b00e2f1f22c0c5c1b87cc65160cc864a5169e84b2fabc28590daa8ed432a18ca42c3111cc45caf080541000964380c38512a892b45dcb04a666d97a102b6007cb40e0d0115a9683a317e862c9e83a5c37b1e0acd678a15e105e89cae1400290ba501d0c05e1e1f3d504cc4d065b7214eb91541c390495b1f38b99a02269cbd741e5c9416e2f08008264e5106942b80e011267f0d96c1e491888c76a14fc6c3e63990ca5f57850b21b55950c65216988b8dec72e0dd5e10678a0012c872605a3a7334044700934e5e6f4bae83cb9280e012b717840043d4e04c9ca20d28570933f83c922c038bd06a60daa5fe7364a29aa6007cc45c3b5097da29f8da945b0a16436ab2a18ca42c3111b3c500096438b8370082c7c097d858065563064b4c61d0747a25331681c591bc1d66fb5811816495883490fc0b36e42998c2a838ad0ec30590baa175a0455acc45c311185410570a2bc20bd13802592987059fc8805298366167aa62f0815a70330545a95049b7a8b00e82660bcb80083369305c180747a385db6544db5fa192a801701c5a5b0d0103e63990ca5e7295d5533186dc85541c678a15e10004c21ac6561709030120707463990c83c04979c83acc41bd534194ec5d501b53bf9100a30b3e102b63b1a0a8b52a08365b2a3ec5807040045e7a059100130833e9b4982e1648830060dc84540683002516202c88c21b9601c5b0b0246853611f000570a0021afc6d260b844180589e0e012d83c13272e65cbb6ca89b72f393402cbf43255001d2e044942e038b510c72d3e0521801bec8e171f0280225330348b2baaabc20cf14054100086bf1b4982e16c60080b0653aa64da9d4a820e97c58076e2405e7a0b0c0b00e5784040052b850010d6d309305c2d0c0103730cb8641a024ce6a1d2fb1840dc4830d885006b14b25521058600c0082468455a94d8528189f0012baac30590b1182c8858073f5145b3d87cbb31172bc20200295c28009643862230591d6049573e8525406be48c5120001f85222024681b53c594afd4d0650c8e4eb90b8b939048e2e637a25a02269cbd741e5b8bd33181da85541c950c55a2394d513f1b0992d52845ccad7c1f60a1d9e28578417a27004b2163111869469c50934780908008729d0793c00b74f0e8242f0d28d38a1268f01210010e53a0f27ad83cbb19a6630b995aa8380b3aaf83ead11c251afd453050ea94204c9630178b4fe920c25c5c3b50ca8632fabca6a89f8dc28590dac316689589874c4af082f44e0098cb21c2e0da9e2ca57ea68328647275c85c5f9c82471731bd12d01134e5e3d4fb3c500097421f8c45daa13c984b0e8240a19848e67737b1db67838a90b8d55dcb13b1745bfd801f5406d7e8653a0c5c07528b4a2c13d09476a12fb46543194d515e105e89c012c85b10602c0e0bc0e2d1788cd62f6b34044192a2e8eed3738f53224551c8246f63971aa8b7faa036a78b20dea7171a68329d532945adb90a6630aa0e2b454a3888c5029f8dcbeae51,
  0x10500586c422ab0124018809320f6d820ba096380266067c8141a040014402881601400f902a085805002940e3f0c010000d0201c5e0a18808002c028ee1c001880800c70004e1c001880800180207976335b8bc769b500693f0f490618b344ac4e603297811732b059117c1f2c03a128d7ea29828754a112e812d9ec264b4c83d4602998197a272b850003101034a6c5289018820040c18f320ba41bc246e97c380461ccc36610f974b67b2a830400557841b608004bc620490aa810006d82230aa04001320f0e2bc20ad040015408078c03abd13c2c1000568212a9e5dc380000568c41e743f020010b0430cfc080015418269c020007e040461c00000bc142187000005d048d61c00004e011598700001330355a1c00004b4071d8700000a301000e20200438002268c7da6e756070e41255c60dee24c0015e10678a0010e380003cbb97add3ad2110e012d1730ed303d514b00cb995af83ec1438c004cf142f44e00871c4045f6e240380461ccc36610b0c25c08048d08ab2820ae0ece2f03cba0a29b08f800860b2160330b4a58060f974b67b54a11fa8a84a3460025784040050043930700045934195306d3ae452bf4e41243238dec7002a130702e82860172c82468c454cb00cfd4502c88580716cf6300114d847c0043058200295c28009743a1444040041a42048d0a80d29ab48c0b22aca082b83b38bc0f2eb1cdc123980ca2c13d09492b730b4a58067ea2a128d05910b00e2d9ec60022b850010e85a60e0037ea9036864729e2c5c36a6832d373a75c81325aa508fd454251a0b221601c5b3d95c280085a60e6701880dfaa4552191c6f4b9701e380497db83b48cbeae9f8dc28590d01a8c70db90aa838ad1b2ee5825333003e5a072fd0c593d074b811250b80e2d010f544495b985a52c032bc20cf142f44e570a0021c30010f18c7229b0a5cdb3e0003a5c4aa01b721550715a365dcb1801f5fa195e105e89c010d510bc061a4fc6d4711850b12c1886d612b139800d34194c8213a0a50a6ce2981d0094a82499fcc2d296018010e180b4041c56859571837b895e10004393230168220f074a11558d0064a5a050069714e5361058067c001558c192d43058c63942eaf2e194cd26c59887598dc120e53adb90b7df2b60f2a838840aaec46ad8ca0dea3d5103c921b2da04f8a14dae53d2b50a7414714c0e804a541185a52c0305410af08002610e4d8c05a0305225fc5d63a98366e092a62e7372001489d3818014297e921f6b0060048c7e0490252d028034b8a729b0816390b00cf8002ab18325a860b18c7285d5e5c329998c3c040eb3106f50d96df288119a17c1f60cb1b721550715b1f68089a72f2b8502a08578419e285e89c0130872ed36301688c900c00bf0520b1c82480fb58064b4506b918fcc6394b8653331878081d6620dea9a0ca75c8720908cd0717334044be0fb4e5ec1962e83cb92804004132728834a15c4c446db90a6630aa0e2b42d29502dd3a9f4d1bd2e38048f5452c0303c921b2da4cfef94415c28cf142f44eaf080021c3a180b4045109009747708934e41250068e2e351c4534194b0613aa64ac4c3a6207925267f52a095e10004c5b49e,
  0x56b28001100200000c65a039580001280005c620229004aa0c068120e050011002d12f000012b00338bc000041c0ad52e82516000017800ff54000008b0006d4a075380000a80045934000029c00194c83d3a0000268006f9981862025281d8400002740020638018a050030800c52900400c502834aa0c28804005200ace0c3d2302c387224ac65c327e0a663347d91d8820]

theorem accepted : checkW (cnfC 3 52 E0) fk 9 words = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_27617

open PEqualNP.Outside.L_lib_27617 PEqualNP.Outside.L_lib_27617.Chk in
theorem PEqualNP.Outside.L_lib_27617 :
    ∀ (E : List (ℕ × ℕ)),
  E = [(0, 39), (0, 44), (0, 51), (1, 3), (1, 13), (1, 14), (1, 41), (2, 7), (2, 26), (2, 30), (3, 5), (3, 28), (3, 32), (4, 7), (4, 36), (4, 50), (5, 14), (5, 31), (5, 34), (6, 15), (6, 42), (6, 45), (6, 47), (7, 14), (7, 21), (7, 24), (7, 27), (7, 31), (7, 41), (7, 43), (8, 44), (8, 48), (8, 51), (9, 18), (9, 26), (9, 30), (9, 49), (10, 12), (10, 22), (10, 45), (11, 13), (11, 41), (11, 43), (11, 49), (12, 17), (12, 19), (12, 35), (13, 20), (13, 32), (15, 18), (15, 38), (15, 43), (15, 49), (16, 19), (16, 22), (16, 33), (17, 22), (17, 37), (18, 25), (18, 34), (19, 23), (19, 37), (20, 39), (20, 48), (21, 25), (21, 36), (22, 23), (22, 27), (22, 29), (22, 40), (22, 46), (22, 47), (23, 35), (24, 26), (24, 50), (25, 27), (25, 28), (26, 44), (28, 34), (28, 36), (29, 33), (29, 42), (30, 31), (30, 34), (32, 36), (32, 50), (33, 37), (33, 38), (35, 45), (35, 47), (37, 40), (38, 40), (38, 42), (39, 48), (39, 51), (42, 46), (44, 49), (44, 50), (45, 46), (48, 51)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE
  subst hE
  rintro ⟨col, hcol⟩
  exact checkW_sound _ fk 9 words accepted (col_sat 3 52 (by decide) E0 col hcol)
