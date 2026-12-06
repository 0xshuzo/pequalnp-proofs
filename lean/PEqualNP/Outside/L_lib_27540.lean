import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27540.Chk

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

end PEqualNP.Outside.L_lib_27540.Chk

namespace PEqualNP.Outside.L_lib_27540
open PEqualNP.Outside.L_lib_27540.Chk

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

def E0 : List (ℕ × ℕ) := [(0, 11), (0, 13), (0, 29), (0, 37), (1, 11), (1, 13), (1, 23), (1, 26), (2, 3), (2, 18), (2, 39), (3, 8), (3, 14), (3, 16), (3, 20), (3, 21), (3, 26), (3, 38), (3, 42), (4, 13), (4, 15), (4, 20), (4, 26), (5, 25), (5, 30), (5, 35), (6, 7), (6, 30), (6, 35), (7, 31), (7, 33), (7, 40), (8, 28), (8, 44), (9, 29), (9, 33), (9, 34), (9, 37), (10, 23), (10, 26), (10, 31), (10, 32), (11, 25), (11, 41), (12, 33), (12, 36), (12, 37), (12, 40), (13, 42), (14, 19), (14, 39), (15, 32), (15, 34), (15, 42), (16, 19), (16, 22), (17, 31), (17, 32), (17, 33), (17, 34), (18, 22), (18, 27), (18, 44), (19, 24), (19, 28), (20, 29), (20, 34), (21, 22), (21, 44), (22, 24), (23, 25), (23, 30), (24, 27), (24, 38), (25, 43), (27, 32), (28, 38), (28, 39), (29, 42), (30, 31), (35, 36), (35, 40), (35, 43), (36, 41), (37, 41), (39, 44), (41, 43)]

def fk : List ℕ := [1,  2,  3,  4,  5,  6,  7,  8,  9,  10,  11,  12,  13,  14,  15,  16,  17,  18,  19,  20,  21,  22,  23,  24,  25,  26,  27,  28,  29,  30,  31,  32,  33,  34,  35,  36,  37,  38,  39,  40,  41,  42,  43,  44,  45,  46,  47,  48,  49,  50,  51,  52,  53,  54,  55,  56,  57,  58,  59,  60,  61,  62,  63,  64,  65,  66,  67,  68,  69,  70,  71,  72,  73,  74,  75,  76,  77,  78,  79,  80,  81,  82,  83,  84,  85,  86,  87,  88,  89,  90,  91,  92,  93,  94,  95,  96,  97,  98,  99,  100,  101,  102,  103,  104,  105,  106,  107,  108,  109,  110,  111,  112,  113,  114,  115,  116,  117,  118,  119,  120,  121,  122,  123,  124,  125,  126,  127,  128,  129,  130,  131,  132,  133,  134,  135,  136,  137,  138,  139,  140,  141,  142,  143,  144,  145,  146,  147,  148,  149,  150,  151,  152,  153,  154,  155,  156,  157,  158,  159,  160,  161,  162,  163,  164,  165,  166,  167,  168,  169,  170,  171,  172,  173,  174,  175,  176,  177,  178,  179,  180,  181,  182,  183,  184,  185,  186,  187,  188,  189,  190,  191,  192,  193,  194,  195,  196,  197,  198,  199,  200,  201,  202,  203,  204,  205,  206,  207,  208,  209,  210,  211,  212,  213,  214,  215,  216,  217,  218,  219,  220,  221,  222,  223,  224,  225,  226,  227,  228,  229,  230,  231,  232,  233,  234,  235,  236,  237,  238,  239,  240,  241,  242,  243,  244,  245,  246,  247,  248,  249,  250,  251,  252,  253,  254,  255,  256,  257,  258,  259,  260,  261,  262,  263,  264,  265,  266,  267,  268,  269,  270,  271,  272,  273,  274,  275,  276,  277,  278,  279,  280,  281,  282,  283,  284,  285,  286,  287,  288,  289,  290,  291,  292,  293,  294,  295,  296,  297,  298,  299,  300,  301,  302,  303,  304,  305,  306]

def words : List ℕ := [
  0x1a180204f270319448c3f1508826a183cbacc309adfc2a0f01202be0e99c01022f14c35480000c6007a29401ab38c14d7d00153fd985c07985963d4d80204e069978a804a38b88c0b02000923b03d14180159c60174620aa5882061b18123c018c0b80f28034becd29afa002a7fd10dae030b2c7a9b690899f435ed04010279381a0c651230fc542209a860a1fa8886a14f06920175090d1e4000289184005d18123b4e8e526e212ac03ae51c2d46a00702c87807a2a9c840a6007c82a05fb591c1735045233e34b607ea8610818ac7058f4bc0f29034bacc28af400ff632f1448c36180a94410b35bac9439b0222c039adac2f42af83ec1539081441500c67ecb4ba382e3a04a467c3d4a82c7ab40e9481ab18b9457afe154059a5e07984d61e0206e883f5430840c5a1acde21d369f0287b799a5bc5d648e53200813c9c0cf632f1448c3f15286871601d902166b74633f65a5cd8111d024d6d617a147a955f07d681d60a9d631721029fc2a20a8e02be50068a40d4f9bca26600409e4e05e2c944682a0f8701ba221c580764084633f65a5c74091ea55681d58c5dfc2a80af8a40d17a14a2665f07c340466b7582d70f9acd8113003cd6d92fb1c0102793818abc591a0b8541c072861d58c5d6a957f0a8780980af8773f290346007289985e7c0d010500659bc43a6d0f9ac56803e050c00f5d078f6f32eb2573036708873404705da6e066b7522a136044840a35b64bec720aa589415bc68d2d51fa945a8400409e4e0683197aa2461f8a826a0850f6f33e9b59c220e011a6cb0f9acc00f2eb1984202fb36002a7faf4366628034a63d054f9201747d047ea500409e4e06831988bd51230fc541350438ad892bddee8131e026e7841d5d400752a92676a1040cad331b3d10163a04d16fe3cbb00097431d8cccf0207cd61b331801e500697d9a535f40054ff8bac03ab378874da5d631f0287b79b3844d34dad52a3c048e6803b9fb351230038bcf82803308402b4031d54ba0f10814b981905402d420fd4a696aade3400813c9c0d0622f51e7e2a09a821136b80d6dc69089942167a6592960034198681cd0172e41293a7ae34eb2d2e007938076319f86942a34f908800a0400486a10690400a2488f8153e06135764b58bd050c810bdd18cd44801e4ca270c67aca2f03da0222eb199f3661080366f63aa93c1a214e946440034988a0461f0c00d9e0000630038bca00d2402ca63d238e800542202c093b050fd444150278348e0ba8c889120801408c21036742166b75929636044700935b7c769a0034594681e4e400071c00c660518b904ab00e9481ae34eacd2851330e8121a9b0e532007033d687c3015079380819da86367a282c7409a25fa77758012a863c1926e040f9b83a6a3f050bc0f3dbccbac90033cf8600d4d82e918223d40ba0f10014b78d0fd4a005eae118429a8309ab825ac5c42564085ca9e66a6000e0651387b34089a5b06b6b30840be0fb1d54c1539081441502382e9120830023f51024849e0d28ce21e0206cd87a0a1fdea6d701f4b0a12f001a6c45e2303817054cc2c897ea2da8940c19820937518d9e74099dddcac0e2be269785001d6aa431e0c932,
  0x17a0a1ef2215a0c00f26caf96c30b13fd18174c065233e4dab0163a234e07ea2049093c1a519c43d61509793b0d7ecc401097034d888e3e1502f61b0172aa0084b81a6c43e1503c17b0bfd193a4c06418014dab0163a234e0123c2803486aa2999d8c200e01186c60d9a53b0d7ecc5425e00425c0c42e9503c17b00144a77109c9741e4c06573034dc0000b64e23c455f0d27cdea32f868081801874da172c001407d0f052bc64800a82c037fc5c325958550fc143dbcc0102679f07814798103a6d0f9acf8143003cf6f32eb2400cf3f178355d05105524353b1040c00fb0db0bd6a8018cbe348fab80716d405e8866b75953936044d6df003457c681e0c2b6236ba09aa7814018400515a004a77003617626115685503671827101322cc68ff5e9401a5318812b2007e380a8460b822702571ca9ca387d0a40c007cab8062d2256000fc701508c0802564020d1d82e764805800a8462202009580592476451683002020002c7a05189481a515ebf855038cad27007a28f6b07d2c404c8007e38164602a1182e089c4e1601d0038168b23e180a83c9c2b9f0292202df72a248bdc42503535ca9e003f1c0b2230f6b15767ce000e05a2c4f8602a0f2702269bd5a29a3f05074093dbc0729300339627c1e55c44d37ab45347e0a0e8127b780e526b00eacc68040033e6c3d4f01c701b333904a5006b8e54531ebe8520a00be55c091c80c5a007e381687c301508a0cab010366c0e9a8f4142f03cfef530b2c00d33e1703d550ead5e4b34a1f8283a049ede6394c8019eb03e0f2a9355c9fd781f140198286159f4600716d40d3525fd445f4f69a6d9a98003c9c0c446170843d1354c1e5f6518590d01131840cf6f30db00069310d25ca90899ede68b28d0112f03cdada30b218c2061aa07c0a35b5882a60034988bf2e10aa21135b70dad765085801f64a1d7a84003317c6816d4178f61413a68f545b2d1000793807a2fa786127424bb3ceec12c039d66233958b653002a928862b06694a51f4f9781f4805d7f1b47c0d714c60b5cd8111d024d2de1ca659c2269b2cc00f35b64bec762081874e1ed3482a30590d66f150068f8144f9bcf66c2e9a434040ed29a349003c9c0c651230fc260f0300d496b2f83e6a08af6966d6e8c512cca00e0123ba62e606c153a382e42052467c696c0fd500079381a0c351230803c1302a9c00028dc063371095601d72a796a9500381643d0353442cd6eb250e6c088b00e6b6b0bd0abe0faf696319fb2d2e007938180b8340ec4d4c030ad00293e2e83c2e03ade342d420017ab81809a962061b198aa92e03c814630b2c140169088124267bcd3c1a3d05142703e9b4be6a003418ca2461f83a0ca52f09d347b0a079397aa2d96881701c627d15018527f5c4d45a845e07d82d736044d2d86108086a162aa57ea64805c8146479001401049093c1a509c038040d9b0f4143ebd0d6df003c9c0d163289187e130781949030acfa293f8c00eb89a8b508bc0f8bd10c16bb2a726c089a5b0c21010d42c554afd4c900b9028c8f20028020d1d920164717010003d4a81c6a091e2d03ab38c40054ff5e80c60500694e90b17806cd87a0a1f5e86b6f97d94d0,
  0x130b2cdae0003c9cad8699788a30110683250208300290b502e8c8d4f8fab8a32fb1e20a867a1c8e091ca65563d4f41e60fa14bf656f957001e4e56c3397c692f11480192804cf2ef3ab015c1c2b0395b152cb11dc2778d91dae955d2a1afa3bb4104153204126fc40bd8dee131b4826471b940b653339590a5c7598800870c91c1033480d51d0a162b0390f972be2c00863c55436b2048e6e9389261c2c0800a172c0792c010c769b824e90c2561297763a04c7809b9e227576801d4ab491da942c87cba1a917809c680876c50668d5533d2b06779314c1b0800a16e752b901e483759026471b94000a8430659e1849d092ecf3bbb9581c57c59e02776b0cad4a33959d662003b95494430659e1849d092ecf3bbb9581c57c59e02776b0cad4a55a34640877cb46a91865952afd4405917641b940ce5642971d662002a10c6e0cd901033480d51d0a162b0390f972be2cf013bbd88580715d8074b22ae22e6133a612940c24e0aed25a90360e01435d0a77284492700925dfc737184c8e372816ca6eb31001508b431b833645531840c56cb0d8c6a089701e6d7018596d211346b6429a9a5aabc0fb0638ba0f0c518b73abd8502002bd642233cb5846d591c10570986894e89c0cae6069b802382e00833c9b0ce5f261208c2f0f2d4bb7a0a099687bc89bf1f003e1e4e56cda5e07a0a2c03a7d7a2d46ad01101800d3a380204e0672c8fc5e2a0100547123764edb5a3e8524a063f6564f5c801f0e56f132d00c26aec96b47a0a1b4247bc89bf1f6c08dae796ac8c4405820ac427583cc1bb2784c344a745b079f4294e06573034dc01f2ae4caad1c172202dfb2b27ae52241248edc82506005c637238b8123c0251ca00d2a9a0a7480f01036692e03c174630b2d771c46a7da4226007c7d5c67b797ad534524bec720aa5465f819943a6d68bd000f2703198abe3e8f0334914be65efb57c10564605c261a4956a72bf079208cf2d611b550226a4a382e8d1f820020d1f1528645b302c86fd95a80341f35b904a9150a7cde51331801ee34eb66c4420506aba5d648e812b78d0fd4ace110e680bc0fb4dc0cd6eb05ae6c088c67e7f2ca8cbed17a01e8ab378905525f639adb200793818cc55f1f4d03c0cd24329985a6e0104a1a382e8d1fa755a08ac1201647b3814625206b66c4007e3c9c0c65f2d92054281106019a1c920c2b6b58e130d129d138194cbfd194382cbdf0297dabd36ac6cd8800fc793818cbe5b240a847220c0336786c20569cafc1e48233cb5846d54089a868e0b9fcb2a32fc0cca00823c9c0d8632d9208c2a1103343069547c5318830020400024720316800a0450501acc2c85be61ee940054e41241bdce2e2004311284375965b0c163b84f0b7cc3dd2f18b2002a72092b838837b9c5c4ad772202c7667a2dfc960c256c893829bdc8372819cac852e001d8aa52a18e819b20b21f2e85a41e027190221ae877c546a8e38049581c39b8d5eef45058f01344bf4eeeb003b15495431d0dc36b202473401dcfd9a89003c9c0d0340f0633f8e3003eba0f2f696b93b0880a2740884f0d411b66c400793597cb618092c61e5dc71727f6007c50065ea104e7b1601c5e8b,
  0x13e8e01230ad8ed34b78d2f03ec16b9b0226b6f80204e46c3459cc65f238fc682f14879470591c740a009255a9c0ca65fe091fa6ce68c0b88ab491822e83cb93f8a00c006c2d91c441509819378c40054b2a3bfd7a03181401a00813819c7e2f150a40484485e8286b08de6ba6aa04940c130189ab27ba30567d65590615b27ae47a9e00395b0d1673197c682f0a1d40c25ae89eb6790a1bc246dc99eb216ec79f0296b08df72a6aa05c42513019c29c26ac9ee8c159f4700965590615b1da6800fc72361a2ce632f8d05e1e0a1870849061cc264acddd7323cb08b40e55c50aec37609de24d090090ee107920dc1238ba218ea77dad2f0739b9822462c948ca557498400a90b921c47009222da6f24428580e0143e5c1326bc04eed619581c5b611e02675752483095b71dddcac0e2aed8af778448c59291cdcc9783bbed600862a42eea611681c789b95d86877b3b04e800abc65c857dc38590bb6a25fa5929194aa832d80218ee4a9d82f6e689e02666081d58063691581c860b16d8a8b7c3c04e840abb658817c964a4652aa0cb60085bb910760bdb42677759e5a2940c19820937e18da4860b22df089712102a7009205f26f73c28590f490d81075768cd1a3527994aa832d9cdcc978380218ab5485ed8133bbacf2d14a060cc1049bf0c6d24305916f844b8908153804902f937b9e142c87a486c083abb4668d550715eef86cb55b151a93cca554196ce6e64bc1c00ef5485ed6f6400550d3742bed2818870b1270885a41cc2619021d7133cbbc6e8f1a93cca554196dd261004315e960bbbc2e8f80244829a0c830029db502e8c8d4faee383eae3003ebf428b80e314490552cc10b1040c96db0db0bd6a9a2c8cb59130184b5d0b514f22808cc4cfaec1e605f2994c62fa1486cac04003f6564f5c8f53c071c1fcb2a32fc0ccac7882a19e872380c5a091ca6556f957001cad822864a1034705d701e5b9d4400548c044a74002e93a8c115a840c56cb0d8c6a089701e6d7018596d2113467200673298c682f0f2c82b82c8e130d6a08d38196b9e5367300419b0981198a8c0a009054c0d20af83e900baf6348d8123e00b60f26832b93fa74e828032eeb4240289d02213c35046d790bd050f7463050c2b3e8c0a0a32f824729955801e4e56c11444192806537004e9d11c17120151b02109d56c1e5dd684e7b1601d731b17a157d6448904180105989a05063c4150cf4391c12394caac7a9e83cc1f4297ecadf2ae67d74be53298c40800018b606650d9580e385197cfe59003c9cad8228c044192827c7d5c465a8d15b00419e4d868b398cbe4c240bc3c18592b669ae2fcb83f5127834a121a8cbec7882a19e8723801b0d11e0c04419059883cbbad2de04273da328c2c03ae63641530bd0a006c2fd44301102cb8435006815664f9bca266002888a1b0315844d32833eba5f299fcb3033294c62040001c700316801e4e56c3408a30110683250069457a55343f8541e024059a1d35002045f29068a61747c0122414d06418014e9d01746120151b02109d56c1e5dd684e7b1601d731b17a157c5034044d6d920aa5882061b18b80f67d74fe595197d8f105433d0e47048e532ab,
  0x1bf0b6f8bfbd00210d462269186c2e1288438bd4d573035e07d1c1760c712304002f9768c215f8e4980c8800a9db508cecb80f00174b64d230497d048f5363b4bb4aa4ca109a2a0cd59938184d5dbd050f79136046d7bdaee38c00fbcd14c943af508008435188be4d230b84a1c0b6f90b4c066082b4edaa0f24119e401086bae9348cbd865330b4edaa082b5dd6a0f24119e5ac236cc89ec287aaede68a139ec980c1601c9eb318a25982165a5c740964b6c7a9b34045a55135b585e8500421a8c45fa69186c2e1288438bd01c627d169ec5542135d9ac236ade20f307d0a5fb31845c1b37222aad30194dddd3b71718dc8e2e02001f32925adc06367053479745cc6c5e855f07d9add60b5d7aa546a7cd8111f028d2de1ca64d6d920aa59c2262081a6cb63b20c00f2fb36002a81afc0e3259bc5a2f428998ba69003f9847d2a9083779038b50e319eb2042cb59130184f5b37aeaf3900020cf86ab30942ebc01c5a8718cf5902165ac8980c27ad9bd7579c81a8236bdd84e7e5b079b27a5d9dc496f83c3000f8662e1368c250baee0c27af09ab27b0a1942179a2992871601c627d15019eb2114a0800d7661285c26bb0a5fb317dc9e102b6e0920b236dc7401067c379ab7593b7048fa14bf662df5b3e653081593a7ae09fc1646f39036e3ad411b5d04280309cfcb60f364f4bb3b892df07862683299b9a76e247170100003b60acfa300392d622d43b2042e34eb2d2e3a04801a0cc5c230d0501e0e05c06ba49db8247d0a5beb67cca49d3d704fde7206dc75a8236cdc9af427eac0900b22aac567d00389a0ca5c2651868251187831b9dc1f36d84c95bf1f00389b2992511ae440055991c172202d230124ab4009d461408c06b88a5f7307eac20c2b2402e0b0b22aac01087c2648d700f2ee08b73aa402e2002a3e002339801709b46092de0c27ae49ab572095b82470ca5b726003e5c4de255b43cbb822dcea900b8800a8f8008ce69a0ca66169d56c10564805c1e604757be852f993368490992b7e3e253d36046d7a13756a4c063f6564f5cb5640e412bca7ee11b1145a2b3e801c4d05c230d04a1e0c4076c14be65efb57c10564605c261a4956a72be8e0ba4608ba0f2dcfc260341e48294108cf2007e35d708c220aa842777931dae908008010c781b8240e74931dc2708009e316099295c1c390495b1238b89d02644059d73245b50f2d133040cb4276cb0dee7850b21f6d86db01e4531951ce60002a90c15990612b0949d09d02675c4d5c1c56c55dc2778934240208924e0124bbf8e6e34505912d33bb401e4573980dee776cb2142c87db61b6c002a90c650ad08309584a4e84776819020e81325dfc676a3ae268a0b2b838897bab51c820a8d010857d8dd24332718ca8812d39cc00087aa90c15b6b44f13233041d42632b4dd31244059581c45be15e8f420546c0841be86a9119938c65440969ce600043554860adb05501323fd981601972aa152bb48447a0a33eba7d3697cd41c0207cd1035f801a07e2a868316b0ba46028d1fa70320800a66169b5602c75041591817099892560fc61c1e48294135846d54089a6e4516808000d1f01c6454840146ee212b85382b,
  0x155c512c187609d2b06779314c1b0800952e609928e41238a38dee149bf15e91003c1cca443958640e470b2172c87a49d8271b021df151aa39581c55b08eeeb4a0612f075406e1ae853b9400f05729124712b0c91c0e2cb10b6c27709cf01376c50eaed003c156762b309caa60d9c024a9839cc94960c049d29584c3522e8130d010f18b3ae2637479bdc2937e001ccaf5221c640e48c7dbd6d6c08df0296bd09f6af7ecac8d8472095aa8115a01741e5b9f9730300389c08f4614094441381b05636b9e44a775fb58455f5d078d4115b9f8dadd13538633f666147b4d79ae9c2b759bc5a2f434b6016405cc0d46a460a9c840a20a807ea80030d388f461f4a04b220e00d80a70f69ae15b92af2f39009d02b378b45e8696c02c80a3523054e4205105403f54001f8d561a3d187d281107006bccc20d787d0a5f32970534798566b74d81135b585e855f07d7b4b18de566f168bd1730313a0400fc6ab011e8c3e9a0a04a220e00d799841af0fa14be652e0a68bcf83cc28a00ccd448acfab378b45e82740801f8d56023d187d3414094441c0c40d79a58c67abc0f93d6ccb442fd0adeba8baf0f39009d02d4c341e60fa14bf5604805b8c6e471701000f99492d6e031b3829a3cc2ae6068e0ba347e915082002452b10af20d1f01c64540694d7d001540d9c60079a5bc394c97d8ece1131040d370335bac76d305ae6cc1105460b21a8034a3c027cbaff31acde2d17a144cc5d34801847d0d854ac855f07c5d765ec684e7e6b08d6d846cdc930194edc5370000389a8cc6023d1850251180d868fb7adad811be052d7a13f656e412b846c02003ed5e051711b08d5408980c2b402e83cb78d12d62bc0fb2042bf428a4f8e34eb2d2e2eba0e812b981801a0cc6023d18682811078380361446d73cb66e422afa60329db8a6e0000713516c8f4614094460361055038cc059ab40e9781eb1499859038c131840c5c1acde2d17a174d2007f308fa6c2006c15821133dbcd3659a02260079adb25f63801a0c53617306010690412394805c880b47c008eac4d604922f030000633580756b19810a80a3180b351a9f29034bc0f1f028ab7930b2086aa6308166f128998ba69003f988c23e9b080380d82b0523820ada97a84c35381925add32ab70094880b83cc1c72a23abdf581248bdca3800311649a461b0b8421c01f02246dc99bb1e7c0a5ac237ecc5b325845e896b16fad990216ad4c9d3466a60794570dfd977c003e988b24d230d85c210e00f811236e4cdd8f3e052d611bf662d992c22f4d5a992d62df5b320424e9a335303ca2b86fecbbe3ed5e9b561181649179b5b4060031840394980c66c563ac03a5e07ad63261672347e451cc08540800c057c0b1e814625206956f2435203488b378944cc5d34801fcc2519f43780a9bce402740801c0d562230b8421ed4e6ab93faf03e28032fdacc1430acfa6a088c00e696d8b50ec8108bd16f4143dd78cd59938184d5ab7048f39036e3a2740b52f50998b7e50fc14be6524b5bb2ef8007d385889a461b0b8421c5fea4d34d9a0223c049adb83b4b80196c436170717c038bcf831430a00cc00f89cfcbd8d2dafa2b41894f4d811b5ef6bb,
  0x1003851e8c0d8180a4b11b5eecd5bc335303c048ed2e2f443291a6d6231182bd8d2d89707983e852f9948e5385d3489c4cfd5812016d9b9260329db8944cc9b8038c6e4717001c28f46128881b0301497866a93d9add60b5c8e2e718dc01067c2f11e8c36940940602b11ba6c08b330c6b6b356f2be0f9f028c1539fcb242050609a3f543084069481ecd89f3790540e31b87cd0540694c62513331d24bd8d2d89707983e852fd581201647173e652394e09c4c0070b111e8c25110360602b059e872386006172c1f0287f792d03ab18b854c6fe154059a5e07aa6206164174d27b362cc69035f9501a5318944cc006386c0a9267a1c8e1801854ac172c2a6207caab1840d2a930db05d3480188690f06d215269d54d0113ebd0d6df00345886c2e0791e9866084780964b6c769a34045a18335b6400ca629b0b83846a145d785f07d9add60b5c01067c355786d2513e20a867a1c8ec61006096c36c317066808b45346b6b0e812beb19b5ba3d4c0c512ccbc0bcf8280335cf2f3900ad00253b88abed4c22e83c5d34ae606e31ba76e24717144cc00833e16c8f4612870260d8180a4bc238c6e471701000031b3804cd540adcfc51330011e8c251104e1b0309840c5c1b0db06d701a280d211345e8c7881f028a867a1c8e7f2c8609ecf4c8e012cd598f44cb119938180200135703b4e8146ee2c1144cc5d349ecd841502e83cb73f2e606007023d184a2209c360613050fef23e959681d0a00d67180b992001c6212d864d2e9a4f66c4f9bc82a0002ed608f4606c304f2b050067c0a05e667f7a874d4d2a89781ebebf2f66a616410d54c610174d27b3602c80b981b0c9a415027cde00622ed1e8c0d86097515f5f886aa630818a1c6193432593f05203183ebc5654d69a6cba693d9b13e6f00381768c200f43606130b216f986ba10015380490af839b8d14464a0612e133ab00ac0e87cb95f162db15e00849c14dee45206d524874985065b32954b2520b00c2a637f0aa06ce3003d4f0f2fb1c010062970301c0e2ae22ad773984c7609bae147976001d0ae4b9d0261031b48ced143058f01344bf4eeeb0025514743211a2aeeb71ddd6ac0e25030af77a5dfc8a0b21dec89b2a002a857dc38590b0443496ab468448c3527994aa832dba4c20078248dc17040715b1557a3ddc271b021db2c19a40010b782a868080103c9613253b04e72093be5a71740021af03704096d2310410c1633b4516f83c04d081544bf4eeeb40be52818850b21b2d4bc2a1e927709dd4261b021db1473c44eaed19a3400f0742ad2482320d11b7a36b6886aa6308001086a311849a461709438488b21efb85b9d08153704906f738b8910163992916d409008cc1086cb4224c32b41dc273b309e24976c50eaed554c90e8e73981025a31950ae51199381e450a00c2e5e5006946a4210294b0e1faa000c34f100304d16435f50b73a082a6e09215f07371a282c89699902067689e02677609c4925807040050f9716d8a1326801e286401d0c4560712438ad892ae94e8133ae14960c2560ca60daa5cc72091dd8271249601c100116d8a1326bc11caf48a4df86f70801cca443958640e47449d02656071d70a,
  0x14c2409c2e7782886a71fa7d801f4605d7f1b47c0c00bc5ca4080ee0612d6e4d5ab804adc1239656df94001fae26d139d80c25adc9ab570095b8e172da5e68a1601c5e7c1401856836c08daf7b139fa130d5b07938195cc0d37004705d1a9f1f029771c21a9d801f5fb94628927acc00f8713519abc4c24080eb8026af68e0ba3604b60f2eeb4233cb5846d970b756a4c0612d6ee012c2662e595bf052fb313cd14273d8b00eb98d8bd0a314493d66007c389a8cd5fa6120e50ca6e009d692382e8d812d83cbbad08cc4d970c1e60dd93801f6f25c261204e13188184d5d92d68f41436848f79137e3e0079371b24e70da9775a1198801066c275308c1334a3302a42d03a5206ac466511817d8eb378954d01e02074da1b278018a7d01a34ac1401b0c9a194685cb07c0a1fde4b40eacdc2b1198089e076927cde7b3610552006286c9ea55e07c7d3e5fa152017173951f8546b441a3e2a3a5aaeb0590d401a5197c82a9289993e6f228b582d766b74d88d65a5cd2de67089a29a7ecadc82571a7474091ed3472d359b85a6cb3003cba692fb1cf66c708d8044f03b4800c50d8651b1b5f525714c79c804e8163b20f8143fbc9681d588cd82d736235969734b799c2268a6874091ed35c2360113c0ed21cb4d66e13d9b1a6cb3003cba692fb1c00d56286c32eb52af03e3e9f2fd0a900b8b9ca8fc2a35ccd14d38d3a4b58b2042cb4b8e81205189481a007e35198c0511a0a850220f0700a033a446d7923663f0615b7adb0597c261af814a7032fb57a6d5846ac265fe091f801f8e26a234a84a22011cca51f4f978c14805d717447e15a29a25ac5902165a5c74090035198c051230d050220f0702e05019ca590c070fc1480c60faf12e9a4f66c00315661b70bc5641d3e05163173f965fc2a0c07202be290356a352a8c8a2663d9b206ce3003cba692fb1c00c50d81da5745cc6c5e855f07d7aa51f02886a14805d1f866ab84d2db25ac5902168a6996971d02472d327ae5c8251ed35c24f66b7582d7363491ad1068f8a80d718dd6634298c48e2e0200082a928998f66c4f9bda6cb3003cba692fb1c00c50d818044f5090814900b8fd4a8f81af03eb8a62fd0a2e623ce4027409a5b6c810b2d2e007035598c046138803b70850faf43fbc9a0225a0759e9958a4c00d2591e872d3038b50e319eb20420079331944e1731262fc14c22e0fb98260330627a6eeed4622e6362f42af83ebd528f8144350a402e8f25be6524b5ba76e28d688347c540694c629f3791c5c5133305aecd6e801c26d2006c0c0527cc611707e0a530197dcc1370c835d5a8c46fad89c0c7cca496b726ac85e88705359a986523479571ca4d601d5abc8fc143ebd19ede5eb55a18334044d6d92e9a4f66c598d13b7146b441a3e2a034a6314f9bc82a9238b8a26600314d81b03015a4c45cb0496b700385a8cc5e2305c1b03015881a51a9142432102814011fa7c123f002791a400634446d7bb366e4273f26032b60f26eeebb822402e8f25a76e2513311c5ce31b92d6ef994801c2d4662e1182e0d8180ac441b60462a0335eec273d8b00e31433003ebf8d8a4fe006a33178b9250b983662212c16402899896b7,
  0x1573e090d790bd050f35d128184f5c801ece55b261204c230b85408240f818012a420163a028b8010270338fc5e2911c10520309d02293fb5046b877b66d2fa1493d72fd95801f0f272b593090170a8911f6c141bd6872095c29c1c0249ab21da5d956434b55781b7cab932ab1ea54880b5a0752241248edc637598d08e2e060040800048f0063028034aa680f01162f00e9c016433d051401a3ea35465f67d74fe5929d2206650d93cbec763c4150cf4391c300e003153c06233949eb364b6d98133459196971d024721820aa59f5d3f964bec70d93d8f105433d0e47003e1c4c55e261203c0c86d72e412939cae14e3252c007c38978984810072186d9a2c8c8108019ccc65318bc3c0997428034f3042e0853c3c00c50c0181c2c85be61ae840054e01242be0e6e34511928184b84ceac02b03a1f2e57c58b6c578021270537b91481b54921d2614196cca552c94800a60b82046d7a13663efd7637adadb931155c2b3eae582f87e0c00ed5900b50ef26232042cb59269f44c06266224b850bdfacd890e526b00ead6124f7f38c6eb31a11c5c040000e0cbd5294cce3e05070088d6890d481f3883488a20d285ec7d46905526b6c86c9e0062a78300660b78d0116755cdadd1ea6000cd589f0d512b9ae582d19c8c00ed5901a5b62d438f69af26232042e194b2d64f883930184b850bdfa007133178b24ca30d44e230e00d11048ed2e3da6b2842e15bb256200662c8963803428061732054af000e1e829038c9fde40062ad4f81884c0520174e0651efa46b441a445106942f63ea34364f20aa400c54f2693018033ea02900ba70328f7d2660e9b7f3e6524b5bb804a2f7eb9572df5b335666b6ca35a20d222f54a3e0510d48415491c5ce31b81000038314cce1c0207ce2a20d285ec1b279f51a0062a789e18033f80e2d3d8c4fa26bb0aa84b960b5846d5bc41e60fa14bf66308b8366e44555801f0e2662f1328c251185d070a1fde47b2bad03a1401ace30173240039035f9501ab1199446000629f0a41801c181645169256002003f052051bbee4ee212b7048e15bb6d684a7e356ea475641e18007c391bccc5e26d182e033f822696d9b5aec810b003ecb442fd0a00662f0d42f7eddd72c1003e1a8cc5e26d184a173f0287f791ecaeb40e85006b38c05cc9000e2c466020040d7e05171501a46059255a511e114729c0c820029b8002c800d2214cce1c0207ce2a20d285ec7d4686c9e0062a79308f0c019f4cc7f0a8b81c0040a00c50c070287f371ecae1e02050061d3805cbc00509f034187b024729c1da5dc02565085cab966acc9ce57cab932ab2202d2241248ec1801048f0a00d718dca631238b8080001a3592db5eb54d01136b807a9b0590da422500699f5d519c4fe6e2a9a03c0468bd03a6d20aa4bec735b64364f003153c7d0323442cb59335d64c063563a4b5a369d8fc14bedca007c38990bc4c2409c4072885968866bac5c076ac805a8a791884e7e5b079771c18a19801f5fb9572ee003edf0e2642f1309027101ca2165ac99ae526031ab2025ae9e4ef17a1400fb7c38990bf5c261204e728a1ee8c7ac8460076b08daa81169edb2e113189bb27003ede4b8,
  0x10182002152902e8cd37028d486c0890814696a8fd4a415497d8e6b6c86c9e170429e1e55190181c0062af5180c46804123905d18880b519c48eac0f01134190e9b53b013e44920e55807592db71a75669434044740936b749eb31ea6198fd20aa4d6d90d93c922f5a8d40c0e1ca71f3297007000c55e261182f0621046d99135e3cf61437048f35d36d684a0613d66cc7ebd5162e60b56eb078626832df9427602fcab3e55c9955af54a900b912768f200f8148d68828a4435203488616734deaa20d408387e0a285ed018c1f5e2b2a28f51a9f2e9ecae1401865084d5c0146ee212905526b6c86c9e170429e1e55192d46ae51c0181c007031438b3663f09c0c25ad1b4246ec79ac236cb05ab7583c3000f86f2f1368c260b9820718a185a7b6007c4c065fc6c527f5c5bc5683129e800d95e26d182e60a1861636007d7f1b5b9d5716f100144a7a6c08daf1e6e091e6ba6dad094fc6add60f0c119cd341917bf53b015ea9520176fca07c0a46b45f95921a901a447cab932ab048e5441a224ed4243479008e3a05149a69b66a6082a935b64aa32028ddc425728e00c0e4f97428030ca102e0853c3c00e0628f51b0829d219f5d81994fe592fb1c364f2a8c80a3771095ca380303800e062865080106910123c51068a00d509c0a6670e0103e6e3f1193e5d3d95c364f2a8c80c0e003498a1505149e8d0111f028cfae97d8e1b27801a4c53f1e88c1f5ea117e5c1601c627d15155ee6117a2194bb6cc96102b82cbdb72683c3046735bc09f0294d065194647901fab04eab414017dca89ab82402d325b068f9c42523948a80d708d8a230228b40400028d1641d58bc0f4143ebd1a02272a79a69b5aa54788d60a9d22a1210287ea2049093c4629d219f5d81995465f3f964300e20aa4bec70d93c00c5030380e313e8be9e2a9bbce402740b5046d78f37048df5b0b50e4e9a32042cd4c001c0da6c3296c8e220f418bb6a9a2c8bc0da64b6cb4bb8c6e47170e81204003e652394e00c6ce046a8cbecfae9fcb25f6386c9ec7882a19e87238601c09212454242050fd449e231055200628f00c8d39889769a0c828029d56834764805914a0992d91ca44154a8cbe53a440cca09210bd803f512788cc7882a19e8723b3eba7f2c8601c1b2797d8e0070314780646a3499687bc89bf1f6c141c825718dc08007cab8062d63c4150cf4391c00e0671788a3c170640c50b21a6b8cb442fd0a0067318bc3e1e0bd80ee5ea11701e1601d7680189f4545526a35ee6163c4150cf4391d22a160a9c840a1fa89325b23948a74867d74364f81994fe592fb1c12424f1196f024651882a95197c300e003818a3c1708816065d81c5a8a18a25e4286604deabb65ac800f667318bc4d1e0b91a845e07c58075f971b32218a3000f7602885c2205984020d1d82e8c4805a35fe4555801449923100105b0612d744f5b3c850de123d642dd8f35846d54089a6ed992c20570597b6e4d07863e0529a0ca3c80fd582755a0a00920160d1f1145a548400800fb950146ee212b9490472900204f6703396c98481f8bc52260b854080315502269bb5046d992c2057078623c809a0c828029d56834764805c165e45,
  0x14c240a850270c032130ca6e18997fc18568ca0a74e9059189d0224b1b5046d78f370490998b7e50fc09b66c4f35d36d684a063ee544d5c3881cb78d40cca919f28cbe3f5430840c7882a19e8723b141000703417cbd3f150a04e1806414040dab9f0292250d8f105433d0e47003f1f4f2702f96c902a140601909d2c4f825cc0d1c1746b99ab2025ae9e54322d99fb2b038e1c82548cf9465f1faa1842063c4150cf4391d6f1a6282000e2702f97a54280c0320a02039aabc0d9a0223a049b5c03d4db4810394e380386b6c8018a081540630ff5eac83a5006ac5e053a41e88d03329fcb21801854a45f6386c9e170429e1e55192d46a060702e8c8d0990552a32203108006931410590c00cfc460a949a6e036044d2db640859a1b3dbc1601d71a75969759a50d6d90b8214f0f5a8d40c0e05d191a1320aa546440621000c55e0ec361e5dc716e7e6007c4c065fa14527c1701c5a8a7938456836c08dab1d6ead5b4ec260309eb318a2496b75cc0d1c174684d224106211af24830ae13317e0a5f6af2302c8aab248bc0c0e7cca5c01c82c2d301b003899ac55e06d664e72b3042c96daf5aae34eb2d2e68088e8126d700f536d22905006190d9adb2170429e1e394e3e652e00e244820ba3234264154a8c880c420018a980dacc9ce56604d92db5eb55c69d65a5d9f5d3404474093fbd4dae01ea6da4520a00c321b05a358eaa2102932ff1fa7c82a92fb1cd6d90d93c2e0853c3c729c7cca5c01c489041884003151a130daf5aae34e9a0223a049b5c03d4db488c7b782c03ab38c40054ff5e9401a53a440cca7f2c97d8e6b6c86c9e55192d46a06070e538f994b80389120831080062a60321b0daf5aae34e9a0223a049b5c03d4db488c7b782c03ab38c4005503329fcb21801854baff5ea78345006a8486531e9adb2170429e1e55192d46a06070e538f994b80389120a8c880c420018a9805a3436bd6ab8d3a68088e8126d700f536d2231ede0b00eace3100153fd7b03329fcb2500686006915094c7a152e908140a00a79a2997f8fd3e091fa310841549adb2170429e1e55192d46a06070e538f994b8038006283109786a3f19ae483c30fa6d4d06438044ec043e714805d4546479001401048e4880b23b8d32c517a117a8d20aa4364f248bc0c0e25addf3297007000c546031089459074740958c487a9835b656a3503038729c7007000cd629f1c8b327395982164b6dc69d65a5cd0111d024dae01ea6da4520a00c326581520a40d48c04a23c4e06410014dab0163a20aa4bec735b64364f0b8214f0f2a8c80c0e1ca71f329700717a8d4cb145e840031518470638c46d970b563add5abcd14da76130182c0393d663144b3042c96db8d3acb4b9a0223a049b5c03d4db48a41401864cad79240a9106159481b099894478fc1482002fb5782c744605c1616455597d8e6b6c86c9e170429e1e49179546406070e5384b5bbe652e00e0018a99170318a7e130196d7d15a0c4a7a6c08dab1d6bdedb4ec84cc5f8297dabd36ac71a748c0b1d0248aab5dc709eb31ea6130846007d98fd5fa14527c35b64922f03038729c7cca5c01c5ea3400c5460bc1884a41481b03329447818,
  0x17a80200d3501f0780b0d844d6dc34b5594215e07d9a8960a186013003e1bcc85f2611c6c26070226b6e1a5aaca10af03ecd44b050c3009b7e504d5c3f2b2e212b8538c94b39470f95726556380481800449d8ed28051a00c60bf532c83a500690014b58c9557e435540854c6103fd98c363170363f51024846d702c5e07a0a1fdea471d14c7a8f2031410008034d3e7c1e02c36136bdd9e68a139ec580717a21942166acc9c0c258716e46003e1bcc85f2611c4c1804c42cd59b2d104e060b9824b0e26832314327602c00fa402ebd8d23604007c37990be5ba611c4c230653b014db05201746c096c136bdd9e68a139ec580717a21942166acc9c0c2587062866007d7ea62002886aa6308186d85eb54d01b6fca09ab87e565c42570a719296728e1f2ae4caac700903000893b1da500a34018c1641d280356b192a9a2045368b283d552f03cc2cb36b80366c58bc0f4143fbd48e3a298f51e40049087ea26282000d34f9f0b83c0586c46d93d356ea2402c1e182339a68329d80a402e8d81084eab609b5e3cdc123cd74db5a001f0de5f2611c4b1807046d93d356ea2402c1e182339a68329d80a402e8d81084eab609b5e3cdc123cd74db5a128184f598c512bf6b332806a08801f0de682611c6c34130721b862683306baa74e8d411892c6d9b1001f0f26f3597cb64c0c0266f4f06834535090ca63d05038bc0f2eb19842063c4150cf4391e06655197cc2cb6282000d31e064280ec28e680cd0db8c26b78d2f03ec15390814b981905468e0ba82bc8d1f9f2aa1a02020021f340347c5407116cc071aad03ab30e2467ca32f8fd501d3534594bf6b1a822696c1b5c0515eac62efe154059a5e079758cc21031e20a867a1c8e6165c0ccac504001a63c0c850140ea135ac6fd763cd74db5a1284c26a593d663144894ee2b402e83cb78d2e60600713357cbd47a30881b0306e50de123f284dd8f35ac6f35d36d684a0613d663144b32803804935703b4e894ee2b402e83c0071b417cb85b230d0441e04c26b781265fe8ca22f4364f598c512cca00e0123b4eb881ce11b0080005189481a7f7ab4594bf6b1a822696c1b5c0515ea467ca32f8fd50071aad03ab30e2c62efe154059a5e079758cc21031e20a867a1c8e6165c0ccac504001a6541e064140e74b564039a03ca7ecd44b050c30073f656e412a8cbe696c3459445b33846c02000146252069457a071aad03ab30e2c62efe154059a5e079758cc21031e20a867a1c8e6165c0ccac504001c4d32a0f0320a07399ab2025ae9e567235616f02048fd19445e8397ed635044d2d836b81233e5197c7ea8028c4a40d28af5fc2a80b34bc0f2eb19842063c4150cf4391cc2cb81995fb2b720958a0800389c0d32a110601905039ccd59012d74f2b391ab245b33f656071c3904ae309ade04997f8247e8ca22f4364f598c512553433280e14e07aaa38049f5e23b4a014687f7ab4594bf6b1a822696c1b5c0515ebf85501669781e5d63185970332a467ca32f8fd50c21031e20a867a1c8ec504001a6b31e064141c86268330615a74e90591892c6d411b5e3cdc1242662df943f026d9b13cd74db5a12818fb95135700071b817cb6,
  0x12a50db36218cfc0f4559bc5fb2b72095c69d1d025233e5197c7ea8610818f105433d0e476282000f2703417cb63e9a0a0441e0e0320a0d9d1387979ae9b6b4250304a7727acc62895d079994064a5973031c0251c847dca89ab81da75c4c770b140acb48a34ab6b68b7cd4115bc68d2d51fa95784f5f918161b58bc0366c3d052026450978fa580b00c320e3fbd4dae00034c78140752c4f8218db096ba79365af4215a004a77288c08a2d5d07804005cc0dfb2b038e11c17720951ac734b556f1a70b140acb8099000e2682f97ab04815078170531ec6319f801e4e06b3417cb6340f048d91540e32ff5ead03a5006acc68531880200b02a015967418cfde6a9288c1b7267c0a538197dabd36ac234e004007ecac0e3872095c2c5048fd32ff00389a0be5b2c11a682a0f02e0a0231c3ab34a2d46a3a0481800394e00c6c0070ac0780462b988b667ecac0e3825ae9ab20003cdcae246950a00a022a5744a063c9084f598c512cca038538c94b0e0124d5c0ed3abf232de34d16f9a822696a9b5c0997f924760c008247e8c0ba451a3f52af09e1b361e8287f7a82c370132284bc7d2c001c6d34715078174219ca40d0e010a23c0f9c41001514f81a4100244a83e0d0291b2f7c1d6082b4c9ca1361100151f5f83c9046796b58cdae03e9618a08003c9c6e069b217cb64e15060240b9e452f997bf6510415b784907923763cd6b1c261a253a001f4f26d2f96c9d181d0e824b1a7032d79226d5906159181705979155d09b0be0ea6d701f4b0c504001e4e37034d90be5b2611c54240c02e844b0e012c8290ed3ae246b54f02002894e909b0a7032e11b3ed5e9b560080046058146245b31481a515ebf855038c81c6ab40eacd08233b23d40551f12476b80f100140c00ade04997f8fd3e091fa309ebb8e10d4e31433003e6d702c5e07a0a1fdeabf2302c370132284bc7d2c314100069af0781727c91ad63830ade6ba82cbc94e67c0a5fb2b720956f0200421f4e2703517c8d2a11060240223574f2b1929ccd792354f106158800b0597894e8f814a7032fb57a6d58451691a7002003f656071c3904ae329426c2e14e3252c38048ed28051a1b5c03143265fe491d9547c0c008247e8f50100143f4f90d4e233b2e03cb7812309ebb8e3003ebf2302c370132284bc7d2c314100069af1663c0ba1042cd59b2db84e061a8a44b5d3cac6253a27032d79226d5906159181705979155cf83a9357031433003e008438d90be5e2d9308e36120a5287e0a5bc1c26ae1f72a003e1c6c85f2611c6c3aacd98fd270305c0725ae85a8a003cd786a260c0a42a81afdfecc2a034b80f288f0be6a2999c10010e4cc1b3a30b2d425e8099086a76007d7e466282000d35e2302e0a278aa06bf7fb30a80d2e03ca23c2f9a8a66704004393306ce91a9f1f02886aa6308186d85eb54d01135b5882a630b2cdae05097a02646282000d35f85c14460ca76029b60a402ebd52a35a23e051054c2f42af838df9413570fcacb884ae14e3252ce51c3e55c99558e0120600112763b4a01468091e00c60b20e9401ab58c9557f02153fd985caa90d481f3883488a20d27c368f2014c7a471d1b5c0b1781e8287f,
  0x10d82c0ac5040017eb01e0500878069457a53a43f8541b37c04c89e2685806192c9f8f303671801e5d63001c0ce619f0bc54200500880a406cd852841e82800813819c7e3e178a8043c996042a0c3da0318504f16545060040c00048f0063028034aa77299853ea246a7dfecc0d9a47c0a2e544c2c821aa9a60e70b14faf46806c160520a998a080031d7eb01e05008782f86006a20d05cc8a138400541c0240d7e1f34001fc9e2a86828770d285eca338864ca1e0240a901d3397d947d7a001a29e29868c2194ec0536c14805d1a9f1f02882a617a157ad55f1d4d01136b6886aa6308186c62e03cc2ce810a89ab86fca1febd71095f95928035ca382a8c80c007cab932ab048e4062d2201602640b00c327947900a63d238e9a60e70b14beca35b7d9f543ebd192961c024769a6806d8a08002c07814058100a0c25ae89eb6790a1bc247ac85bb1e6b08db325840ae0b2f6dc99f0297dca9c4256a9e1ca4810015ee6115a004a7783c3046735d07934195bc09325b4605c124251a9122a14f13485515cc6c82a65f209842026ac85e8863b6982d7654e4d88f34d48bacc7f0a9fab04eab606bf0f9a01a3e2402ca93b238e91e400c9e58a0800401c0d268b38883c058100a81134dda8236ca11af217a0a1e6ba250309eb97220a0f0c4d06532725bc69ee8c159f5781f1856c9ab2654e400fc703459cc6602f9388e34110780c414be082b7c5a6132500419e4e56ca1046d74135502286189a6ed992c20570597be052fb953884a5f650acfa30ad8020cfc72381a2ce632f96c8e34110780c4130dcaea6c9e84805149fc46765c4d486a14805d1aff109c8beca003f1a2ce632f97a99471a0787261b95d4d93d0900a293f88cecb89a90d42900ba35fe2139260aab78d2f03ebf2793564c16bbf5609d56b2a726c4792016696c1758c45168bd80c21000800c78807cd007190fd4409212a19e5484278348723c0ccaa32f9fcb25f6511c74531ea3c80a121b14100070349a2ce1e06416043ccbe082b7c5a213256fc7db0ea721e4527f5c079770483c3120554d064beca298f49ab2654e4567d7ba30615b34b6184206282001027e381a2ce632f96c9c4c1f8782e058200c5597c1056f814c264afb953628ee21297d94531ea3c80696c30840c5040020d027e391c0d1673197c7e1e02cf2557b9845680119cd741e4d0656f0248a85325b4651885515cc6c82a6238e8a63d049093c1a5090d8a0800409c0d2673017ea24e1f8bc5c260b81606279a03d5e2a4ed42430506c8a2d010000f450c00d66f10b960f95434b78729967089a60e70b1400d0580f028040d9191974793119add36045731b35b585e855f06d969727ae5c82571a747409288c0040003d1566f100381a07d340f070190501036a0205391c1746c084e7e5b06de64f71a747409228b4a230010000f4559bc5233e5197c7ea8610818f105433d0e476282000e0682f8fa681e0e0320a0206c3ec153af69631b61081427c12e60641502382e8d2312d74e4129145a5118008000079b89c0d05f240d03e1e0280c04278f818012a2a4123f003cdcae24694014042350856806b08d741e6ade573034705d1a3f040041a3e,
  0x12da709ea3522454242a8ae63641532f88c0a0091c5c07190347c5f651fde4b40eac6aeb31a3f656c16b9b11e1f340bd10f35d128184d5932a7269a913d72e412b853838048ed34d01133de7035f9506ad30738c6e0402b1410003e17078140411a029c2aa409099392de34f7460acfabc0f8c2b6471701c647f792d03ab1abacc68fd95b904ae14e0e0123b4d38c6e0402b1d90600797d94c16b9b11e1f340bd104d5932a7269a934044cf79c0d7ed30723c800a008347c541ab1410005f1f0b83c0a0208d366755cc2ce5832e042a809902c030c8d4fa1b7faf4366628035a60e298c408050015078141aa097e4f4790014014eab41a3b2402dfb2b60b5c9ab222941c82536045953917b01c29c34b60bac61faa07009038d5842035b7c769a5a0758f106808962f05433cbe5367bccf4144391e06655197cfe59238b96634718dc123c3e86c3666298c40805698398a080014478190a0d4a65eaec0cca7f2cb38441801b45e8172c001a47d29068281b3306aba500697d9a535f4005503329fcb2180185cb07c0db3844d14d154643a0481800ff8b8e5260319ac00ad30700078140201516f4140b80ef75e0c4fa4e760a80cf39036e3a2740b5046d93d0a4fe24beae26ab78d35ef62da82f03f0998b35bac16bbf0526cc0bed5e9b562eefc4605a347e451cafea2080090d480d2202c7aa20d1481a9f37944cca12f06a6c16019859c192cc09e67e0a1ede0491795464e34ebe652e0a2acd28060000c665d649a5bcce11345343a048e526b002b4c1cc504000f83c0a010367981994fe590c00c2e052aa359f543ebd0beca6806dc2c5002c0781402015589a0c91ab09d869155d08293e0eae2230c50cc00faf5aa8f501a02240051b5b4435531840b781265fec363232785c07984d61e40124760c008fd441b37824849e3b284bcd3073858a5f651adbe7d7a3252c38048ed34d00d82c0abf3c1551ac504001603c0b850080593368e8f814a7032f3233ed5e9b5614460469c00800fd9581c70e412a65feb781001c4e05f234a8300b8281004231497ad547a80d01120028dada21aa98c205bc0932ff84d8186c6464f0b80f71094c2ce728e2042a03001febd018c0a00d2999c38045097a0264248ed8a0800381a4c85f1f0d45e2a0f83c1a0b83408803d3604624beb5ef69b5611817099892560d540bf1042603276d4293f88cec8f502e26ab78d10100bc0fb08402b3eb05aec7640c2b66c479801e6948174d21a30aeefc5206a347e511e11472080090d481f3883488a20d3858a5f6533ea87d7a340360b02afcf05546b141000582813c3c0a010ec7a6c08c497d6bded36ac2302e133124ac1aa817e2084c064eda8527f119d91ea05c4d56f1a20135781f61080567d60b5d8ec81856cd88f3003cd3525ddf8bacc21a91fc2a5106a0264509782c030ca113e42468fc8a2d04004040081afc3e68068f80e3269839c2c52fb299f543ebd1a01b058157e786282000b02a8f02804468103a700d9b1401a3d051465f3f964009e3e078328436068087a0a074e07f2ca80341826a7c8408008347c544007cd6a3521801e42051758c3f5430840c73c1054ce16297d94cfaa1f5e8d0,
  0x12011c740a0083488091e288345006a85ec5330af5aa555f86cd26808c08545c479adbf018c34044b269b8538cf4cb252c3804935703b4e8146e9f2ebfcc619239b5b4c61030e1ca4472180457288cc9c0f22b9cc01f3734dea7e0a1f4247b2b8500ac504001c63c0aa71c1451c0240c001da740a377105406122a9a03c040d95966f10e9b5fe6361c39488e43008ae51199381e45739802805001f478125711016f80c24482491da64b60c0082478500694c6247170100007a2b853838048ed2eca0a82c86bd528f8144151a8034a338a7cba4355318400309154d01e0206cacc3872911c860115ca2332703c8ae730074dab378bfcc61402b141000711f4781520a401c0c00a6556091c9101647133d516293e0b80e31433003ebbbf2fdac6a089a5b62d43b202cf99492d6ee0a29245e06000142a6d6d02c868d4faf54a3e0510546a00d28ce29f2e90d54c61000c245534078081b2b30e1ca4472180457288cc9c0f22b9cc01d36acde2ff318500ac504001c4ca3e8f02abc7b0a09cec79c81b71d6a08db21e6bdee13317e0a5f6af4dab000f87a389748c238a04c7e130196d7d15a0c4a7a00365749a460a03c7c140185c07139f85a8a5b5f5e4e115a0c4a7a6c08daf7b5dc11201e6ac75b4ec84cc5f8297dabd36ac2302c8a166ead4980c27acc628966084164346a7d7aa51f02882a3003e1c4ca642849448210583cb73f2eefc26032fd0a293e0b80e2d453c9c22b41b6046d792418570585a61cab9772353ebd528f81400843e1c4dc6a321204e21100601e20a41ca0c00a6556091c801f0e2642f09c45200282cb327395982164b6cd00e7cab8880b48904923b4c96c1801048f0a00d298c48e2e5ea947c0a21aa800e26531d4454200280a157613d78fc14bd850fb983ce40db8ec19a4d411b65062a033d516293e0b80e2da835ef6cd0709cfcb60f0c50cc00faeefcbf6b1a8226d6d2e5dcbd52c261a9c0ca6e008e0ba353e3e0510d54007c3898e98481a0800e1540e33015f2d03a5206ac4665118001fcb22a00c24010690412394805c880b47c008eac4d604922f21aa8dada1ca64bac96282000cf63ac9180a0384052fb313f5d8f39036e3ad47593d66b977001f0e266af13090200981c2c87bee16e742054dc1241bdce2e24405916d439928cc1009008cad086cb4224c3b309dc2778925db143abb5553207914ae5131951025a002182a026b2f83e6a08af6966d6e8c51227133330a4bc02e606c153a382e42052467c9db88fd508d68916ccc2100e532a32f905460b21b1d24694827cde5133338441801a82bc1a0db45e8172c1f08c1f340347c07191506a531891c5c0402b4c1cc504000781402c418c205433d86c64391cb8460c00c12420b9913c77800a9fe480d9b0f4d31c024769a680899ef36983966340201606bf2a0d58a08001f07814231343284209213b714f9091a3f228e410466108182d763b20d88f3003cd3522eb30a2bd238b80e32068f83e682fb29fb2b72095c29c1c024769a680899ef381afca83569839c637020158a08003fcf83c0a12104bf5323d40e14e0e0123b4d001f8d167319809c34110823c061215cf81491016fb779255a99,
  0x182cbdb72683c3203187c0a5341959535fab04eab606bf038c8900b2a4ec8e3a05004123f4cbfd6f02028ddf72a710951ea05fa999a101e0158a0869849ca15003811a44208303c7d154dc600713a045e886a08d94bb6cc96102b82cbdb7267c0a5f72a710960f0c708d9341901001fab04eab40e322402ca93b238e91ea00500480d15bc0932ff048fd1806228900a345907563177f0aa063116d417f5121a901a440f9b9441a3f052026450978fa580b00c321834d493e6f3d9b0ba69289987805728556a0966841a61262820001b0a0603ce103114480046170a0420f03008060694c7a5519028020600024720316800a04506010481e6c08e0b2f6dc99f0297e89d1f03149fd71355bc69781f60b5cd88f68500702c16d40d3525ddf97f516ad4df72a710958a0866841ca151e015a61200381185c221083c0c0f0a1eebc7aa2c9c0c1701c9ab5189f5b82415019e7206dc744e816a09c527f5c4d5781f6fca182d77e0a4d97f7dabd36ac2302c8a3904004163d29034aa32248bc0c007cca496b71ca70063616d40d3525ddf97f5162821a6126684000e146170a042060100c287baf1ea8b270305c0726ad4627d6e090540679c81b71d13a05a827149fd71355e07dbf2860b5df829365fdf6af4dab08c0b248bc0c007cca496b7018d9c02c5ddf91a3f228e4734004005a2ca058f40a312f03ca40d30b38aabf16d417f5134d498a0866841a6120040cb85021030622347c0db21e82cbdb7267c0a5fa27149fd71355bc69781f60b5cd8267dca9ab53710945b5034d49777e5fd458a081e015ca15698499a1000381185c22108700c164320c2b4d07a132500411b2ba460a03cba790a0940c7ba309eb61801dbc2417a21eb216ec7994bb6b08c9ab87109478057285400e06d361a8b647110580c1188daf7b6c87936ac2302e133124ac000fd6a2e918441409d589abd11817099892560fc14be44cdf5b12d624e9a32042cbbe356a6fb953884ac5040f00acd083942a0070230d85c22108702686418569abd4264ad811b5e3cdc124165edb9312d62c810b2ef8c50433420007cb79a88c3617084381312d1c1746b440800705341a3e038c8a80d29afa002a48cf9ff17018cc7ea858075842020a8c164359bc58f1050068f8145433d0e4781995465f3f964a2663d9b13e6f1e0156a0962820001b0c8611c860139cc057288cc9c0f2280148150b2787805003942a9b1e01400d30926078050033420951e01400b50486942a351910800a060047e9f048fd1810058f4a40d28998353667089a29a59a5074091ca71c025728e0aa3203059c61569bd4fc143e848c2c821aa98c2061c39488e43009ce604f974f6572b944664e07914280562820003c02a4808000d4d8063367089601d68a6966941d024721630b218c2061c39488e43008ae51199381e45739816af269bd4fc143e848f6570a0158a08000f00c160694cc2555f944601b34c085402001711f018c01468d0112c9a6cf4ca7cbaff319b5b4c61030e1ca4472180457288cc9c0f22b9cc01f3734dea7e0a1f4247b2b8500ac504000783903058329d80a6d82900ba35a241530bd0abe3ab7e50f95726556fcac912768f,
  0x19b1f4da1c0206ccc500694c7a0a0087ce20d2228834bf53285468f5010014997f8fd3e091fb34206d0db4c24610c154009f0310c2c00468256e4a063804a4f5b38ceade0e1b436e50a801f0c85f2611c4c04a997c1c2034532ff460011e400500412206fad89c0c26ac9942164b6cd01135b7da0227cca496b767b25c14d2e03d67182fb36002a81afc1a3e038c8da1b4f8199a1069848780530861fe070015401014e06520174db0533077cca48e2e718dc0800018cd601d17bf57ad56fad89c0c26ac9942164b6cd01135b7da02267b24b80f2fb3496b7705356718800aa06bf038c91e40050041220068f99a101e015fe073686da612308616a0900230aa000ca6d829983a76e28d1f94478f99491c5ce31b810000319ac03a2f7eaf5aadf5b138184d5932842c96d9a0226b6fb4044cf649701e5f6692d6ee0a6ace31001540d7e0719334203c02bfc0e6d0db4c24610c2d412002a82440da63050006d0db218c140018430aa6305000430b0818a086180c00c60a43948030030c06474300800190105828030029006020a00c00860118c2803003fc0e5d0a00c009f030041242059013c1a4705d46a448a8484062eb31fc2a80c600a34590754270588cca2300e010041481afc3e68068f8a8034681c36185a824001401b0534197cab932ab224edbf28028ddf93871095c2134ec052017479008e3a050041b3c50bd82c030c88c121f26ac9942117bf592db5eb54d0113ebd0d6df54c40dada30b21a022630819ec961b18b81b0d8611a07728558a08698499a1000150280360b7d6c9a0c938189909be6524b5ba7602900ba3c800070af11854260b8161367a1c8e00540644661290353e42288f000d12a068121f1bb8a0e049d91c744b5bbe6524555b34200070af1328c2a0b816135b13818de0993564314332842c00fb25b6bd6aafd4c8f501a02240051adbe6d6d10d54d01131840cf64b0d8c5c0d95428f99492d6e031b3800e997f8fd3ecd0834c24c5040011a140380c2e640c966002a3f051ff173dbc1601d3e9b566340e010080081afc3e68038c836185a82400550a008287d1817055375f5404e7b1601db325840ae0b2f6dc9a0f0c119cdf0294d065fab04eab4900b479008e3a228b41401010001a3e038c8a81b34b60bac6610818eaa51a90840a20891f72a028ddc425048fc7e9f4cbfd6f02668418a087285400e0468500f37159f44e811801da82317a2194bb1e01400e06d3616c8e220b018076d9a022c83a9adbe6d6d34044c61033d92c36317036551901800f95700c5a44122fd4c8f50265fe051bb884ad30931410e50a801c08d20850485264b6d7ad534044d6df36b69a022630819ec961b18b81b84c3538194dab08c0b2a8f8923b0607932ff5bc09c42547a817ea6698498a087285400e0469108214120aa066580af830032906c2e583e091ff173dbc1601d5989c3618698496a0900170a8140d9902c03800a8325981b38fc14300903618003f8f87a2e050480d28af4a6677f0a8380481b383e6b3009203183ebc400b32e150342765340445e07b3e6cd309000f8602e0684937159f44e811801da82317a205b50652ecd3526cc94bacc840adfc2a,
  0xb049a025e80d1a097c8285e086f801340100000329d02a6402004d00650fc00001be005591002004c806b2550011c0c09023840e0505801f8009d954000a008141600220046ee2058000a0b12b942ae103801c40b80a400a004e814268d0495400bd018bc100a0093404007081c2e8d04a3c0e00480143e1b0295400d00200012045932804002680910ca010005e082002802004781c740a008008e06349700c000d81444d30933c0a006801042cd083240800650080468008001401a934c24c5041a002002e019bc68008019e056d9a0020064811aa68008017a030d28ce2a121878080a0086ccc091e140620d01c08550166874d45e0797592ce11345be6a08a7c0c430b3fc0e610c34c246d0d800d00155a601c4405b8e544757be8069b80105468e0ba8274912092476f905318288d0490c2c003403406916ad4e133170dfdf8291cd0096b16408596dc2eb259c2268b7cd411628211a096180c780521858da1b7c829a6126684000fa4d1a006262eb24734067089a2df35044d20205cec0a3771095c32922ab91a093686c861666841a6122a801ca15003e4153c0600542f60487cfaf40d9a5a0222e5499ede308618a08698491a090c808aa00001a414020f3865245573e0124d5932842c96d9a0226b6fb4044cf]

theorem accepted : checkW (cnfC 3 45 E0) fk 9 words = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_27540

open PEqualNP.Outside.L_lib_27540 PEqualNP.Outside.L_lib_27540.Chk in
theorem PEqualNP.Outside.L_lib_27540 :
    ∀ (E : List (ℕ × ℕ)),
  E = [(0, 11), (0, 13), (0, 29), (0, 37), (1, 11), (1, 13), (1, 23), (1, 26), (2, 3), (2, 18), (2, 39), (3, 8), (3, 14), (3, 16), (3, 20), (3, 21), (3, 26), (3, 38), (3, 42), (4, 13), (4, 15), (4, 20), (4, 26), (5, 25), (5, 30), (5, 35), (6, 7), (6, 30), (6, 35), (7, 31), (7, 33), (7, 40), (8, 28), (8, 44), (9, 29), (9, 33), (9, 34), (9, 37), (10, 23), (10, 26), (10, 31), (10, 32), (11, 25), (11, 41), (12, 33), (12, 36), (12, 37), (12, 40), (13, 42), (14, 19), (14, 39), (15, 32), (15, 34), (15, 42), (16, 19), (16, 22), (17, 31), (17, 32), (17, 33), (17, 34), (18, 22), (18, 27), (18, 44), (19, 24), (19, 28), (20, 29), (20, 34), (21, 22), (21, 44), (22, 24), (23, 25), (23, 30), (24, 27), (24, 38), (25, 43), (27, 32), (28, 38), (28, 39), (29, 42), (30, 31), (35, 36), (35, 40), (35, 43), (36, 41), (37, 41), (39, 44), (41, 43)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE
  subst hE
  rintro ⟨col, hcol⟩
  exact checkW_sound _ fk 9 words accepted (col_sat 3 45 (by decide) E0 col hcol)
