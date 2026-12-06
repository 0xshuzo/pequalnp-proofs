import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27394.Chk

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

end PEqualNP.Outside.L_lib_27394.Chk

namespace PEqualNP.Outside.L_lib_27394
open PEqualNP.Outside.L_lib_27394.Chk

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

def E0 : List (ℕ × ℕ) := [(0, 10), (0, 13), (0, 14), (0, 15), (1, 4), (1, 12), (1, 17), (1, 22), (2, 16), (2, 30), (3, 5), (3, 20), (3, 30), (4, 8), (4, 10), (4, 23), (5, 18), (5, 24), (5, 31), (6, 11), (6, 17), (6, 22), (6, 27), (7, 27), (7, 29), (7, 30), (8, 13), (8, 15), (8, 17), (9, 20), (9, 29), (9, 30), (10, 12), (10, 26), (11, 19), (11, 24), (11, 31), (12, 13), (12, 28), (13, 23), (14, 18), (14, 25), (14, 26), (15, 25), (15, 32), (16, 30), (17, 32), (18, 20), (18, 21), (19, 27), (19, 30), (20, 25), (21, 24), (21, 26), (21, 28), (22, 24), (22, 28), (23, 26), (23, 28), (25, 29), (27, 32), (29, 32), (30, 31)]

def fk : List ℕ := [1,  2,  0,  3,  4,  5,  6,  7,  8,  9,  10,  11,  12,  13,  14,  15,  0,  16,  17,  18,  19,  20,  21,  22,  23,  24,  25,  26,  27,  28,  29,  30,  31,  32,  33,  34,  35,  36,  37,  38,  39,  40,  41,  42,  43,  44,  45,  46,  47,  48,  49,  50,  51,  52,  53,  54,  55,  0,  0,  0,  0,  0,  0,  56,  57,  58,  59,  60,  61,  62,  63,  64,  65,  66,  67,  68,  69,  70,  71,  72,  73,  74,  75,  76,  77,  78,  79,  80,  81,  82,  83,  84,  85,  86,  87,  88,  89,  90,  91,  92,  93,  94,  95,  96,  97,  98,  99,  100,  101,  102,  103,  104,  105,  106,  107,  108,  109,  110,  111,  112,  113,  114,  115,  116,  117,  118,  119,  120,  121,  122,  123,  124,  125,  126,  127,  128,  129,  130,  131,  132,  133,  134,  135,  136,  137,  138,  139,  140,  141,  142,  143,  144,  145,  146,  147,  148,  149,  150,  151,  152,  153,  154,  155,  156,  157,  158,  159,  160,  0,  0,  0,  161,  162,  163,  164,  165,  166,  167,  168,  169,  170,  171,  172,  173,  174,  175,  176,  177,  178,  179,  180,  181,  182,  183,  184,  185,  186,  187,  188,  189,  190,  191,  192,  193,  194,  195,  196,  197,  198,  199,  200,  201,  202,  203,  204,  205,  206,  207,  208,  209,  210,  211]

def words : List ℕ := [
  0x110b6400c12e8e04c08750041a30058b09c0b0e00c96790d90c7c09209f540184fad5001342ad12c1649aed0c1444afd06b95606956e657b1946c30f90920151b01d1e8f26a246a68293a000984a231147e381508432043a5cc4b45801569846228fc7021021cc430d00c3ed51f0243a47209e91c152602d22c627a355c1a56b9d56e625a20a00c00261288c451f8e0542910810e85aa00269e0c21568a13ea582c4004a8d86935d8fc86900aa18281a71a3d8a895fa0d720056a51188a29128840873b84dee22ca61401851b0d20154791c38034f9f036431f024827a2602c9e300f8b41801058d5101443af902b8002ad308c451f8e04a21021cc0a22a088e534905850054baf4565a00251164813394a62802918142b2d115048a0a249b6891a9345e0a008345a1e018748e8e0aa45868209a89c28d6221d7c815c2a834ad71a155072082bdb04b3c86c866f710f812591314c46411026534436e800fc702e9204c0802b9090900a878068d47074585006028025545034604e05a3d8a4d460015a522506810e36ea01c2af6c1bdc4591314c468d6b01000a33f13cf6071080c50994d000fc702e90c10dd0ba6d609d4b1f0245a069ed465748801307e37961c41342aa106de3904000a2401c0dc587087172775b8f474080a0087a720c8f000ba3f8e02ce0061552051442402a4a05a3d8a4d460015a8c29139b80c2aa40a28848054940b47b149a8c5606956df44af128164bad1081341b7902dd2c898a62346b580800519f89e7b0388484d920b715ed849930de49018a0005d10821b201068d8162f45050980b43af8968b002ad104e0437c1a574b96d269e0c1c820a15b1c54e005120cdc586f030a2882aa40940b480549a8c47b09581a5006156b84fad400ae51231025227375a6514706c8c8c0aa3d8a9161ab034a20c2ad709f5aa0026836da15b45b1381800a13e934f4051000c5093262bdb06f24800ba4110821b801058d41a30440509c0b43af8968b45af5541a4b0595ab94aacc00ae4920c98086d834ae972ca493c183804146b739aa000a0429b8b4da0b25d7a9559a28288209a1d7c815c2156eaa0d28830ad62a85848e0aa351c500614cd0891a955143403828024e6aa449037210345a1e01875b29f3e06c863e048ccd493262bdb06f24800ba422008410d90b25d68955e21026880a20d6c875f20570a00c2a834a361ab518900a930168d6b22c6c4f18030028f2382c5893262bdb06f2492cf29f3e000ba3f1087410d921868063e0487daa413d130164b4414018551210c420600015aea16114d1e1d23a382a8d6b2458c855d13d1a03140015e6e2e821b01038a9ce6934104cb40d40ad4ae974f061467e210247e430d00c3ed52c898822000281086e2707010056b8247e7921884940b030009a890288ca40c2a9a46c071a90438030fb5482d328a383646018a0666a00234ba4e04358164b3c9345e3e048280243228345a00271003e086a9a46c072a0306a412988c3803020003e4503884840920b4c364628a207e7946054940b47b149a8c018a0666a27a3522c6002bd5a5d6a1a06807290306e422a8903c03030003a44028800628199a8005d2810434d3,
  0x1589847408160187a781899800bb5a0e05cf9091fce47b1d0f01014010ecee171f001727c1c061f0123d8e8fee00a0082e3e5c0716ed05e07582510c8e448043ea90464a38040de912b034b2985006146b739aa1081340ac8424c490597e864aa0c8c0a5dab89281002792c823c96888387b8c4d00f043b0d66e299a0008d361746aef0187c841d160d80e0a008d4d00d18149d84e6b06c8c8c738e4e6755489caa09188ccd4b00da903268079701cb36729d966b5097d3c614f9b544a9662d59e0063b15d00b259e49e301f024180120910162c0e3a146c32d89caa24218852015030011e8f26a240a232939c0628199a9329a60ba832393992c480411bac42d900230e85d1c09810e774a2dca954191814454292502bc0e9e022bf689dd5a7f58ae1e29c0b9f1e89b4a9c5246e7a9601a815a95d2e9e0c284fa40048fdda0060289308c3a1c8b454210e064260e06010e873a2dca954191814454292502bc0e9e022bf689dd5ab8789f1e86e7aa056a9e0c284fa4004a8d863f21a402a1a71a3d8aac0d2adec5b7912d101d16140180a00abd1a5545034604e78225d0437780c50994d305d4191c9cc969727090082375885b200461d0ba521c09810e7051150a4940af03a7808afda27756ae1e27c7a1b9ea47298a00a2b2d22828875f2057000602ad308c441d0e45a210e04c1c0c3d812413e8fddaa06d28d6e8409a0d4e70080011880391b8b4420e3d42e9d58a6d2a7e091601a7b5195d22004c1f0de5a7a29d0413380410ab737a4544ed2b0347c092c89882200023100722d10838057982482201fbb4080051a640e2700230b6420e009e41c5d9e16e3d1e02028021d9c42e3b002e0fa380c3c5dcad6e0012c8c44174a44e043c0480600151d005721c5487c091ec747f7005004171f2e038b7682ed5cbc0e9e022bf431dd00460511504492a22c6c920b0a80a0c00a5578292c82c6a031426534c175064729727090082375885b2437780118893a174a43813021d0a43e048e0dd3d8e8fee00a0082e3e5c0716ed05dab9781d3c0457e863ba008c0a22a0892544905854054aaf05259443b95adc279ed82ea0c8e52e4e1201046eb10b64008c3a174a4431c09810ef59a502c8209a4d768153218286e6c22d80855d2b834ab6f8015896441749c087706956df56b709e7b210247eed46bb0a62320880080051a640e272d034b2952ba453417370413ab139a94fc123e9c4f63a1d02028021e9e0323f5d07172ad3b04512350e8b0f2810500490e557b001a36453ad6ed05e0757e504a934e24a0b8e006284ca6982ea001d0ba381308c10eb0aa3d849124280301e01a7cf81b21801448c1f871da8a2a0309cd628a38008d2e94810ec0a21d76892ca482c2802a5d082b2a121d6952680114742e8e04c23043ac061f21074583603828023534034605206139ac514706c8c8c74954480600015c8436e9fdc0bb571e02277401181403140ccd4994d05c7071252549a4542af03abf28305d400451d0ba481c09846087580c3e420e8b06c07050046a68068c0a40c27358a28e0d91918e945b94aa24030000ae421b74fee04a934e24a0b8e044045db489287129440628199a9329a,
  0x121b7439053fa94e41038928440412bf52b0837ba8666a4ca6842d90031d188a2e8e011042a122082a7e89df4b97c1f5487008304a27325864726f750018e5d1c09440fd2a0a80a48822e5f0c1288647227808a4b2975a0900884099f548232520dbc706ea8cfc4204904f43f21930161a01a05704b4593c601f16aa8340c00ab57e0b1aa20288784a5610af6c085b209830ccd459839bdd48b81235a66d510018e7e2e8e03905822f03abf82a35a68b810018ec05c17490381308208e921b74aa90389292015110111ec512939581a4b05956be49aec666a4ca6842d9002b9288c4521cfc5d0442414453f924a874738a9fa272c21828895e11d068d69a2e040063a54ba38044209a2202251d2216c89496551210c4209831c82006000760671490144c03140ccd4994d001188a3f1b8d85d2cc1c14492a1150a2a7eaf03a272c304a2860a09008895e11d062326a51d2098307606551210c4206001c5240513161c47f702edf2bf688bcca171f2e1d421249b544b56780c503335265348d69a2e0400639bcba387501c6a6e1b908d40f0f00cd2310d8ac006c19070130661a402aa27f23c8e412200118590e80a0638110102cea12945801d5fc157b042495054fd13c0cdaa246b4d17021092400c75c1bcba387505112bc438d128160439d26823a9fd2e4e22028480423a184650002fd188a2e92070261041432a554a9cbe74088b9f279571dd00ba0e11814b7681150aa9662d59e0063af570481c41186900aa89fc8f23904881c0187c8436038d4dc6a07961c4691886c567f70021d4bb6900c503335265340060a30de6c2e8e04c167530d2015513f91e472091038030d8ac10e9218840c0002898b0e23fb80aa690f908e24a0b8e06c07110112abc1a9b976d21294510143503d80fa43960d25536a880628199a9329a46b4d17021092400c75c1bcba3813c0df4c1802e47c231c059c07e711ba02bb7c8bcbe597f28d86900aa3c8e4122070061f2106c56360382002353702c64a60c9a81ea52d9a4aa4529099fa975e8acb40d1b1b544a9662d59e03140ccd4994d235a60063a2cba388112ce41012010e2a410becf8ff5fb4570fa60c0046fc41b788a520031d449637160702780a197cfb23028400424a1c4a51003052c441140008251c885f6187c2fda2005ca58f8441c089fe7c4f0607c09218840c0050a600a2600288b240013f9ce755482462a40c9a01ea72e1acac28029b544a966235a60063974702a133f414474312502be0e9e022bd681d558b60e2edf277550bcbea60ca94b645292a598b5678018ec05c0e04efa521c0207c7c1cc96191c89008237e085f66f7d1fdc0bf6885c7cb80e2edf2b7561d022797b9dd542f2fa9832a52d914a42602a5d7a2b2d0a4ac8a0a1a81e895fa0d72871a1a462ac0d02002af46834604e0592cf23e0496c4e4310818004d44814460b16148181c01954d21f210d80e3577905a6ab6227d82514706c8c6d512a598b56780c503335265340063a34ba386984d02b242aa12416390412a4d389280096411b846fc051250e4741b003a940b2f49e93260017c9622085f61851add42984204cb0e240a98009e4c208fc6f7d06d6674,
  0x116985601b0c8e566ce53b2d6ac912011881e3e3d13817119358f0c61a75329a1092528164da54b80e373692eb42c034c22a4204cb6f20300102b52ba5c06224f060a00c51b0caa8a219ed2015273711ec544afd06b9048d04e5849aeca6682f9ac00ad502310e350e012369048054a80c46b04a2224f0600400509f40a20204651ec5560695f17299a03a411a01c6e6c51a640e2730038b40d2ea68ae942ca4906a7048d156be002650e712f0ca347b210249cdc1fbb51b180e904a668002b544401a822328a27354a80c0f00ca28e0d9183a41299a0008d200d4111823068068c0a87daa8f61104faa00c27d6a8009a458c855d13d1a0057a89041c0445c30a16127d6a8e0aa0026916321574ae0d2b5b88d23068064f1807c5a005528904520e0362c061699062635b415681b1797d671253064880a5497492541501452563503d62cd52b28d2a0610798f14609443239120108e831193528164bad1081340a98f6a310925369b62a780092411bcd85f134540a2b2a0a61c48051160ab71e9dd5a2f3285004b87885c767c7a16d2c9c0ba658e3939ac036b389ad59ea9661ed460063b01346f230983114091f5e27f392e55a3c041da1c39868a00a2b2a1201445890ece8a9660018ec0599e88c260c44c247f391f5e23c042e5a2393b2f83ab682af50a2f310ece800602cd507a22862240b26a249e7b290308409288887e1f01440aa90480551e4720910390f258b8008c36158120488834b6272cc0c0c0000230ac1d0200a2009209e87e1f2602c040027a280e242a030a68f47055224821914a2670f00c65060d8ac962e00230d81c048121e113aaa4f28152064900a539708e53002a0ec4414c382277569e502b80e12014bb331160a30030bcc4b20dadcecb139ad59e47298b4bc7554a9032a72e2a5980063b00722986944480460414464d2202928e524a04f0113bab5701c5d99860063aaa45a5e520654e5c2394c5005179884e555906cd00f5b9d96273358c8710215968150a4541042d904c183b0c199a8daa254b316acf0031d18882ec3038bb1fae5a218012f9f6151b88008237e09496836f1c820715205c766f711f0247f58a702e9b642c83645292dcecb1399ece026028e204975e8acb4292b228286a07a8d86871a1a462900a822145981a3c8e0b161b544b56780c50994d0018e8c441743b0c83a402a5981a3c8e1c8302214ad5f82c6a6d5100c5033350018e8c449c0dc5d858d818014541000c7461741408852e1541a403855ec651b0c00ac489c0dc5883840e2a437b88f8123fac538174db21641b589ccf6701c3f4424c490592e4e3992d6acf4ca6800c74a174b0257e87172ad5d998ec1118018eaa91697948195397050053ca045654240288b0513961825143050480444af08e831193528e92a8900c0002898b0e23739886dd38a90f8123fac538174db205e625906d6e76589ccf6701c41042d954b316acf018a0666a4ca6800c746228ba08820654eaa52978ec1116018f2ae18999741c5cb457c1d5ea14ea7f003016ca8228ba0b094a9350c141101112bf1292d581a390415ed810b6556e621b75329a00231147e381b8ba087324120152a3a51e47,
  0x10a4b038b7322e55a2c031d8222f311e55631302c836a80cac59aa5653083cc54f1781cb564985389c0baed0a998f2fca00063299347435170902611cac020988a35820d1695c4a9e0c078060200284fa1d22014404094a8d32071386c800056200d85b1982a54030e91c3e4547054840946b047e7c4f06142b64104d22c642ae95d280d9014699002b1005b200ce5209219147eed0f00c3a474705522902a030a72446b10968b5506836402899c0e2751a6400ae5616c8033940c019272702c040026a240a23002b91853250680d240511d0c4582af83ac1692e838b7320b00c3131ad036b3920bcbea60cac59aa5653083cc74f9801c5f91ae47c16012f49e151b924a8a92e864780062270fe5c158847c0a23a188b125f074f67060b4870085d480767424951525d0c8f07a720a8dd7a4f002ccfe2b10c903abf43305a446052ea4045920ece8b291af49eb91f05804151b864780054270fe5f2e1204323008245c0b16128161c0193cf61f22908124d46104faac0d28030ab6227d828c93abd808a0a21e4a1b200346632039b01e3792224b26b2b1a5402802b083c2b2eb1e26a88289ca4191e20d4e3535b153c7b57a8d323f0f8080007139681a574a2602e9b4da756259491c0206f249cd4a05148bcc4b73b0e0103d3911d0cbe0eb05a4ba900ece8151baf49e00599fcbe5c22886488929030980b2aa40962e4805410014791c162c0e00c9e7b0f914840920c987e1f2888800ae4606818039382c968b27a29541a2a0315ac529a3d1c15489203c03269e83a44002b918502086a4c1547b151ac148921581a4f0603c0357c5d427d0e910811f55af812340389d46990021d046d2d86a4a86230297c1d22c4982d25d48076745948d525d24950540514958d40f2f038da6f309b13ab15e93d723e0b0082a370c8f0007f3d1a0b83713086480a23a188b055f07582d25d0716e64160185e5f53064626352b29681b6148562c74c05d369b002f170b254270be48918695f1756c643a41048d156be002890e82200d6441b5ab3d62c763079301762a79369b00309649c2fc8438b73b2e47c3804058043d3906478005d1fc741490279881e2f46986a0199b4d00f36c7c827d500613eb551a640e274004cb40d41a9cb29238040e6a53f048fa711d0207a755a06d6662170187276169916c1c5cab4d6563b044500563b30f2ab18980565d13960ae943dabd62c7002e9529943a10e86e8d08c080029030061f2aa287c092735486450f00ca2670d90064071ac65581a57c5c3a2c050046e6f068cc123455af800a243a08da400347c0c2d320bcc4b60e2c836b956ad4ea7608aed0a3c8e1e55631301d4fea80c91014a72e11ca628028acae6c07a959469503083cc58eafca07b57ac58e0063264d4481308e3c123e9c4fee01d02072765b07176855c9945c063aaa45a5e52065531c1e9d462635a06d66ce53b2cf6af58b1c2e385f94000c54c9204c238e8288a8523a01781d3b04582d23cab800be5d9d09085091f4e27f700e810393b2d838bb692e55ac00e9d822bd429d4fe440511ca628029e5562b2e85c70bf28001527a240f04c238e1806006540645e6552aa570f13a39c7273,
  0x1129394a5b229492c16130152abc14964565763a88009c49224f86d114f8cab80e0b80cb79e0c4c0a80ca9d96c40f30d9a2d308018cba58a90ed3d381e82438041fe403b3bae038b79e0f4ea313180174b5521f0ec143b86552ab5397cf01117018eaac1699000b7521d8613c45150184e971451c1b23232744d462b2500d198dcde413e8015ca13696ca40694030aa8a2988c9d2e02000a28e0d9180625464e8ad3926a31592857ae81a331b9bc827d002850a6d2d81a76354437c1401279ec122b2102434031fbb43e480e90520151a01d1ac419ca1541a068cc6e6f51a64827d47b0800ae56284da5b94228a80c274b8a623209f408005006007324fb04a28e0d919193a2d034b33947b149a8c51add5eba002b50a561b0300d397910cf60311139b8500614cd01d20955203403a402a3396a3d8a00572b5185b1b0300d3a0614cd055480d00e900a8cc808d6086a64511127830020028530051328d6e0047214b2360601a732620024a2670d9011ac11f9f064074f0606a6b50a60bc0e2c034c22a2d89c8621002b9445c2b0d80f380209472217d86004bf6885c76b80e1f268b756114fe749629e6cbb7c8bcc4b20dad5929c0ba655e3938054742b2bb1d4400582793496411f8f66d2e16845370209472217d86004bf6885c76b80e1f268b7561d022797b914a426029dd54292e00174a74f259045a1c0a844149b3dc8a523c0444c053baa8525c534b0eb345dbe45e621c9c02a3a5906cf4125ab24feb13ea91381711bf0e0104ca50de912b034b2fe51add2eb439aa0565763a8800b04f2690a8236970b440014d438b97fadd58453f80174963e1d470229a230992e564a09e8a2d034a80c2c898a62320880080001cc95eba4204d06b34a0592e4e12010473140a98ae91068cd8ea20d900a2672e9a92682220288e53001bcda48198a44006999ec9d2e210249a8c209f5581a5006156c44fb0519271f87d46b757ae800850d0300732030bcca31318b4bcb80e2d036a40cadcecb139aa63838700f4e47e712cd90594aaed0a9a95a663cbf2805c706b2b29cb827291d4fe440511ca67b518018c6f2e1205223988289287229fd801d3a0457ed13bab5701c5b99058063caac6260540654aca610798ace1798965305d8fc30025e93c2a3763a888e53539702e3b1d9c4009c4c9f4da3314886600a24a1c8a7f60074e8115fb44eead5c0716e763caac7008540647a7552cbd681b2394d12595397162c75e93c00ba59271326d1d0cc5221980716e765d8fc70080c00876710b8ecf8123fa94e41038c940e2a3003972652fc845c0661b285a5e0a8dcde492ba50ba9a3dabc62631e9d5681b58b1c00b252a713288368cc432f0001446030f948183e0495514433d93a5c4d46104faac0d28030ab6227d828c96abd808a0a21e4aa34c9681a8353965240d1986c80513380110713695866069280c3a2c0fb541401048b8940b0013898400d0325c9048054a80c47b14a623564a0080020c9807270d900a267002b9185b198300d2d091f4767b3805804387c8647eba0e2dcc8b9568b00c76088bcc479558c4c0b20daa032b166a9594c20f3153c5e072d592614e0018ca64e9f8e85c,
  0x14e228b6401981a9a041093c4a4e5e0752c165fa192a83230288b0560b496f3c5d1dc62635a06d66c84d05d32af0a8e8f54c3baa85e5f53065525d2495000c45829138923e1705622a618c613c5a06d6d0559c48880a23a0d2816609452e4e12010423e0c8f0fc12249505e5f3baa94c195497400c45829138923e1e8b82b115303e02000f812051190488520607006553487c8400281086e1a0352c881c01900121b230fcf28c0a928168f4793512520614694580696c4e431080120562a1383c07a50247e43209e834032602c3b0346a38968801888005928938841ea545182510c8e4480411d157749169794819539708e5314014565a1092552cc0031d348b3789a931460b48323f0031d769a379184d491c8600424020547a23a2ad83828028acb4005d2e1162c130802d4856ae038769eadd58a554aecf074738f0103939ac036b5648ece29c0b9f1e8994d1701cb36717d3cc40f26d2a580695d220063309186f301684c08a3ab5701c3b4f56eac52aa576783a39c780813d1072735806d66ce5ab2476716207938173e3d18f0c61a75329a2e038c22a030011a8e01888a00c2ad1812f62f9aca668109240a264da54b00d2ba44008b441bcb4357b04d0b3941ae5581a55b7c9e8a1b9a40e24068d95ec02ba4502a60022d106f2a8228c1a56ae556c44104d192742cc8040003bd95ec0068b514140f00d0e340d8ad02a60e9040a262c034ae9100220de5a1a825eca93a3d8e64b524f4eead5c3c582510c8e4480411d14500513d1176781e020727316985601b5506966ce5ab24767156b15881e4e05cf8f447055869d4ca691a8e2e038a00c308a8aa2410924a6682f9ad36952c034ae912191522480f00c362b0e904565763a88d80f348c4d66e57b011414438d00088379686a0903bd8c0a8870c00c77568bccab80e2dda0bc0eb050e4541121ca920b2fca09526a5d7a005d22c58291308e8a50110117c1d128e57ad060a1c30f15b070900a5cab48e803b4f54a5b2294976781e02072731d9c400c6589f44e20a200c3a470d9011c151901d22901b9a4a80c2888804fe29a24827a2602c9e300f8b4180104c440a2600289186c2c95894340550c1c5d8518538c60f2702ec56726d90b2a0915047d522482c237e1c20e975a265286f48a402a84099581a8f6120d6c594c02c6a955e2b57e00612a1428c44a00bc5a24022841b5ab3d626163078580662b2c5e5f530654aa93a21462665d07173405bb41781d5fa188c0a60c0000c2592a12c7c2411045410ca9d96a52f3103c2c0331d9e3131ad036b1398e1fe2f3280184b9592a12c7c2208a8001048ac16350d00d11280f914853b299a03a4125a2c680755068672d56ce55eba4204d1ac140ad4ae971f9f13c1850c9546990389c1a331b9bc00823696e7e8a2a0309c0b288889a7a013c8800900230b652251087c1c9d8ac10df0d00c9e7b0f91400ab4410c39289295c4a32038080035340144652942bd808a0a2267c7d5208c94700824d646f5320026859da1e3e835b104fa37379cd269d4b28d3200509b4b60692abcf4124c05cff204db2076745906d633d5a9dd76d2600757e863ba017a4f0a8dc8c0a100109284,
  0x14011814a52d914a425271250800632c92e7c13852b61b5a9dd633d0031974b2521f0ec143b86d6a7758cf5763f0c0082a3a3d048fea539040e24a0b8e0453e3eac134174ed657e863ba00626023029501959b394ecb24a104a4e5296c8a52620792c1613015869d4ca692abc14964b80e63a88565744050be6b364190e341a01c10d51b9083c030d90c7c09209e8980b45b009e8d25a215c1a280315ac529a3d1c1548b0d4558308a8aa2421884dea649ac93eb555ae0008c408c83807ad0e02c02110102a3a1093cf4125e074faf15c99582d20c8fc5c065d4f4727316985601b5ab24feb1003197cb252274ec301256412413e8fddaa00c001449e46108395804904fa3f76a8030a361a402a8d4714018533407482431095448004f2386a07ab824827d1fbb5401851b0d201546d583a2c0500412313403c009e471b0d45d210c81956210d80e1e018d5de1b230011a6c2e8c8395666b083cb09bb1d44c54f1b01e5e071adfe6936974d49f5a88c9a8359a502c935916d2c614e1fd62004ea692c8b409ec67547fae2003938054747a091f54870081cc962402086aa7f58a702e999b26d365e07184545b138180005119481803aa15514433d93816a52d914a44b170980a08008a4ac0b191bd4c9f5a88c9a8359a502c93590346c2b2d13518ac0d2bd80ab5c144ce5d350012c8b409ac66ff68ae200be7d8546e45290980a292b1fd62004f2752c8235970b42a11086aa061798862605906d50195a9d54f361e0207276169916c1c5d8fc30025cb4476710b8ed7cfb0a8dcf81210010fea51292ce41038a48b00d58b1cf6af2ba50dea64fad4464d41acd281649ac800a44ca59025a220aa6c061798862605906d50195a9d54f361e0207276169916c1c5d8fc30021d9c42e3b3e04962c73dabd30174ec0172d15f3ec2a3710010fea51292ce4104da54e2922c034b69951061427d20024ae251f87cdea64fad4464d41acd281649ac88a525296c4c05149580096409acb8421500ea92c53cd98efa3aab072765b071763f0c0082e3b3e5518300229484c051495800b84f2752c823f1acb85a150882900961d668a79b2edf22f312c836b166b083cc77d0e4e07a0931542c180114a426028a4acb564801709e4ea59047e3e1acb85a150882954008345a09a8878064d3d07488400490cfca20c28530580695c4a3f0f8080007a906c809f5aaad700045204b43305012a6091f9e482442502c3803278c03e2d06004135126a24a40c2a89086210d900a267002a914330501ea41a56afd5e8d440509c0b438d0962e002a9144c04d44061d2207c5a4004830023f3c8245c4a0593512520613d1a551210c42ae0d01800ab5c00c4a80099581a8353965241b20144ce0056210e25a1982809503a0ea40b20d9f824b1639ed5e005d2d1327c0a53d5e7a092602e7f9026d903b3a2c836b19eb1d3e9d4e2d4ee005d290f876308529caf3d04930173fc8136c81d9d1641b5a9dd76d2600757e863ba017a4f0a8dc8c0a100109284129392c164aaf11014439608a5213014574c58b354aca610798aa114958faa411928d40f38040db2549ac8dea650061012951a64e6932e9a8d26d00319589e,
  0x11b9a4a80c2988ca28e00234d83202d993e600731a9a5d352752c0056279145e2d9006606b2abcf4124c05cff234da6cbc0e1001152cc30a7cfaa4119298d4d3804092844ea58e6934b588b40d1901d06b62ca606a41500603803519f83e4521024ba282b8947e1f0d91916c01b9a44b4037d840e242a030a68928a38827a42ae95c1a56afd56c44fb04008d449340764000144c030f9601a3e0496d32433f28830a15b20826815315d22004f210de400358400051300c3e58068f8125b4c90cfc5748a88306e082856c7153a0ac497271cc969f60aad88413d01c48540614d1251470011a8926896800d2d89cb29803001401801cc946b74204d02a62ba44dcfa02d7d06b926a31581a57b001a360d9193ec155b10008d45a184afa7d0e4e6b00dae680b567aa59845293183c2602b1542292b1aaac6d378d80ec34e8ccd45c072cd905f4da682e9d589f8247bb0a652856068d6ae611516c4e43108180003b19f548594908df8700827d827325a5c9cc1288acb4835ca3d8a05af93518ac0d2bd80ab620346c0046a2d0c6e12beaac6b509b4dec40f0d80ec769b0d3a3335172c2393810c4235ab8180003b19652470081cc9605af935180d1b23d8aac0d2bd80ab6227d820046a2d0c7b37096c3003fac4d40f4e05cd2314da6cdb6004584bc0e4fb04565a11bf106b94b938c22a4ca50ac0d2d89c0c0001d8c0b5f26a31581a57b0156c4068d8b2920a8e972f81c9c0faa438040e64b0c8e4008d45a18f66e2e096c27b210249d2e209f5401851a64b40d2b8947e1f0d9193ec1068d89a8c560695ec055b10008d45960076309a157481592b834920b2b57e955e001549644a0ac55d510610b32509f40400204600f571a01c666d3403cdb6002d7d1ec5560695ec01b90914140f00d1235358c89a2f0e8b014012ca48e0103992cdea30d9193ec155b10008d431ecb82506022c33758b34feb161079381762a79369b2f038c22a0300006252b034b73f63a8932af4b93846380b00832390a8e8b29241a9ce0103992cdea300278f66d2e094096045150184e9714c46411006c8c51470011a4c06016bee35606896790d90d56b81f02500f52dbc8867b273c0a62320880080003c243a2c050041a36450500628199a95ed8002591888431c8dc5d0438dea81ad16c4e43108011872370c8380784d6900f50e91080091f9e51ad62502c9e3006558d6a13992d881e120118f0811bf128164bc24da6f1b01c6b5747b1506b926a31581a55af926bb1c9c086214fa5cac0d2d89cb295199a9869d10b655ed837a8cb80e308a8be9b0026d0e7b0401e107763b4cee80464248c0a5d8fcfe3c52aa48a7f0c008e8eb4a9342e381101116bd24a104a4e0a8e872703eac166c810b655ed837a8c4e580026d2e873d97411095aa00269e8fa0dbca3ae83466091a2ad7c0043a10dc6d2c01abc8a2a0309d2e2988c822002000062528a3836462b035195c2da643a2c268bc1401002a94684371601808035763e413ea0dbca00c001449e439b8da580347d1a4e6bab83404002b58aa16100c4a8e0a9581a916196d32005528d18843716038080357008212788c70bc0e85804c1690647eba3bafd0c77,
  0x11c381701c5b8f576850a0097e500b8e04404129392c740c8f0fc123eac0b2954d504eaa916978f6a31092548193704166ce53b2d525d24950e23e620785405458d986a01395418013403c1306359b83a411a01d8e9f1b9b0c00e058d452594aaf0e6934ea58008936178b85b194810abf282ea40223a001649c4b224f87a3a1b0bc58240c858740e2ed0ab73b2fd0c38789f28246052e4ca45410b80c920b0c4c6972706472b40d89008b16388e56980bacd9c2d2f1d552a40ca9d96c40f0018cc2542713494351709026105040c31318bccab40dae038b139adc7a387005004171c06478223a1f824005d2c93896449f0f46c2f160642c90018626317995681b5c07162735b8f576851c3ac28023aaa45a5e0b8e14819111d14ecb59b20fab00c8f1881e4d05cfcdd63c11329a458d81801058d5525d5fa188c0a249505405149648a82490592abc00309389646224e06c2f174b0431909810dd18030024e05826224d3d014404b45a358800559b0ac4105349164a05aa8344f182be2e0c008260c4d3d07488401f1b67e8353a8d32339502c6aad5f80114893896c7c692a13c6c07010006a6b028a4bc7425a2d55624bad10813408f80e274ea58672a11928b2923ea90db3f41a9c008a449c4b6401f0798efd61a74b80e309b06c0762a846a6e3503cd255130145654241d0525912010424c490592abc002712c893e1b0bc5819088e80513954565d3403d514135a8566c862079341763bf5869d4ca68b80e309d0525922a0848041093124164aaf0009c4b224f86c2f1609032111d282b3672a4bac40f0a80ac35009caa68079acdc3403b1d3e37360012c7c361849044190a0447405935124f3d948184204944443f0f800a84a2000c9ed26007575205fa18767423029655b229498ecc130155123158f8fc123dabd301762a79369b2f038c26c1b01c6b1804d449b642e8a0040002d997a4f0a8dd18151001122c647b089284129395c1a500612c1655ae13eb549ac80e274ea59469919ca852594aaf15abf11928faa436cfd06a70022912813896c803e091ed5e7f91a602ea96626d36c6a697aca2002104fa49420949c7d5208c94a00c2582c700827d6a93591bd4c8094ab57e955e02c6a880a21e245d3501c4e7349a752ca34c801145b19ca91aae93938168d6092c5c0200278300800934f405102864a0d19902526c9501c4ea34c86c800056200b633054a40a29998acae6c079ac640a008345a1e01874884094ab5728209a156849422582c95268880825892054c21249b82071b4a4d76272c0246807139cd261b201a4da004396c67129e2da0a31319dd542f2fad036a60cace24b166a959444053083ca92e924a8c74f8a80a600731542292b17e2a6a079b67e835991d06940b304a29727064725d351a4da272c24d767b519b82071b49cd26004396c66258920c8d134a05982514b9384804108f8323c3f048f6af4c05d65214da6cbc0e30a7d8c1e61da0540562a8452563503cdb3f41a9cfaa4119293a962e9a8d26d1396126bb0021ce25b19da6ceb166a9594006230d38873e1705022b4530540549aec4e580031160a44e21cf85c1408acf06044603a411a01c8220,
  0x141ad9401858b3546c361079201562a79369b47a3d3e7c2f038a40c1f024c22a2a8908621030000b0220c98072746b10424c55069241657b012ebd453fd02dd2e9a8a2674aaf15abf2d8f98ea213014565714964362b040041a33058d40089368cdbaf321914e7200f00cfab00e91d3417470553a9c4ca51229030038ac0d2a030be292c898a62300231005c2d1404e200d01604c24705540da46d0108131201106a711928e01039c80fab04d05c992e4ea71229027a28c00e2a030be292988c822002410424c490592f024ca50de912b034b2ff0193d2abc2d8f84c051595c52590d8ac1001068cc16352899cba6a40b74008a449b466ff0eaf5a0c143ad83848052e55a47401da9cbb1f86004151d2fca0171c1e82422021fd4a2525914a4a52d800f8733089c41209aa12a0836f1064cb1669c20ea361abd1ac20f2402a4e05b153c9b4da3d1e4d44a35885e0714818aaa918454551201800ad5fb1d444b17144ce5d351bd229f4b9581a597f80c9e1b15820020d1982c6a5b1f0011489368cc09040aa3d1e8d6214818aaa9154480600014525e07185389c0ba460e9b751c54e8209a1568ad5fb1d4426028acae292c944ce5d35205ba6f48a65285606965fe032786c560800834660b1a96c7c004ba29126d19c08901e01a402a1d81a3d1e8d6214818aaa91544806000144c513380114591986814027f91c3803470543e4548a4084092a13d1b64209e898ff1f87c362b258b81001058d4008a44830064f93abd1a8d6213816aaa886c564b17001144c0602406ff529f82472081ec746f48852b65606acd907d581652a006326d2e702d09dd4a539040fc1238928f63a114f8295b59b20fab04d05d3a9c4ca50c00e2b034be292c898095345af52c1649ac8dea6058d52abc2d8f98ea213014565714964ba6a00225026d19b756a8094a783032a6a864a6c1f28d32071382c6aad5f801125b1f3fd2ebd3503d0129454a8d26d190f8163556afc00893616c7c061898c5e655a06d701c5b9d962735da1470e75f940eaa9169784404520644a4e54974925453b2d66c84b374b226388f85405620793417213c80800458d84e5563c2842d946bb1869d4ca68062806004d00f2e4801306359b8be6b299a03a411a01c6eea058d452590389d3a9600224d85b190f8309f60a856c8c0aa08269163215748f47ab83452062ad16514412a0481531b820711f22c6c0c00825d4553482c6aad5f9cd26a34c801126c2d8dc64ea0e2e4cabb428b80cbf280c4c622022d03625272dcecb139a58e838739d5522d2f29032a92e924a82a0289caa6807a9d966b50acd907d583103c9a0bb1e08c34ea65345c0717c528d47165fc040014018032794d12413d13016292c81c4e9d4b28d325534984d84f18084927b519b820711f22c6c0c00825d40b1a9cd2600449b0b64a1b8ca0410388f8deea45c0872735806d6acf59b218c1e4d05d869d4ca68b80e2f8a408000193d8aa120910d40f0e418d231258b80e2739a4d3a962a9a4c26c00224d85b1b8c812ea2287806429da35823f3e14cd01d2092c5c1b15a7830340382002a1928dcde0d1981c4ea34c800da5b1902a9a635a06c6006589cc5e65,
  0x100275188935970541d9e9103803200243e2d1f9e418012502c135145b009e8d26a255c1a2903156c428a383646058d55abf21884aa240023512079a824867e2091144180e00d3ec10d919181547ca43e2d0613d22c645b015c1a55b4942982c034ae25288887e1f56afcb63e0022468036901c6e6919900a80c0d00ca68f0e91c008f280d03d293f10812a2a1905a48d6212d160b1a9b5a03f0f9601a571296c7c0055a246803691f884095150c82d246b10968b550695f101f87c04f32c034ae91058d55abf2d8f8dad000224de348830518154f5851e472091038030d90064071b9a40e242a3f83e2d0613d22c645b010aba27a34a222013ccae91002bd126f1a4408840b0870069f6086c8c8c0aa3d1e07a5148185748801208437950a04e0f3f80e37210cea41ea522d804f46ab834ab7f245e65512018000b1aab57e05131601a5b1f00112561a009e6030f8b43643060047c090ec40131120b491ac4058d4dad0218840c0002898b00d2d8f800ab4495804fe692a834407f2bd8ca36182c6aad5f9b5a0580696c7c0048a24ac0279be171001c9c02a3a3d048feb14e05d369b2f038c2dd2aa41201547b0940da46b113e974ca5006254204d55622b03506a73ea90b29211928e0102d8f86a6e0c8e4e64b40ac924164b9392abc00224dc6b2e0a84aea06144ce53118c80e04000dcd80715000c2541a009bac4463cd556240ac906a749058e0104b938e64b12075329437a44ac0d2c89808ea219143c032f9ac3a411a01c66dd0d8ac4c05040058ea21b9bc5657068cc1635149652abc2d8f8008936b403ac143af5a048052d83847402ec7e76ac86004151d2fca0171c1e82422021f6882194ae4ca2e030b4c231302c036a80cacd9ca765b103cc34e9701cb5649fd62614e2702e9b82114a4a52d8018c984a1b8bc27120767abb1f9dd001878918147cad92508960b24c98151b914a4a52d8e4e600632e164b14a09c43290b25eb693260546e200208dfeb3641f5604529294b6006326d286e13892081d5eb4182875b070900a5cab48e803b1dd763f0c0082a3a3d048fea5390417e50389282e383eac166c800319489b3711046ff27808008b6001c48ae0d15018ab621451c8c752b57e0d1994cd034038cdba3737801126d023a83abd683050eb60e12014b95691d00763baec7e18012fca0171c0880821262482c97750547471539e82482099fd4a2525a15b472849bde87d582682e9d822cd9cc40f30d3a994d1701c81ad18454060000dfea1612382a955e16c7cc751114a4a52d8980a2b2b8a4b25f35a44901e018748234038cdba373786c560800834660b1a801188936811d53d5d8fcee800c3c48c0a3e56c92844b059264c0a8dc41045c9945c061c9cc5a615806d6ac94aaf0b63e229483a414ca6966ce18981501953b2d881e61a74b80e308a8be6b1a01c66dd1b9bd8ea25296c4c051595c52590027518893681e081d60a1d7ad0240296c1c23a01763f3b56430025f9402e38110104a4b0a8e8e5093d048def43ed108a525296cfeb15c9945c0616985601b5ab2400c659275308c2d0c86027100700f04602ba4e8a2786c56080082c6a004622418037fcd50813,
  0x12fa003aea0023112051a8e8294e3d04976853fa94ea7f3904088ff5f940e24a1153126f33baa94c1958b354aca610798aa121914d40f0f00cd26d0d900b63e36b40925454974540513a18525963a7c3aea37a44fab04d05d32944ea70c00e2e9d0be8000231125719bcc9624021c9ea237fa056445410849800632913693461b8b4420e3cd20546ea402a036923c8e35209801c5d3a17d0000462243aea0b25d6893262102620022057023252a834836f095fa7083abd8ca361b183c900a9be20c550966068f238d4826a078720c6918820e8c34e8ccd4031425578ad5f9b5a00046224ba740208ca025272f90a963a2e8387d581652ab932a682e2e03275923131ad036b73b2c4e67b380e1ce75548b4bca40cacd9ca765b103c216cb1e140b1a9b5a0492a2a4ba2a0289d0c292c97d00333526534c34e80118892e820e81e63c29869d04c3cb9040ea000c0001b498a9e1a9ac0a29058d4dad000231125f4017c5cf953065753452aa4e8113ba00f2f7230288a82490592eb41c9c108133d04902b83ea90464a5506906de3841d5ec651b0d20152cc0d1e474aaf15abf2d8f8925454974540513a18525937c413e973fac56ac94e05d32942b3cc06d21a9ad369b00231125f0ea0202975a0e4e084099e824815c1f548aa0d20dbc7083abd8ca3619fd62900aa702e5981a3c8e9b4d872085e07176160600016048d751853ec64326528567980da46f880d4dc6a079a4aaad5f9b5a0004489d0c1342ad102b84b059541a499315ec610011201512bf51e4741a9cb2921192839063842c110a199a816354aaf15abf37c406a6e3503cd25536b418c8646ba800892e89e16b84004d541a42ad15ec64b0592015499311e471001106a711928390612bf4e10b04428666a2e038be292c89816354aaf15abf37c406a6e3503cd25536b40c29f632191aea002244e05811a8b80e19598be29020000f3501b486a6e3503cd25536b40c29f63218008d4489dd4a741588e0104b938e64b12074be29020000f3555b1118864aaf0df104ca50acf301b486a6e3503cd25536b4000c64489d0d343a04576f93cbdd2eb41c9c108133d04902b83ea90464a5506906de5ab24feb13841d5ec651b0d381748055369b2cc0d1e472f0383904308a80c0002a195abf2d8f8df104ca513e972b3cc06d21a9b8ba9d610798aa13503cd25536b40ee80230289254229485e5f53065525d153a94a5b00319188913a1a048159144ce1b20085f6920b0c80e97270dcd8240e9801c5f14a55785b1f1be20994a159e603690d4dc5d4eb083cc5509a81e692a9b5a0bf4311814492a0a9d445290018c8c4489c0a864413c601f16830020987a382a0514a45865e0728ab0611510c420b1a9b5a09f4b959e6036900118892e0d03807820b43c88278c018014705522c351560130f0ecf51b35218840c00028a538172f075370412ba816354aaf0df104ca513e972b3cc06d21a9b8ba9d610798aa13503cd25536b4000c6448a84eea0592d104d3d1425240048fc861a018011e4e210d03c1c442d12d554204c400440ae0464a5506906de3841d5ec651b0d20152cc0d1e4756afcb63e4fa5cacf301b484aea37c406a6e,
  0x13518011020f31da6c34e9701c5f7ea669eb531aed5c309e0e4ec151e9e022b682b159677550bcbea60caa4ba6d2b86c8c51471d4fe00602911a7c301608a2b04404164b3c93c603e0483002412202c581c0187df44d4494818551210c42060000c4a560696d2c9c0ba6d36353581452004c1b0be582806810fd079a4da6b190c80e0a008dc840d16800d8340f821f41e61da18aa114958d40f368cc1801058b0d26d0e00c64070fb546b182ebb01234433cc36464635c9e432988c82200200006d263a7d3a9c1b9b00e2a38040e64b001f0dc6112889eefa450511235002350c2579b5d42c2048d11c154305122c645b010aba5706956ea56b703a592dafd06a72988c080001b48e010038a89e43448d4008c391b8c2d77a90e50815c2246a0055a30e46e2d071d41a56b1556b84705500f548920b6f20f00d1a8e0e90436432803068dd1f0255e8d2aa28867b20880a6230200006d2380400e2a001c8dc612790c0e35340ce5a52062bd1a5545034604e5fa35a06d9f9681a571294444594920d4e07150dcd8003898406d2038ce54353722ec66a278dcd85a0695c4a00469b0c25801b425aaf600346c8a950c80e35371a81e695e01c54373628d326d9f80118823096c9cbf0d2b5b8af8b94cd01d208d00eab6f8ccda0918a246a00512310469270d9781a57c5d5adc55ca1467e279ed12350023104522187010866ba1574a1612b8348e0aab5b8ab6fa45204f4514c46891a801186e2a8701005404b89e8a0d900a8dd1901c6e6c208800800038a80061260d018023a24120152a3751e471a904008c3087404594ca88305a06a84fa57129023002000d00e05b30ccda09189a01e07150dcd89f608011a6c35184b04f0a22d80871a2b8340800ab5180b17932be04b0034669f60aad88891a8011a7b369704a3e539c02082099cc968159090e892a608d00b166a95947d581bec2c20f2682ec550b1d3e9d4e1a81e6007265286936974d456068cacc5f149644c4110010000327a1574ae0d01e6aab6227d828c1a8a80a27431b5a05b1f2b57e292c80112351d0529c7a092ed0a7f529d4fe7208111febf281c494492a1bec2411021574ae0d2ad88ad5fa7d827d582682e9d4e2652856069644c5b1f1dd54a60ca9594c20f31d3e6007174d45f14b15426a079a4da32b301000032781e6a8c1a9b5a0a92e8a80a27430a4b2004488d004c495304004150144e8614964fab04d05d3a9c4ca50ac0d2c898b63e52b2962cd610798e9f30038ba6a2f8a58aa13503cd26d1959808000193c0f35460d4dad00022448223a00c3e2d0e904184f1a349165a150144e86149643646460d400890193c38b73b2ec7e3804060043b3885c76b9329f0242e031fd4a3d3a8c4c62d2f1c820b40da90326f248546eb36729d9620a0b103cb1639ed5ec3502602e6807a6d2a71491acdc58068d1a4571280800051ab1d3e9d4e01c546007174e85f40255785b1f1b5a0492a2a4ba2a0289d0c292c80118891aae155164050906de50061467e210247e430d00d86a00f8b4d00f06004d66e04c18680719bcd3e9737a44ac0d2c898a6232088016352d8f8dad024951525d150144e86149646e6c30038ba74,
  0x13e169e89e85265340314135188f62ab034af5d210268359a502c935da054cab5f2246a004b2310e7c379b0ba087b838ba28309b004001b01c0b662fc54671236cfc0e272d0346b192ca60827d56069401857ae946b74204d06b34a05926bb139601234433cd56c44fb052e4e2ba4502a600234de25571a06807293b0666a2e038bf014ca50ac0d2dcfc6e6f364098ecc540654e5c359585005139601234433cd3ec1462b85654240f8c2f741a9cb29238040e64b00290f86e128887d012f0393e974ca50bae32b0350f042dcfcd90004ab92e4e2ca4906a738040e64b30bdc5654240f9123500291187c3709444ae5f2aa1686719701c5f4f31220280289df097271652483539c0207325a246a0052230dc6c300a84a08800041a36058c914143503d0e58349551235001b04e087c3e171001c9c02a3a3d048d40f3fac4db014e05d3e974ca50ac0d2d89c0c004da6c0a292f038baea01c9d5ec0068d91414438d0d2310d8ac32394b938b29241a9ce0103992cc2f7448d4008c3e1b85425110255cf85c40072700a8e8f4123503cfeb136c0538174fa5d32942b034b62703001369b028a4bc0e2eba80727348c4362b044d55ec0159681a36450510eae468f832394b938b29241a9ce0103992cc2f7448d400a43e1b89025110f98a8e0aab03491242add41e0187482340396e7e37379b01e6b50b103cc78630d3a333520d4e70082246a0057230e46e3417434ea0289caa29881a01e6d9f9681a571280800079ab153c05149ac641d161781c0a00975c697272347c83539652470081cc960d1b0acb48a0a21d5c891a801487c371809025044d6026c7ea65289f5a944ce1b201581a807a8ca125b1390c4259491c0207325801187c3717c4a1c0401e6a400d00c65090ec5886210300006252b034b6964e05d334f5a98d76ae184f02a3d3c0456d053baa85e5f53065525d1501453100fbe98a9e4da6c6a6b028a4bc0e2ec2cdb043a9fc880a23a0d281655af926bb1396012344b9398251468f906a72ca48e0103992c00a4439f0dc60240955c8c56068980b57b189679278c120151f02418014791c8244058b000aa461083a088b0798ecc61a8150193403d4e5c3595800c4521b053103d939e0420494c4641100100007139681a574b8fcf89e8523d8a4d462b034af6c00c50891a801549646208dc6c2e960110b109081206000fcf2051192816527813c600c85104faa00c00c50a361a402a891a8013c9647231046c2e930110a1181000524301c421d1610aac0a0080c5033351ad42c40f30d3ac7862246a004f2391882361741808852dd451f425780f09199a8b80e2fc053e974ca503a2c2b03414012dcfc1a332ca4906a738040e64b048d0008c439f0dc6d3009608123dd80feb12e9a938171901d369b1a9ac0a291b9bc009e4c1f0da5f12c05629c0b9f8249b4d9ec7c5e07174d432038d4d05206154480600016be994a00c4a4d179581a0a0096e7e3737834666c8131d98a80ca9cb86b2b0a00a2b80910144741a502c935d89cb0091a219e6514725c9cc128801488d411f0c058240947d56219ec1a3047a3c9cd6293b0b80e2fa79881e61a80666d3403d3ec1003191a6c,
  0x14e8d80e5c070ccce612c8d4825006072b0a36195514433da402a4e6e23d8aac0d2ad708009a1550727ca7d2e560697c5259130100053922246a0057231046e34168941a0300a140e2eba8c2d7002b91872371a0bc1a7c8000625028a4ac0d03884bc0e2ca6084f530b5d40da39aa1081340b083a2c05004bad93792400ae46208b42106021ea00018940a232b034a48603884b29821561401851b0d201547b15581a55ae13eb5002b918824096838086148906de1a375475c2aa0082200e964080001894ac0d2ca5534174cabcf41242aa0fea53935d3a9c038a8c00e2fb08bad955af81234430502a3737925123500231147c2d08842809a25d08bb7c920142f31114feb20d9d258b564a702e99578e4e07a091fd4a72081c52458af01c48b166a9cb84729a15b454063083c2802a85845347944cec7510acae8e0a8c80e6c7d24490372107a12c54f26d36353582468272c21828891a801188a3e1b8be5c2d08828c209a0d72815aab0349e0c2bd8ca361a8530900a9601a8f9495c4a51110080007749c61299579e82485541fd4a72812ad7c860a014523535a246a0046228f86e2f9683d0909a0d6681ad251d23320068061d8b15448431082468ab5f21828891a801308c45210fc700f01dd2401956834030ec5886210300006254004cac0d41a9cb292048d156be002310e84389683c048490065090d00c3b16218840c0001894ac0d2ca48e010048d156be002310e72371683c048159d62c714c41301762a79369b2f038bad9048d10c1445c04db3f41a9cc2d7380413a9639a4cde49100104a3e448d400a4461f0b62280c418a9e14014bc0e13be0bad904af0565a30b5cdb3f41a9ce01039a4cde4900291188b2d88602292f03808002eba80727348c4362b0389cc2d739a4c1a3657b00008c459b8b6095e0798f0c61a74b80e309658aa10e418d40f36c00be2902000672d0389cb4f701c9d5ec0068d91414438d0d2310d8ac10bc46ab8dc3e448d400a43e094443e16071160aa68dcde339681c4e0057230da5b06400185347944ce8e0a8c80e91241544837378780606001b2221d818144c357b1601a574880e4e0d1b06c56af6022828871a2246a00461bcb4097bce00d392ea69581a4c3d15eba51adcb73f4204d06b34a05956be49aed0c1445bb46e6f068ccd8bc4b938ae9140a991aae370f9123500290f82511021781547a3d2248290303c032899c36401901c6af62da2cab4657b003a2c05005123500231166f1b03010ed9d90e504b4594cd0aa0d0d00e3f76ab6743396a8d320713a246a0057230b6360e03116f0279eca623213c808000389c06282d51cb80e30bdd86a0199b58ee82fa78d00f62440d6320e8b0500505004ab46159681a36450510ebc13be12e4e46ab8dc3e448d400a43e1b04a22042f25042792a83403112b6745006169ec53340d00e373601c540d1b2bd80891a801188b37984a8320e3decec5508a4acb1639a81e987a1a5785b5f93c600c9c8dcd807151801c5d7bab034af5d28d6e5f8aa10268359a502cab5f24d76972715d228153275627e091ed468d571b87c277c00148873e1b04a22042f0f64e7810812531190440040001c4e3f,
  0x127966726b50b108607151801c5d9ba75ea5f2aaad888c401bc9220020947c891a801487c110fa025b49a602e720826d2a7149001387c3716672d53613d3ec1038a8008d439b8d4612c47d6e84af28a3e004f21cdc6d2c019ab1036d78516743051173927a28a80c2988c82200200006252b034b2954d05d330142aa0b6933910d62cd61078de4928a380e2a63a7cc00e2ecdd3af5462004004128f8be55448d400c4521f044430082c580d19870066c8807daa28b382468860a22e72411001000036913c8670081bc921b2301c54b166b083cc74f9801c5d9ba75ea8c4008008251f17caa891a80188a43e1c84443462b0344c972bd800d1b06c8cab620011a8b2710272735806c70d35ab3d8c1e62a84d40f369bc6c071ad5c0c0002d7d1ec526a31581a57b001a364505166c8438d0d2314d05c10d961a75329a199a806284fb0556c4448d4009c469744337ab818003403816be3737a3d8a4d461b01eac0d1ad42af600346cc40f22828c769a1c6869188e4e0086cb0d3a333500c507a091701c7f58985389f60aad88891a8013a8d3e17842f5381e82438699fd62c60f2702ec34ea65345c2ab153c9b4da310000521f0be222ad9d62c74ea5930fd2d034b2982b8954018010010c14519f80e21459688479150149a89058b05310290303803369bcaa690f9086c07199b44e55048c4d0f50d918a28e4fb051880028a46a6b62a79123500290f85f2e088ab6714c410c1436cfd17632d40562c741a9cb2924c05ce0104eac4e6a53f048f6f5010000f390a8dcde49499304004128f8364628a393ec155b111880028a5369b62a79123500290f8682f97044f57aa2aa28009820f2839c134f432039001237a590cfca20c215b40b19285306a079601a6d9b96d2c9c0ba655e3535a6d363f0f95c4a0200014520055279247c3d9b8d05f2e140441a0a019eb554baf4565a45544107941ce016323503cdb373d048feb14e05d330126a24a40c2d89caa24218842a3737925264c1a9ad369b002a93c7c3417cb8501108434079c8247e7920910940b0e00c9e300fbe81801001b098421a06814083c91080090e00c7e790fbe8940b04d449e8d45af55c1a4b0595ab94aacc00aa4920cd84c210d0353859a0a6e940b25e6ab166b083cc75126d36c54f1fd62004f275247b3697cb85a110526e7f3a4b0880a539708e53140144e584305116bd24a10feb11595d8ea2448d4009d4b9b4b8149a840e6a538a48fc122c034f6af2ba5000993e1b8b501091eea87f58a5d7a004ea6916813e0cdeacd61079613763a88d80f3d048d7553fac538174ca513e7c2b0347c0962a79369b2ca60827d2f3e4baea50368e6a84204d0334218840d0a01c9cd231258b8362b043d506b34a0595ec04baf4565a068d914802dc04de49499304004128f800a4461f04480038dcde33aa1b01e7a091aeaa7f58a702e9b4d9781c5d92265285606966061c0187c9035aba402a8f62ab034ab5c27d6a2b2d18454068500e4e691892c5c1b15821ea0d1b20d66940b25d7a93262bd808a401bc920046204f85a11086680f35a84da6f620786c0763c31869d199a9123500230d05d1a491426a07b103c6d37b1e18c3,
  0x146955123500290f85c0420252511107df402000d4d605149781c617aa382a91632b834ad6da582cab5f24d7671252549a221f234aa07401b5aa005221cf85c04201bc828ba8eb86f988a00a2b2eaa032a7659652ac40f2682ec3502663c68079acdc346eb1d3e9d4e0dcd8074009df06d6a92508855a0748e8e0aa458cae0d2b5b6960b24d7695269c494221f2ad7c8d2a80148873e184b8087a99ca1291901c3efa0023cd8361a021ba2501374c00e2b0346b192fc24b298209f4b69350060e41051b0caa900f9213eb537a9920154004d1ec541ae50ab445af400ad4ba30f8702e021b61340b090ab441b6d2c1649aed0c1445b90b70057b553a9c30038be6b1a01c66d3268bc3a2c050058ea21b9bc1a334a934443e469540e80448d400a43e1b4b8086abfd341722a09330149058def64baf52a4d110f9123500319489c459f0b435724e4b15e37cc492844b058500549aec4e584305116c042ae92a4d1595d8ea2448d400af4e1f0da5c11819aa7f3a4ac880a24a114e5c2394d36954b05850052c03526bb13960ae252dca90c140100116c0028815c1a204b956df27a28a80c56b14a68f4705522480f00ca2670d9012a4d1595d8ea20e8b09a2f358c81401068cd123500230da5c1988c1006698551e8f48920a40c0f00ca2670d9003a2c1901c14011b9bc1a33362006a6b2f038c22a2a8911a5500290f85c0401d014a48b189e8d570695ab941454ae9155af926bb374250c1445968540514c404ef80fbe91a552a890b6271a9ad8a9e448d400a43e1b0be0803a00581c01828f21f7d1b66a5d69a3d1e4d448d4d09c0b948189b84154484310819003938054747a09266027f5296d2672081bcaa960b24d76091a218288b219451c1b231c49495268887c891a801488d3e156ac6b509b4de0d183103c3603b1da64e6b30d3a333527d820047234ba421c0d010d300015c8031417100091a09cb049422582c935da18288b21a549a7f529c8206f2a9c494221f2246a0052234f80640174540554064525653aa8d51f3b538c00e2fbf4b29850061467e21200dad50d918a28e4fb041234139612c1649aed0c144590d2a4d4cc04b6935d8fc30020a8e8f4123fa94e41037954e24a0b8e0443e448d400a4469f0b806404e53b352c354009e4ba1cf86e3697028066ad38c00e3baa8be2953064080054974061f150147c091495882443503c3803349b43efa1901c6a7a048d04e584305116435d8fc30020a8e8f4123fa94e41037954e24a0b8e0443e1bd2c364628a391235002911a7c361708406404e53a9c2c13cc00e359b8be6b00234f86e361706a7a4fb1a3c60071acdc5f358d2704d3d102c20712150aa6d2b8a80a5d6b261e8292e13d1a916196d32433f29832ae0d28830a98e2b572a15b0f4e482099f82481531ed461b231451c9f60aad88091a09cb0494221568960b24d76860a22c8695268887c891a801488d3e1bcaafa1a9a03cfe290300090421bcd8542813810550696c4e594c01800a00c00e64a35b95d2284099b9f805afa0d724d4620564ac0d2482caf6025d7a0d1b2549a1b2327d82ab620011a8b1190ebe4d4601000ac0d00ec6af60228280d19a1e3e6c,
  0x14b05926bb43050d66e45b006807570686640109252ab356b70340337041048655ca09e7b0f914a62339a4c84f202000b4550e964e2a44dac00e2a1b9b18e9f448d40099461f4c226040088f060e964672d0389cc00e2d034be292c89809112ba5130174e91cbb241a9b8d40f36874072757b001a36450510e34348c4362b38a9136b03e0f912350029118090ed54400411bf106de51b0d20152cc0d1e474fa5c390f2b4444a4b028a4e4102f038def730a70b696159692ebd01c9d5ec0068d91414438d0362b2ec906a6e3503cd231448d4009d461c0d80923828928122948f01113014eeaa149714d2c3a9c1763f23a0c30024a0582a374e05d26b21001132944004c46fc2b03506b62ca6140772f038c2552e8750aa83fa944a4b39040def72dc018ea21b9bc2e3b38a9136b03e0f8565a4baf4072757b001a36450510e340d8ad123500291186d04875a2b80e2f9f6b756114fe005d258ea2138034ae942c8993017020013a9c038a8009a309680455a408498270ea482c9559a0826815c2a834bb3c2e4caad628f0102e032382a39398b4c2313024490b00daa0321e01acd9ca765ad5925f3587482c40f2702e349230d3a994d05c763b38a6d601b159a462975eb1d442525a155072081bdee5b802bd800d1b22828871a1c5487c1f2246a0052230da5d0487436b130acd9c2ca2b103c2802b0d3a270e9701c5f3baec7e180105474b564985387a092702ea15b1fd4a2525a6dfe827e1c82099809bdee5b8031d4437379b0e4454100e4e920b2bd80975e8acb40d1b22828871a06c560838234aa95269c494171c0887c891a801487c1f06146c34f9f120151f0251e8f20c98a40c2899caa24218846407030006a6b028a400ae50230be360d008ee593003839062f8a4672d0389c09112d3dcae91371c8bb241a9b8d40f348c4072757b001a36450510e340d8ad123500230f86c11824e50748054b3034791c390f028a4bc0e56ae4c320413f0e41038928072757b001a360d8ac424c490592ebd4a9344c0514958565a450510e342ec906a6e3503cd231448d4008c3e1b8d823049c95ab80e1d8eeb7562ec7e7475860043938054747a091fd4a72081bce4277c1b5aaa80cacd9ca765b103cc78630d3a5c4005c7071250887c8d2aa246a00521f0107016071e40a0090cf60d18139e0974214c46488e010003d3901c4e7e09169e87b5180c50994d2246a0054a30f86f2e8984608392112cf0244709e8d1e9c95d003f048b4f43da8cdcd513b6ca6681a01c6e6f068cd2a4d110f8666a4ca69501953b2d881e63c311a5561a74b880448d400a43e1b410d50e2e55ab7562ec7e76ac9d1d61801271aa3938054748a731e8247f5289496af6c1c820171c1c494bf282cd9c31302a032a765b103cc78630d3a34038dcde3335074580a0083466276d971008d2aa549a221f2246a00521f0dc6d0435496240e9c9c66f76a5d7a8a0a21cb0994d17d3cc40f31e18c34e834663737a246a004a230da5d13821b68b2d3901a364695400c657291388b3e0d86a1c6ab90b68b1a01d3a9c1b9b0c00e199b58ee82fa78d00f62440d6320e8b05005050055ec0159681a36450510e8013be0dad5,
  0x100291181d93808001b2001c483203950ce37379b100af600acb40d1b2282887243153c3535814525e07185385b4b2702e991ea6d607c1f0243a891a801488c2e0f40a298809df00062290d82a0420000077480c4a855422cb456069c8202a02965306f8a8a620a0239b4ce554807c90900aa3d8a835cab034af3baad7c935d89cb071520243a5b4b1fd620514b153c5e07185389c0ba647a9b581f07c00522310e5c241f0a40c0e8b0a267050046e6f068cc009a461b4b85a2a020ce32351dc140163a881a3336200e2a43fac40a291a9acbc0e30a7138174dac156be002bd308c439f4b8083b800062503ba4ac5f0fbe90aba45b0122c6002bd5498461f8e06c1a0200880382ec7e749625e6a18010546e20020949672081bcee236981c48540629cb83203944ce28028dcde2b2b9b01e69503083c171d9c5489b5816d2c7f588d4d6c54f1781c614e09cb0935da15745347a382a91630018caf4ea310e7d3517010770b255669742208264899a054c21248012484379b46629031de3c22021250825272582c935d89cb0860a084929559a2d806e0820a7eae801cd265a3b9ac640a00b1d440d199b07a71521f07c090ea246a0052265185c1e8695adc55b7c9e8a2a030a26757b011414439dd36b03e0f8565763a88d632299f03a2c050041a33048746e6f360f5123500291328c2e168ee030f920364048054640747a3c6a6800230a6360e1f0d65e070d00e612a8ccce0311001345c2d1446c671f86004ba8d1bc92151b9d4fe200211014238f125082527258a8855d2b834ad392a032a72e11ca62802aad7c272c05c767c1f1601a574a0018ca44ca310e6a2d0d8541c3b80c36400f9206407480546b1b47b140a2650a6000ad4621cb2360e1c930a0239601a5b499c8206f8aa0d72ac0d2bd8c902faad7c935da18288b2d0a80a29883153c3535814525e071847a277c1c5487c1f0243a574a2246a0052265186c2e0f694060013d1a0311154d2ae0d14252366eab58a8e0a87df40055241186c2b0d010042fb68df154204d06b940ad5581a4f0615ec651b0c00aa50249226c2f9684c471f86004ba8d1bc92151b9d4fe200211014238f125082527258a8860a22d80855d11ca6ae0d0a00aad6e2adbe2b2e93d14a80c95018a76594cd0c40f0d00ec3500ccda68079ac7aa14c0144c580696ce451110088ec74f8dcd8171d9f07c574a09df0090ea246a0052265186c309707a020a8dc323f10011751a1292cea7f39040893637a99001341acc464d4a0582e3b38a90f83e1597526bb002a548994b21d085a2a0f56d050a00982510c8e4880a120108e831193442494a058dcda4bad1081341ae5581a1797d26bb57b194c1940d4d0c1455b7d2015549749254458d89e301901d1edd1501418011a9b85256058c82e3b3e0f84ef804875123500291408c361acb436020f6548b1b0c80e0c008d4dc0b191a81e693909df0090e8dcd80052230d8612e16ca072988880849420949c960b24d7695598a00a860a2097e2b2ea2e8c4f452a032540629d9653343103c3403b0d4033368243a373631d3e21249b82073499c5487c1f2246a0052230d2612e16ca02639478440424a104a4e,
  0x10124c98151b88008232c25ca8855ba88ba5b2ab1d442b2b8c80e6c7d0d48a37211747a1e019ac641d16028020d2405c769b581f07c1b2327d828c0e894c20052020840a24a048a523c0444c053baa8525c0029ce84615028206f571cc9671521f07c8c0e801482530aed0c144905916434a9351235002591a232c4ac44043a9fc4237220282935539708e534e05c50054c9504e584305116bd24a104a4e4dac0f83e2e8f4d6321595d8ea22d954d8fa1a9143c030e8b014010692036464fb05181d42add445d448d400a44b820a92b11010ea7f108dc880a0a4d492844b1854e5c2394c5005139610c1445974fea51292d381739041329437a44ac0d41ad8b298500602e3b38a9136b03e0f8ba3d358c8565763a88b655363e86a450f00c3a2c050041a480d9193ec14607512350029144082e9c1763f3a4b030020a8dc400411bf000c6532752c823f1b8b8240b184144940914a478088980a77550a4b8a6961d4e0bb1f86004151b91d0620022502c2321a5d7a171d9747a6b190acaec7512702e994a26d6025259fd4a720824d6480709bd22560696caa6c7d0d48a1e01874580a00834901b2316530a00c27d828c0e9c5487c1f00148a245820ba1850c9546990389c009e3696caa1b5a9d566621e0205c061c9d85a645b184f2ab1898150195397050051394889364004d06b9560695ec04baf514144395056573603cd2a058b1d0ab72da65841e4c05d441863a7d3a9c509f4c00e20460be6b1d9c536b03e0f93ec155b118a452e8f4d632050041a48460751235002906a08228fc30025d468de490a8dcea7f10010880a11c789284129392c54540654e5c2394c5005139602e3b3e0f800c6522650e84351685454081cd266f8a9681a835b165305712a8030020028cfc0710908f24d449781c5206184d85534816cc36038cc90935d8d4820b1621828277c175ac1c01a2c6c6d1993c601f169c5487c1f06c8c514727d828c0ea246a005203410480c28530a33f1601a420495c4a3f0f8080005149781c612401ea45b8927d82ab62218288b1b02c584122070061f1686c8c8c0ea246a0052170660d24061467e50a6084092c3407e1f0115536b03e0f93ec1368cc82440e00c3e2d0d919181d00290c25a069200e33368d4826807870066d1987c5a0c228dcd860071747a6b5097d3c1b232303a0062a9010452409cb0863096d32a20c284fa4004a16643f0f808004322816be1e019345e1d16028021b2327d822b2e9e556a80ca9d9607152dcec38040f4eab40dac58e980ba753860071747a6b50a303a5f4f26d60b3670ece27c1f0018aa4060208aad3b045701c3a9fd763f224d830024004c2a3741ae4400456068464357b012ebd12bcd14140b8ecf83e55b11181d448d400b6522650c843c16854611f86004ba8d1bc92151b9d4fe200211014238e925082527258a8171d9f07c47298a00a2b2eaa032a7658018aa44ca1d085a13120de6cab0d80e433d834608f478d4d04e6b149d8333527d8200469a8ba081e8716eac5d9e172653a39c7808170184f441c9cc5a6118981601b5406566ce53b2d6ac962079381710b658f0c61a75329a2e0f4121d1d9c536b03e0f91235,
  0x11e30c84004a884061c5b9d972651c0205c061e9d462635a06d62c75d8fd30170c00936b01d9c42e3b3e4d1001359b390aa82da4d881e3935d8e9f0a8dcde491193506b34e8291a03168f1864200254c2210cd6900130e9050aa81a490666a393e4b80e2fa79881e63a88c22a3603c0d0a35958072714014b6bc57b00565a068d91414438d0d231258b8362b619084e1d448d4008c411b8120b4aa682e58b1a665e023a0c80e60070d4d0b36717d3c52063103c554531d443737938166c07935186b2b2b0342802abd802b2d0346c8a0a21c68691892c5c08019766eab621451c9d052246aa40cb0c84270e8012a8d1080cccbaa78c00cb5678bcc4c60f261fab290b153c5e07184d836038ce548b1b030020b16070061f7d0d4f47d521652470081b67e734996848151b9bc92835986c8c51471766e9d050b478c3210012a8d10820061c5b9d972651c0205c061e9d462635d8fd681b0c00962c71d9c42e3b4c05cf9394da5566ce2c575881e42b69441863a7c0e24068b5427d30038a80c0f00c81182f9aca6680e90468440a8dcde490d918a28e4fb0556c42ecdc5a3c61908009c46968420812034b2952b8953417011d1332f3003966ce2fa789a2f620786407050058ea21b9bc1a333607cbb37448d5481961908009c4696868210411142c40f1a89ec74f9801c5f149644c0404b0c8400469b0b85a1a0203e0936a886a6b028a58d2c2f038bad90491518444f884d6565382850051587cfeb130a70b6960a8dcde4923a0d06b33a8f84e1d002752a21050000f5702d7c680747b149a8c199a8062856068b92c57b018ea21b9bc1a3345050d80f438d0d2313fac556c43a8f91235002993c9d469a828092284d035a0e9050aa8034286924199a8e4ea01c9cb92c57b018ea2068cd14143603d0e34348c4962e0d8ac10440a8dcde492da58feb13595850051587cea3e448d44e1d002993a8c4108488150fbe8daa21a9ac0a29634b0bc0e2eb642a3730a70feb14f884b69637924ea3e002993a8c4108410446d2853084099601a815a95d2e004fa08dc5a1085486210027918822d0d03c0802054604e6f83002aa8b02c581c0aa246a004f231045a210d03c080aa349c88573091c154004d22c342add45580027918822d108681e0e0202a1547a2122c627a355cc20ec5886214fad5001342aa0e502468243efa1a9ac0a292f038bad955af8123443051165a3695cde492da58c29c448d4009d410ac421f1201800540600c3e53448f8124c3c90c42412202c581c01a7d82514706c8c1f7d0011a6c2d0d0100404834b2982b895401801001467e03884009e2d10c08216529032006190952a40c800ea3e2f2903200168f0b6a40c8004e1d378d80e6cab0ccd46b5097258c40f2702ec366a658eb00dad4eab3310f0102e030e4ec2d322d838b9569d822c7661e55631302a032353429c147538148184741aec7e7f1e15514433da502c18011381693260546e8f629351820022b0342321abd80975e8acb40d1b22828871a12c5c0821094c2ab6227d8251472303a9b580ece2171d9f07c891a80148190289ca429981126c980ba76587f1e29c148009a0d6647419d4e0bb1fa502c18,
  0x11d1e82414011f5e2191fae55a7f528e61abaa29da1c72083050e28029be9248728acb48a0a21d76454105c7071252549aa96609c3a2d1e2246a0063a6926230c8695adc55b7d5ec027a2914142a0310ebb299a0a222490586807010012e84199b46e6c038a8912b3403cc00e53b2cd6a12fa79881e4a9340a2636824ba0a4da551a08448d44e1d3a8f9864200318b2230403036b3672d592b139b103c9c0b8e1d6c78626534c32109c3a751f2246a8d04001345d11820141b5ab2562734e05c70eb4ca68b80959b39881e63a89369513874ea3e61908006d2c88c10090d2b5b8ab6fabd804f4522828540621d7651112482c020025d0807151225660072549a051326d2a6b1929cb828028acae5f4f3103cc75114cf81d16028020d198dcde8d042246a270e9d47cc321000da5c2c88c1009513183c6c04b153c3535814525e0c82468860516c10c3210011a0842258b0488ea602e220226d2a25101601a716915c4a02002753807151801c5d1e816be6b191345ec40f02802c751034666c0c96c10091a21814270e88406c3210011a5e0ca112c582447444041288130174da54e2922c13d881e359b98e9f4ea70681f30038ba192d8201234430284e1d1080d864200234d85e0c840deae3992c008d38094400902d986aef199a8b608048d10c0a00234d85d0c810464312bcd14141080d1235002350c0ab301000333500c505c07184145f041b4aa0713a7d82004696c10a162078d44f63a7cda552ca61401851a653ec161908008d3096c14832344d2816609452e4e0c8e4480411928e01037c5526bb43050f6af45d8d8c1e4c05c0400594858a9e4da6c0a290389ce6934ea58da552ca6106b65006146994fb044e1d1080d123561908008d2f96c11233f04952cc3dabd8c1e4c3f58a9e2f038c2d201000faa42ca480b6638040672a369553a9639a4c0e272d0293ec128a38364646020bad9048d10c1445af492844b0592a0349930de4961909123500084066b1a07cbc0e36cd4c29c4e0902a372eb6412344305116bd4b0592a03499311808448d4005a10829bc82910d00ea3ae104403336874b204001a01e03129b6bc56069652a9a0ba64105b499c9ae9d4e0dcd807151801c6b5097d3cc40f31c146f24a1568ab5f175b2091a218288b5ea582c9501a4c98c3212246a0046084101c5b9d972655d8fc70081701830021e9d462631d9c42e3b5a06cf90158b1c2a3759b38b6933935cc00e2fa79881e63828bad9048d10c1445af52c164a80d264c379245a3c448d5864200265182104048f6af3ea9130173fc8ce0104ea58e6932d029369b2f03952cc30a7cde4924a10bad9048d10c1445af52c164a80d264c448d400c74608414944c1dcac5f57069224756ae542b641028f9093792556be028a43efa1a9acbc0e30a7cbad936a8812344305116bd4b0592a03499304e1d448d400c746168420a0aa7c426f24814521f7d0d4d65e071853e5d6c9b544091a218288b5ea582c9501a4c98891a8018e8c41168420a0aa7c425b499c82071521f29ebb3307df430032d59e6d510bcc4c60f2602eb290b153c9b4d8d4d605149781c610c975b20905a34069d0520d66151b9bc922d,
  0x11b13c600c039680a8d042246a97030015c610290468070e22c672d038a86e6c2d0155e0940a98dcd746820e6040018418070b24d769559a18288209a2d80855d25c0c891a8015e80048695a7255af90c1445bd83a411a01c66051b9b0d6a1620798e9f010000a262c034ae913735c0e2a468211235398118642002b8c25a028ccd80f0649cd26d0d9011a08002b8d433018142a9f1096d2c9c0507df40905a0d4e70081be286d513183cc54f26d363535814528d041cc08470286406c10489c3ac321000be03579ea26980baca429b4db183cc54f06406c10491c0a270eb0c84004e17c141443aed165a4905854054aa0c5253448d52e0613874004702944480200304124e1200800970312c4802001cc083912008001901810420311808002401288d8fa630783c1f62a786a6b028a4bc0e30844bae637a44ac0d2d828fe0642ad12c1649aed0c1445808120c2c8252a4d3892986424682112350008c04862156106de299f1475c0e9646e6c038a8120c55af90ab44b05926bb4305116024a934062537a453e972b034b60a2c8251a08448d40061118453ec60f1801cc58e97534987117e426e082752c73499c494590492508960b24d76860a22c0495269fc0cb30530c84270ea246a002d88c151541ad8dc1050060e6934817cb40d2b87c3efa1a9ac0a292f038daa230a7d8c1e2e8298ace4db20e24a2c824120c55af90ab44b05926bb4305116024a934fe06138751a08619091235002cc460a2f8d4d605149781c6d511853ec60f17414c56726d90b20dad4c6910c0c00ca15b0bcca8209ae038815315d22b73b2c4e66e080e1c0735285c70712502418ab5f21568bb4292508960b24d76860a22c049526afca08d0430c842d1e1d47c891a800fe23033c0a623279ec0800213c806282e0380e27309b0b40d1b3b4ae912fc84dc104eac4e6a53f048fa1159988f63a17018280218998323f5d5143a2c1401414014baf4565a068d82e3838928b209048311235468218642168f04e1d0022c46020696d16574a0dcd8980b9801c9d6497d3cb40db103cb13997414c70c8e1e29b5816412af602482c975e874580a008346c09060647eb9569d8227940921ca9526accc42e030c4ccbaa28a00a2b2d23410c3210b478270e9d47c00459f446110dad592b139a702e3878a6d607c091fd4a994a1c820b3311ec7456069bdee2e03050045b802e55a31330647e6c079d822baa29acac79408a00a4872abd802b2d0346c8a0a21c68691885c7071252549a5904a34102d1e1d47c270ea246a001182418735806c70f15ab24f8124e05cfea54ca68e4f92e038f63a37bdd66ce2fa7828025cab4c22a2d89d881e0c8fcec11030018e195d514f28101c9d24161401490e557b012ebd159681a36450510e34348c4362b040253695028982e384a9351a0861908ea3e138745a3c448d4005911825629c0b9f83e994a158be910c2ad7c860a22d7a855a2582c930c87df435359781c614fb18185d051b41271252549a051326d2aa14c23410891a800b2230402426835ca056aac0d27830af6328d86855a2ad7c860a22d7a891a801409748861d20600265280312a34100045210fc702b878081f,
  0x23443008100000001dc970313c02891a97006ad0000010000a2246a8b010010c026a17006ae000015a00602b80000458091aae000009e01008240e5b000015c0085a0d4eab5f1b6087d52165247008218026fa3b1c12270eb0c8473021840a2401170068d0425c0c002d02002ea37bdcd2310d8acb6002e00d1a083981000ae0481e8e6e719840ac32123410270eb1c12891aa5c0c5c019cc08004316810017907458433d828024e780246268079b6000d1b22828870594c46040001c4e0303a341097032246a5c019ac14005716c00f20ec58867b273c156be048d0a623020000e270181d1a084b81912352e00c00872d82d42c405000d60a0f30c84c704801880a8623410891a970060063824505c0180006070717c066102800b80302abc1281531b9ae73022341000308142c935da5566860a2097e8b]

theorem accepted : checkW (cnfC 3 33 E0) fk 9 words = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_27394

open PEqualNP.Outside.L_lib_27394 PEqualNP.Outside.L_lib_27394.Chk in
theorem PEqualNP.Outside.L_lib_27394 :
    ∀ (E : List (ℕ × ℕ)),
  E = [(0, 10), (0, 13), (0, 14), (0, 15), (1, 4), (1, 12), (1, 17), (1, 22), (2, 16), (2, 30), (3, 5), (3, 20), (3, 30), (4, 8), (4, 10), (4, 23), (5, 18), (5, 24), (5, 31), (6, 11), (6, 17), (6, 22), (6, 27), (7, 27), (7, 29), (7, 30), (8, 13), (8, 15), (8, 17), (9, 20), (9, 29), (9, 30), (10, 12), (10, 26), (11, 19), (11, 24), (11, 31), (12, 13), (12, 28), (13, 23), (14, 18), (14, 25), (14, 26), (15, 25), (15, 32), (16, 30), (17, 32), (18, 20), (18, 21), (19, 27), (19, 30), (20, 25), (21, 24), (21, 26), (21, 28), (22, 24), (22, 28), (23, 26), (23, 28), (25, 29), (27, 32), (29, 32), (30, 31)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE
  subst hE
  rintro ⟨col, hcol⟩
  exact checkW_sound _ fk 9 words accepted (col_sat 3 33 (by decide) E0 col hcol)
