import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27603.Chk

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

end PEqualNP.Outside.L_lib_27603.Chk

namespace PEqualNP.Outside.L_lib_27603
open PEqualNP.Outside.L_lib_27603.Chk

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

def E0 : List (ℕ × ℕ) := [(0, 15), (0, 21), (0, 23), (0, 35), (1, 3), (1, 11), (1, 21), (1, 22), (1, 44), (2, 5), (2, 30), (2, 31), (2, 45), (2, 48), (3, 6), (3, 18), (3, 20), (4, 12), (4, 36), (4, 41), (4, 44), (5, 9), (5, 14), (5, 17), (5, 25), (5, 30), (5, 32), (5, 33), (5, 40), (5, 42), (5, 43), (5, 47), (5, 48), (5, 49), (6, 11), (6, 42), (7, 13), (7, 14), (7, 24), (7, 33), (8, 12), (8, 29), (8, 34), (8, 41), (9, 13), (9, 16), (9, 22), (10, 24), (10, 28), (10, 33), (10, 49), (11, 29), (11, 34), (12, 14), (12, 18), (12, 23), (13, 37), (13, 40), (14, 37), (15, 19), (15, 42), (16, 27), (16, 35), (16, 37), (17, 25), (17, 27), (17, 45), (18, 39), (18, 44), (19, 21), (19, 36), (19, 44), (19, 49), (20, 39), (20, 42), (21, 29), (21, 38), (23, 29), (23, 39), (24, 40), (24, 47), (25, 31), (25, 45), (26, 27), (26, 30), (26, 35), (26, 45), (27, 43), (28, 32), (28, 46), (28, 47), (30, 38), (31, 32), (31, 46), (34, 42), (35, 39), (35, 46), (36, 42), (37, 43), (41, 42), (43, 47), (46, 48), (46, 49)]

def fk : List ℕ := [1,  2,  3,  4,  5,  6,  7,  8,  9,  10,  11,  12,  13,  14,  15,  16,  17,  18,  19,  20,  21,  22,  0,  23,  24,  25,  26,  27,  28,  29,  30,  31,  32,  33,  34,  35,  36,  37,  0,  38,  39,  40,  41,  42,  43,  44,  45,  46,  47,  48,  49,  50,  51,  52,  53,  54,  55,  56,  57,  58,  59,  60,  61,  62,  63,  64,  65,  66,  67,  68,  69,  0,  0,  0,  70,  71,  72,  73,  74,  75,  76,  77,  78,  79,  80,  81,  82,  83,  84,  85,  86,  87,  88,  89,  90,  91,  92,  93,  94,  95,  96,  97,  98,  99,  100,  101,  102,  103,  104,  105,  106,  107,  108,  109,  110,  111,  112,  113,  114,  115,  116,  117,  118,  119,  120,  121,  122,  123,  124,  125,  126,  127,  128,  129,  130,  131,  132,  133,  134,  135,  136,  137,  138,  139,  140,  141,  142,  143,  144,  145,  146,  147,  148,  149,  150,  151,  152,  153,  154,  155,  156,  157,  158,  159,  160,  161,  162,  163,  164,  165,  166,  167,  168,  169,  170,  171,  172,  173,  174,  175,  176,  177,  178,  179,  180,  181,  182,  183,  0,  0,  0,  184,  185,  186,  187,  188,  189,  190,  191,  192,  193,  194,  195,  196,  197,  198,  199,  200,  201,  0,  202,  203,  204,  205,  206,  207,  208,  209,  210,  211,  212,  213,  214,  215,  216,  217,  218,  219,  220,  221,  222,  223,  224,  225,  226,  227,  228,  229,  230,  231,  232,  233,  234,  235,  236,  237,  238,  239,  240,  241,  242,  243,  244,  245,  246,  247,  248,  249,  250,  251,  252,  253,  254,  255,  256,  257,  258,  259,  260,  261,  262,  263,  264,  265,  266,  267,  268,  269,  0,  0,  0,  270,  271,  272,  273,  274,  275,  276,  277,  278,  279,  280,  281,  282,  283,  284,  285,  286,  287,  288,  289,  290,  291,  292,  293,  294,  295,  296,  297,  298,  299,  300,  301,  302,  303,  304,  305,  306,  307,  308,  309,  310,  311,  0,  0,  0,  312,  313,  314,  315,  316,  317,  318,  319,  320,  321,  322,  323,  324,  325,  326,  327,  328,  329,  330,  331,  332,  333,  334,  335,  336,  337,  338,  339,  340,  0,  341,  342,  343]

def words : List ℕ := [
  0x115a6204287fd31f0277dabda2ac00401f8ed381206b5f030ad30292c408501601bfe0e191f1eabc0c0089d26091f910164962ad038b385a082a851a81800b18680c6c152d2302c6e0924624737a3c04aedb0a05f047639d026d0ae9ddfe0b23430550bafa3d9e71660021d00771e09a04aea584c067f0a056951496207092402c2c033f5708a3f0a8f0100106d816b0f0c9712016390491b1037bc8010076a3900702302ac21c59c2d62c341054880b429109241002d1004606d80605c0780800616f81c7102142402cffa323620da11bb04add7e17db6f17a37cca76099c8241e021d5fc6f7a86cd21d309c5988f678021700771e09a04af8041a44048fd08152202d070b23b11641c5ac3d201646c41d82578d78f70713a5962a87f0a0640881cfc92c81bab5a42167d7502f83a04ceeff059186aa638b311ecf0043600ee681e09a04ae8f819580c00c2e5e0a968f8143704923123fc18e6f4003c5007a381204c04af055070b428d5641c03001630d018d9181648c49e02576d702a3c040041a412402c8f5b3fc2456985aaaa04281b021ff3d22b1866ab1aa98e2cc47b3c01007733d004d05012ba030b978325c3e050e4123dc10def2003b4fc700a57006172f064b87c0a1c8247b821bde4ec12bc624900b2361a152bac03826032cd88294a1c5988f67801dcb43f1348e2aad8859eab68b1c64082302c92c51baa88a3f5a070100159c2c1643410550a3503001630d018d902f846058e81348c48eefc78095b82376bc9b66337048340447b3ce2cc1aa983a6126030975b6fd21a73f30b7e04287fd68e6f70f9ac1a470043e00ee3c138095a10b4558cf630d01044059258a375511c80b40e02802b3872c61409212382c800aa4470851a8180003181701e837c97db676099d5f6da11b74c81c022359c335286cc0006f348f060258781804adb0c880b580708e405ac3c140148560128e24b21a42168ab166a91a564940c26b302e5b38048def276095e35a40d5df34c67cf4f7072eb744e960691c3e6b39bdc010f7fbb8f04e025682a8385a146ab20e01800b18680c6c8c0b23d9e4c0612eb2355634042d3642d58a48ac05cbc7c0a246247f830348e1f358021ef878b39007a27098095a13bf560fb338d8101c020cd4a1b30001f04b1a07ab21647c391a365907004005ac300e354205562c32202d064323900140104a380090401204c1606012b00f2fb6cc2323b04c0c003abe0063300204f05c0255c0c294a0acb2460586006451f8547800240982c094715a4c2e0900a4a8e08924440510a1e082983d5c1e510048a3911843d1a8bc55248485606945a25359380483a04b95d03d5b19820657218dc0d61129034d993aa642a20ca8646b80eaec9a1201155ac11293d84d0543bcd02c33dadcf039360800ae3a529e58234403ca26977a66389f94002391183bd1a8bc55248495706945a25559b80483c04b8dce3b5a99020536a99dca63703d04cd81129034e5a5bde2ad79329e410814a582ea00cc1ea0958ba7e511e16c4057219b455e2a9772b8366c08ab65e6b753103e9a0c31e729d8da8e48c00f2e83b13292fc9eb92600239047935184bc5b2a93092340e02252,
  0x17a8248a0085a40f072270a02802b4bd6142a3704a1f6838b30980c25b39181648c48e6f478095df690d98db42386bfdbafc3b04ceada2e03d1e37418d0be3102595bf4869cfcff0930b7c5698810a001007f3b0f04e01594184b671354c8c0b0d01091878dd54b40e2c614800a8cd568522338420c00b458eb36202c8046b38248b0a1543ed0152e9e8287d829c5e600863bda48e411f89c2a0d5a4184b65934c26e0907008737b87cd600879c09c1ab402c8a93249044c06060045258058f42c030c970e41237bd412450042ce04615052ce0b22a4c924113018180114960163d0b00c325c39048def5850aa1e6b0f01036636d08e1aff6ebf0ec133abe0124240055070b23b11641c5ad946aa60e984980c58c3496ce0a97518163d0512238428d51f113ec14e2f303001dd5a15a60ff096fd200103801e09c0401594c61a02368461f35b75f90e151d8270b7a9d5f10d231b82480ac02802732e0347c180185cb0280309d26091f910164763b4042cf558c81049628dd542b4c34e7edfa400206b5481e0e0340e050096575268306a08a763c6d789a4e4993a8022a21b194e282b09008225289d7de681619ed6e784c9d4d2721c9b01e48100144688830a60b5d88959eb1417a81281764af526b71f02882bb5606e47526ad0d7b3a55cc44a9221b092f1857cda1351004b6431c8bd75d69c0c1b0229b8e9ade06939264ea0089886bf5a77d040a3a6b089b2e533040c6b41c0247ab32a034cae729b49c42472b649eca2d038ae9c28a64580718a91982080a15967f2c9c0766d11015c34910a1c4a923cc0c012d82b51902eaed8dbafc2fb6d06433b04c14013abf81245850aa1b5c59d9c1a412459502332e8c1d82501001e3125ac3c0e384857cdecb19a943660250309b5d87d680100771e09c04ad584e2f60591a182a85bf8e8133bd991f0e23b106aa90043a00ed59a00f05c25d9cca1eacb7846f9a636e8cfe1440dbe6007b75f85f6d80200772e12c69663287ab2de11be698dba33f851036f9801edd7e17db676099d5fd0a154348c0a008247e0db01101647620d552b2b286cc033529bd960087401dcb4401e0b84b2459488840a83002837c82c80760991816757f0248a4561c2854b00e436b80087401dcb459200f06e240c8356512bc5e8edaf9c824712d85806152b8647c260303002294a02c8046059158cce10b455834040dd54b40e2c614800aa146a060000c605c07bf69cd39f985be2b4c40850ffb2126c6dd7e20df25f6d9d826757f0248b0a15436b8b3872382c1b300cd4a6f65a359c0087401dc903c12c095f1e85ab00a0083488840aa06ae5d6e89d2c007fa410478240200964ac87cca355637846d010be698dba333e7afe1440dbe600797460020001c6a840aa0614b00e34d90b56280200dc59208bc4b24812c69613019fc281496207090b00cfd5c0a8f0100115a541a412457dd82578bd0325c7e9a0e4120f010e2f60e9a816460043600ee591b8641aae02c8f6222b0d601c69ab56aaa1b0206b5f00401f8ed591c09032af95c295c13018ff0915a6204287fcf59c2168b1c529400401dad23811ec4942302c500622b184e5767084295c69cfcff09,
  0x1355751106148880b05a7885151caec58591929c26a2254946eac0096c84a60d29b48a2b171090700972ba07ab633040c6e332b85a82253069b32754c85441950ca6242b88bbd3f22340456c1d36bae2a535d935381809009331907939781e70d254b2b2ab598339820a5ec266307e0e887aa098a7c5c9e53676359cc766d08924440510da5e71316a7d241765af92ab820029872e1fae9541b6bd117f3b56cc84a9221b08f3034bc615f3684d44012d90c64a76576d0006396a089b2e533040cab51d0247ab32a034c6e628b45c02472b649eca2d038b29d29a685c0771d2862a4830a5982082a1dfe84649f8ae6f1c9b001086b328f02c10da6e046b38248b0a1543ed071b5436ee1bba8cd56ce10b4d90b5628ad2a48bb056e48f1b8100007b4a0edcfba6b768ed19f1f6105f6f0a52f00b2801fcec3c1380565893c04a90b53bde600761e0e25e270a02802b508db6fb6f994e8130f010eeff0e9a8010d6e1e0357711b6df6df329d0261e021ddfe1d35430550fb406eea7179bb84af1892402c8d868cd50b0b6c2c8a08ba02ee6007d3b1b8d047208f04e240a02976040dd6035533f04e4c063e4cc4b30001f44e1906eeb6c859a418010d5c400fa682390478271201408ba0184e9315964880b0c00c8e400b8f4004814050177323028030c15036d90b3486ae2494ac3dee2a031cade272b82478007d3b1a08e411f0f04e14056e4040f9a03a617e09c980c7cab896a5190206ead1aaa5a421590719ec658b0c880b23dc16b0f480591b6b003e9a08e41138901a045c42a818521488b00e03002b36202c80005a2088e08b802c8ac623b119c2159071a6ad5aaa86c0819ab9f0277e9a03c041aa983a6126031630d25b3800fa682349c480d5ac16456311d88ce10ac838d356ad55436040cd5cf813bf4d01e020d54c1d30930184b672302c8f88bb84a494abc5e82a031cade272b852d21b34c2ad6b18502484800aa4470851aa0edc007d3b1a07c3c1789c280380ad20b22b188ec467085641c69ab56aaa1b02066ae7c09dfa680f0106aa60e984980c25b38924146058180147c44163d770942c0378bd0325c395a436690042df4ec682c12078270a02808015a6d63553115264c060980c4b658acb26e090600671b5056de171e9cdee0a00c38540db62447009212002a851aa0edd0d7f9d826756d1701e611900214fa76340f8782f1385007015ac4af1833bde67e0a1c0247b2e9bcb400761f0e415b783cbada308c8e81303000eef9028d000833c178056e0e2d618b3622102a4605a0484451f820020db600214b0411e0900ab684ceeff3abe2182a400561e4742910010a411e01b6c55b3842320434d90375812016fc1391c80f933028021ab40348e092143854800ac35fe837c9d826756d1701e851a9846400853e9a078381789c441a01ed60b24b148e405a070140158c2812424005506f93b04ceada2e03d0a35308c80c0059c380a3722a4d1c16130191ace159641a3e25030300326b302e5b00240f0712f1385014015aa14800aac038851aad58a060012016b3870146e454991c808e0b0980c0a00a359c2b2c8347c4a0606006837c93598172d9d82670091d5fc6f,
  0x10f84804c79804498ae0dae03abd9d2ae62bb9245858a20cc6688a19335844d581b6584655227e50ad9ac40571e16c56c713afc7514c33dadcf00f240800a23bb484a71bab09524009694c00051b81c6a8e0b2102a8d86a0614b0bc056de83b73467c7d8417dbc294bc00510396a45a073668dd4e4e8abb680031c9e606ff420800a23bb095240096b5606030b96c323e38048180137bd41242855b5001505dcd0b0c24b15681c59de000d058208f0721b0a029782d8580670090647c6f7a830030ab68247e0bb991016496434842cf558c81047620d55200682cd60823c1c86c280a5e0cefa1387008f95706cc63204368463554b75f8b20e1d826b1869d5b48c0b1701e8f1b97c6204002d618071aa12d2fda737e90616f87cc43753a45a000819e09e0296834a2d12aacdc0241e025c6e71dad4726c72d2e102983d423c2d8ea2a425382a1c400511dd84a9229a90012d32a92caeda000c727981bfd08200288eec25490025ad52745434a790295c0a00c98820a39399dca9f944405715b1c4ebea996c205307a84785b1d45484a705438800a23bb095240096b64c8c21032d7ccd521001430038fd6e2d4fa482e978abd84cf56a8bd344361324fcf340a562f1e16c7514200288eec2549484a6009694d480d29b48aab371090780970b9872b431575b0226a944a3726bd91cb4b54cb6102982d3d573449c5a382d8fa2e0e8880a15ea82659fd8a7c5c9e53676359cc766d0892486c23cc0e37569094c012d11dda531215a80331578a8e486c08ae83a6974c44a2b725a60300e012763613283003cbd9bb083ec7982b836bf9dab665181645e869f9280234d5622e1549a35040a2184ebad331c36046215d34bb1481a53b84c81051c9ccee500365509a3518aba2064af59aa41f028600720ae05ea04a05d2f157b099e6d416a6400f465248a242b919834047c09c3a647dabdb8231a021b6fb19aa0e81358070eedb5ac30bc0f425a5fb4e6fd20c2df810a1ff5e59c391c16468d902332e8c0040003dc922d039b346ea70f9889d5a77d040a3a00401ae78b23e4ec1341590eafe04916155e24da99f3d3dc1c4e96003fddcb248200f0721b012bc47870a8195886bd82e5b38048def276095e35e00429dc90401e8e44813012bc47870a8195886bd82e5b38048def276095e35e24daa16fe3a04d670b3bb6d04152f03d035767cf4f7072eb744e967f0a20769428d4c2321ba9ce6cd48b409d5a77d040a3a00401ae7803dc81035560cd50d010ac038d3642d58a00672c89236b50aa1e4786bd81958385782e5e3e050ff0600429e290401e8902602578246f2d1c5ec1401c3054172c43c8e191f0a00c0c0089d26091f910164962ad038b38582c86820aa05f0740991d8e777e34042dc11b3d56b15442cd2db318c8101a020d55e1d33be84ef9b4bf69cdfa434e7e2b4c07cc437539cd9a0081a10f04fb496ce0120b00c2a5737bd4323e1301a156d060045294059008c0b24b15681c58c2812424005506f93b04c8ac63abed9c216d08da2ac59aa5ba641a020380419ab836660f9886ea739b34569869cfdbf480040df2843c13ed22b89ca62af150064d8114fc7cd2ec004414aa2,
  0x10b2346c0219245a0008b2f8f04f12bb6b00d221252a840a8a80c837c89cae7609850067580864be172dca05e7e0a1c0252baa9ee086f7946058ec12c6e8af1a11cd9a81198146eef88a382c8d1b0086491680a52e7d844b4a6008b405b27827b945919a9c6e7924173003d232a2f49c00934597c0f2a1501c02910b8224c92d4d701d8c0b16f228dcf13c1960291472a34046290350c80d6ed09928da744e9dd767a93a3c011653895493c60292342c34046334450c80d6ed6b0894c1a6cb9552e209928da744e9dd767a00459a8a4338946a1a52cad52e2820a4cc1083d28cae7712f8a6b51fde55b375f93c20020792d6c1d90a3212897ba0d9a80639f5767a1e9b8264a12014477689ca5732353c81411a8bd0cc6e36a089b23510a11fc286bd92023281cb4b6ca001e09e0219028873420af9269f1601c5e9d2c038aed770091cad318a6ca80d28ac401207133158622d1487c3c5f028873420af9271379099ead517a6801207b33158531f2d42067741956ae4120e812e1688e5620071188a23c588b233558dcce542f5706e52c055aea5a5300459583fbc8b63b348fc5d541b4a05d5ebc4bae40120562488734038b5443150b2040960bb2d7c955c0019892208b97c1e60cf17b378d0b1841f8ccc98b2f004598cbe56cde3d1415a70311177a65d268089b5dca870b9048e38a956ac97288fd80e16b8b53928179581d2b48c7d1707443d504c53e26cec6b39964e03b36844926371cb4a60089355705a11dd82e9389a5540f2130b80ef76b0c536007a258aa2cab302502f1f14656914b05d27134aa81e4261701deed618a6ca91571091cae170b5c5a9c2b03a3e8b83a21ea82629f172794d9d8b2701d9b42249110144b0335b6a2b2a54c85441931b8d3f259694c00d550168411a0d29656a770c105264084269667740020ce554189c2091ead872b133040a00d32b9ca6d20038cc4541d456671a28ab836ab9a2b5771c1690015218c10d72008f35588b84d25cd43e081463b1215a68311177a65d26808a74ee6d3a002286a12c0d249d3b9b4e8a40d0900aa77688ce60054280d6206d3d4dc12855b4e25b05dcc2c0324a5432591501800b0411e0e42813051849515018916d14960163d0b00c325f85bd42b6f3f050dc123ec14e2f377095db10460596235478dd063402001e342038ece6cd48b404e963dc1dfc28808ca072d00364f04f010d41a5569945a8e4123c84ce3a53d6290614a502f05a7a4e2c975cc705a420547e6a415dab03653592ae5c3a04b083ee1730e568c59c18820be0f19dc4bd8caa034980c29dda9b751a822695229524c19e2be67214642512f741b1cfabb3d274ee6d3a0f4dc1325468582402c5ea83f60085212817cae047609c6688a193195c8756d358445c07b6476611901800051ba382cd5a023620ecb7852f0b11aa0edcd19f1f6105f6f0a52e23428dd4e7366a45a12d29802027827808641d5bc89724c4f064200251ca81e4e8a0ad781e89c757f1a4d06222ef4cba400c05d281386909292391015a6031159544de09b75288326a08a7e3e69760014aa04e1b12400028dc0e3547059081546c35030a002c52082010d43cbf9c304a0c4,
  0x1960023907793895064290b84d2151065501a4fca14f2c880ae0c298ad8e275f82a1c400511a16016450c99ac226c95a134b72091c2e652b80c47071b49aa39010c84aa1001e0a64f2b0ae23288ad8e275f4f0644005509584691950be528d8dd1547276a8e4043212a85ead584d2dc82470b98c47071b4a5a5300364f05327958571194456c713afa78322002a84ac2348ca85f2946c6e8aa393b6044d7721902109a599dd0e412384e05b65354720219095423b5938da4f56acb4a6003c188a64f3837cc00f810a0bedb80b94ec138bd50eb012e8c1ff5e77c45670e39b346ea7408cc0a37470591a36010c922d0004a5b27827a3672c60fb003cc597afc9eac89840043f5b84c9a922b44056ba0eaf674ab98c56c72346c7514c33dadcf00f24458582002c66aa2348ae6471394802571a843d1a8a11215a5ec40fab226c79c8fd6ec00f248a4bf27840041326ae83abd9d2ae62b991c5858a00cc6e8aa393b6044d772190209f94466aa675b440572a178f01315b1c4ebf294847514f340b0cf6b73c264ea69390e4d80f240800a23381601d05a495daf2d29801c2d4311687424380a60b4983cb1c02453069cae854b88cc1032b91ac226cd094a9278095432376cb5701d85bf96e4b3a04c1c023bc082255950be482e94d5247528b480c6b41c025c6d21dac8a4a1800a24e8f84a2606865d9e93a77369d07a6e09929aa397fd79df1159c38e6cd1ba9d0233028dd1c16468d8043248b425a53001e09e2550840c6e633c5dc09952a48580750c98629c32b91ac226cd09e02576cb616fe3a04cef0217a8e542f6508252c064af526b71f3b4b6ca6a8e4da744e9dd9a807ba0e002881a19ff5e77c45670e39b346ea7408cc0a37470591a36010c922d09694c00782913c4aa1133d628f36a2502e5006a5d42554d801ec92290c5382471b61cad32c038a80d2ba70a29900380b45216a640e31508b538960b9581c958b965b11e16b88491da7b86930414c1e58a60d395d0a97142513214624d6e2f51b2840c95eb3500005219cb43f12c5d2a2a03122b0272b8348e1401c3854192fc35ec172d9f82870091ee086f790a52e7d84002150176a410072024b52a2a03122b0272b8348e1401c3854192fc35ec172d9f82870091ee086f793b04af1a136044d7721902067712a034a54928646b80ec2dfcb7259d0260e011de04112aca85f24174a6a923a945a40637338048e5699501a516a3c84ce3a529e58f58a41852940bc169e938b25d731c16908151f9a90576ac76b547213251b4e89d3baecf4f741c2513214649d1e294b9f611001440d0cffaf3be22b3871cd9a3753a0466051ba382c8d1b0086491684b4a6003c1489e3e12bb46aa54919820a193195c8d611365cad51c9b4e89d3bc005103433febcef88ace1c73668dd4e81198146e8e0b2346c0219245a0008b1e0c44f12c8036af99aae5d1a163083f199db1670be76c5e26c73e8015878278f84aed0510582435e4a85eae0dca6a8ab98cb4a6008bab07d1390aa034a20ca9524a19335844d972a7e44b60eae498100103ca8a7523547213251b4e89d3baecf52747c005103433febcef88ace1c73668dd4e81198146e8e,
  0x182d3d271670b9872b48e0b4c55d90cd886bc54bb95c1b36045572e34ba5841f4c0618f394ec6d801e5e9381c0209935741d5bc893c1950ca624658fa2e0e887aa09967f629f172794d9d8d6731d9b42249110144a86810a1fe615fced5b328c0b0ec138bd50eb0110a42502f959d40e3b51c9de3428dd165a5300401b2d43c186391015a60311578a75d66c089a4ca6b39a6cec008908ccb1e8a0ad381888bbd32e900449346932ac4936a68ab166a91bac069667e09c940c7d99c9a610e01036c237a842e3d050041a8d049ac3e656f08df34c6dd199f3d3dc1cbadd278c906f96ebf21aff47a3801007fbc0f07730848e6f738b321c2a26032166925980010c3713836c233beae21c02001a08e41138901e0d02162143ec14fe5f77094300376bc82a5a003c0f46f0b286b4ef888146e4f19002008f3c2395834b3342e24a063ecce4d30a3c6e1c02012ae1b34a002b0ab621488492093c64837c80200783b9703c0d042355ad2108d810d1638cd504605ac18449380a4b00b1e85806192f9f8287d82bb84aed791b82471660d54c4c061cdee4b35c38550b22a0484451f854784f1909d2c7b83b3e7af9a600219007fbc10478049ac6c02002302c051a2461e82612d038b1540c8103756b4842d163acd8846059147e0800924e0292c02c7a1601864be7e0a1f60aee12bb5e4152d1b824733a834e48f679c5983553130184b35be698cf9e9ee0e274b3f85103430900a212942dfc817c458587409c66aa778108d224f19002571a803c1a8a23c018ea36010011816028d1230f415b5681c58aa064081bab5a42168b1d66c42302c8a3f0400492700591a182a87bdc325c004299c8e3c1cc682606018eaad1b021a42119aa1a2c7580708d605ac3d2016468d8040059c2c0a34415b0010a6723900781a0340c720185cb0151e0a00c08008ad2a0d2080092260c028e00615a5452582402c2c03228fc2a3c040041b6023b1da02169ab56aaa1b0206aaf7d09dfa680f0103a6a05918325c860a8e41287da0e26b37b2c66a50d9809e320042a00f867200f04b131ad1c08b892590d210b4558fb338d2b21c0207cd68f1ba0c690e15012b50d7b3bde6172d93c641b3000215007c338f07125898d6e94c060d0114dc74d6f0369d13a770044c4a5697b103eac89b1e723f5bb003c92292fc9e100104c9aba0eae646a00ca7e511015c56c713afc75150543bcd02c33dadcf0993a9a4e4393603c90ab98af674008bb514421292bdf4271a021f26619aa03404580703a645ac31b823425a5fb4e6fd22042880cb616fe6dbece8133bc0a542f76096528d78d09b0226b959ff5e77c45670e028dd1c166a8e51a36408cc043248b40e6cd1ba9c3e629694c0078278ca70c40faf83cc7982f674ae0dc5af2ab5d0f814439a24d3e2c038c5365406ab66a5168c785ae012486a2e5a5c20530713304a0120104498b80eaee48a990a88329f9410582e36c0bd3b1015ca85e5807456c713afca5211d454150ef340b0cf6b73c15cde0f240800a2342c02c8a193195c85b6509542532b4b4a6006b9e09e560ba5628934fbd04c2c03bddac314d9501a51588f56c660825e3063704805aa40d47ea0a7,
  0x132100701714c2697079639048a60d385cca57018820675b0f0123b591489ee36c00239047930980a832164803827ce1881f5f0798f305ece95c1b8b5e556ba1f028873449a7c580718a6ca80d56cd4a2d18f0b5c02490d45cb4b840a60e2617a75c6d80047208f26130150642c948804fa7c705b0414c7e6b07962b226a60d0fe2f161aaa5c4660818c7aa549038052747c85190944bdd06cd4031cfa9d3b9b4e85b388f4dc1325195c8a19346688d609b5464003c094204b518b80eca100c538c95ea4d6e3e1e8b53253590e812e1730e568009348230f666318c65a1e03c7b2e6107d541b62ce15f335f152342c8bc4d5abb20028863d0049a41187b318a43e1603c7a1f62ce1872e5f151541b8bc4d5b358f0b63b16490f55ebc4bae40126903d98c52218f8580f1ea805c074a05c629c003d92c92290b07ad128035c02429a69c7151701cab561691dcad918a78b51a50ca52e51891963e8b7aa09967f629f172794d9d8d6731d9b42249110144a441fb02502f958f442847f595db4031b8c0639278ca5a5300354f0320510d7e415c33040940bb2544934f80194961f0b48e1a52cad52e2820a4cc1083d28cae7712f8a6b556cdd7e4f080081e4b5b0757323504694ea490a3212897ba0d9a80639f5767a2d9c47a6e09928c6e38bd0c7ec0940be563d9694c00d512880881a54b894aec33040d01132b9cd6ea712f9341829ad533191fde5781e56cdd7e4f080081e4b5b075732350469833c53a92428c7ba0d9a80639f5767a4e9dcda742d9c47a6e0992a342c12016335511a44c6e38bd0c012b6a8807a7586ddc3647228fc2a3c0411216fe40be0e8133b8f5f74d6ed1da33e3ec20bede14a5e006178d080e3b6c0889e3200359a87809859230f468d9681c015b966c4415b48c0b05dcc92c8690851ecf67aad62a8260306575259809e3200429f4d03c17888280d8508ec23796a1a460a5cc140124b201a72690851ecf1aa999eab260306575259803444278c8010a7d3c1b8d0401f0f02804018889515018908e1395d06430a2341401385a01a47870aa1b77278c8010a7d3c1b8d03e1e0501a04018896738a36143d0a95c4c0615a54908e2390014010691012750d980940c269ae1aff41be49e3214a5cfb0868cf9f74d00405e0783b8187a1542c3102335a070040058b0d670e028dc880b475c48e40050041a44003e9a082271203408032380003198146e800aa3ae2852212482007d341044e0d034100622050f7043f97dd8250c00ddef30b96c00f03e1c4288d0a1ee087f2fbb04a1801bbde6171e9c2d00a00c38540db6024ea4f19002190a78208f8780d0507a143dc10fe5f76094300377bcc2e5b385a21c2a859142a3c00431e07c270681275bc0dd60b1543f04e32babe4cc1ab41cdef0e1542c8a151e020d6716613c64294bb467cfba6a0df30d7f80202783b934d768870a8377585d9c66ab0a95d9c2123dc04c0669b216ac515a54906b278c8529768cf9f74d41be61aff38b311ecf00404f07726820d65a0a5ccdcc2055d03571278c8529768cf9f74d41be61aff004051c783b920106b02894ac21af80226222b091c6d272d2ca40d2aace102928dc87809,
  0x18784c0100591c4965a10b3d8cd1561101634041258a37552d038b120801a4b2230c810590082c860d20a082a4805a06144561a145c005891810410082c860db02082a81852c038b5550d8103557be84efd34078081d3211d28dc118a00cf9a636e8c274b06cc03352a145cdf19001feb2258a810270591d8e4561b4042b00e34d5ab5550d8103557be84efd34078081d3237046f9a636e8ccf9ebf851034c1252a1b300cd4adf1900200b2258ac96143fc18fa5e780942c0376bc82a5a37048e6660c964543f389843a646e08db7463dc1dfc288192ddf416f8c801006b9287e081bab466a869589601c23585670b0590d0415408cc04005ac3c0e38480591b1047b3c6aa676094980c78bd09ecd028e9df41389843a646e08db7467f0a2064b428b9be3200401ae7325198860ab0a082a811980800071c2402c8d8823d9eec1293018f17a13d9a72091bc7e474a05cb0280301474efa089d2c7b83b3e7a7130874c8dc11b6e8cfe1440c96851737c64008035c942a1fa9c9c0c1b5a89acf59c2d1c16410551b0d40c2923122402d6056782848a3f428b800ce3d1bc9446150587e040d9a43e62850a89c0c86bd89acc8784c007125070c25405918900b860a88a3f85bd61e13002c0de4615158aa73668dd4e1f31138184d25bf69cd39f8ad300081c01ae4a2582c8ac624b159c215a071a2ac59aa4680819ab9f0277d99c38040d9a5630a850a90015869190643239001455428ba1e13003f1a4721b0a83c55540c810b02a0d55e4805be84e451fbe4cc6e0906808717b074d50c1542cac472ac3c26007e348e436150781455560d010d0108cd5ccf633e04e4405becce4920870080c0086cd2092280216fc691186c1e0515806172d8647c7009030026f7a8248b0a15434d41c0206cccf813bed5e34040cd56152bb384226033458e294a43c26007e348e4471b0a83c0a2a82066ab1baa99c215a56da2c72302c9254228fc1646860aa16f537048e6f478095db1058c351816488e00c000192d1ecf38b306aa6028e9df4115a60ff0969cfe1e130040e00d72692c2a8385a0484b20e02002b56283482851700160490515006172c0647c28030300227498247e152d02c8d0c1542deb0f09800de45150fec2ec1291eb6f1892d61e0b21a402c820aa346c81198ad307f849c5988f67a145c0081c01dc4d0192e0078098021e137e9e026006f8c9f478098010a2e6e1e026003089826d519000f0130d2a642a7522883317a927e4522172d83aa54949d1ebb3d274ee6d3a0900a2125c94aab9260404c2342c02c8a19335826006a1e026194fca14724880ad741d8ad8d6e7850c9a265611a1601646b04daa325c9302026001e0424b9c3103ebe0f31e60bd9d2b83716bcaad743e0510c40ad9ac785b21a8c2053070b8c53c5a071649ea990a88329f9410582c128440572a178480515b1ca5211d454150ef340b24fcc33d95cde393603c9020028949665722864d132b08d0b00b235826d5194b4a6003c0404c0717a8c5a9f65081253466afc0120642b086301002886bf1fadd98204905d96a34aa805c2629ac874091ead8cc104bc60c6e0900b5481a8fd41c74a53cb0011c83bc990a8,
  0x1092359c6f658cd4b0f098012072258a0280a1f03002180182c8015b7918b27d840248b002d42854b387435ec172da382c70092359c6f658cd4a4a0613c12d39f9cde8f012bbc0f0f0980206ec4813012551ba9c3e6215a61a73f7ed3801033913c12557ed39a73f15a62042880d1db8236d98c340439b346ea70f9889c0c25b39181647c44e2f37f891be32003bd204c03ce1881f5f0798f305ece95c1b8b5e556ba1f028862018a78b40e2c93d5b35609423c2d0900a43510893210295c0760e175dc91532151065432632b918611208c192182b8363a2782899e61a1c8241e075b8413e2b0035c0528880ac009f15d56542f004645ec1950bc0041180ae26318a8cc0110158be5a53948c0012a17d8c400500454675f10014011318a404005004a4608a10014011d13a1c4005004144c841001400ff122044005003cc347e1001400c90c1ec40050030c22781001400b7081bc40050015c1a6c1001400390492040050003c0f4f8e0b608298fcd60f2c5644d4c1a1fc5e2c3554b88cc10318f41c0208931701d93a3e428c84a25ee8366a018e7d5d9e8b6711e9b8264a12015ab255bc894b1f11a153c19800ea334450c98cae46b0254607000800ad271090a40d72d2caab3840a4a3721e0260b4f49c59c2e61cad2382d31576433621af152ee5706cd81155cb8d2e96107d301863ce53b1b600797f3b56cc97a4e8c0b01c028dd14264d6c089741d6ac956f224f0662f5450ca6502f8919656918fa2e0e887aa09967f629f172794d9d8d6731d9b42249110144a265181e5a5300358400907bc684071db6044d52240d0c006b0944026b81181626032d58a2b4a9211c4f021c5e6ee12bb6208c0b24462b18502484800aa3c6e831a010001b3180c60da119701efba6b768ed19f1f6105f6f0a52f00139844cdf192145c00813c00c0f1542deb0d351b8241c021cd9a1f3143c26003813c340423430540a2a42ece4805854ae4549c3c2600581c08c2a1382ece7146c2854152bc348c2603028a82b4a91ee048472d61e4f6802484b1852002b0f09a145c007d3c1a091411f0501a030c406172c05478192e0a00c08139c824712d0ac966f659287eb32f2346c8119808001d3201462dc119781edba333e7a7b83975ba274b3f850df191844c0081401e00613b1da0212310da6ad1b0208ac319aa06aa658070980c5ac3c9ed0480591e3f38984010078339648c401e894260e0fce0192f920167e0a1f60aee12bb6c20b21a082a851700200f047200f470231104c43091bde47366bb04a4e063be224d67801e08f381287e051291046656a08a27296bc9940076cc9c00a31001da2e0121401ae38a94d3455ab0b80e2d238c53ce570a5ca25a8d18dc6d41135c743f604a05f2b48c7d1707444050af54132cfec53e2e4f29b3b0ecda11248880a25819adb4a990b664f15954b4a60051a8040072c91ec4d39fc0850ec12bfc4ef17a0248a720942854712d0ac970dae2ccbc8d671bd96335286cc04a1fbbe82051d43c26008035c7400038e0063348059001547c39070b428b800b346010bc030a95c323e13018180114a50164023165a73f810a1fe271592c66a50b96c1245850aa1af6,
  0x8b2322f8b802360100000a4d5000800aa3010022e00a2b6002008d8064ed80080146021135c04d500001b00187a402cb40e2340eb362118ac2b4c40808b1001b8247301a3d9e716613002006a8001ef18901c70900b23411001423d9eff12002044d020000e38028d12016410551b0d40c28063947b3c9801428b800d55880006172c054ba28031e82827059fe122b4c40851010411c0eb186a302c911c018087d82bb84af17a064b8eda01c5988f6793002ff12001aa730182c4c0615a54916b0d98db4237dd35bb4768cf8529738b309eca2d038b2c958c348e076f8c8ae0d004051a4d0418c356b6d08df74d6ed1e002881cfda42167aac64081baa9681c24951a2c759b1016401aa989eca2d038b2c958c35be327f890ae0d002349a470382066ab1baa99c215a5c1a2c72302c4c06149602c030a975630a04908f41440055a73f3fc245698418d2040f0200006391aa98e2cc26004325c3ec15dc2578bd1db40428b800d5398180806149604e0b0b00c8f700a974325c58c2812423d050e41240054fb0538bccff0915a60decb418d1dc258103c940c02001e3125ac3c9ed0038e12001018e5db40428b800d5260041033558d552ce10ac838d3642d58ab120922e647200280209228347d0a15060070d7b05cb670020dd4e4e0612c141b31b684615b7b768ed19f1f610294bc005103049cde8f012bbc0f0f09b7c64ff12001d8902600590d22c922e647200280209228347d0a1506006b387435ec172da382c70]

theorem accepted : checkW (cnfC 3 50 E0) fk 9 words = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_27603

open PEqualNP.Outside.L_lib_27603 PEqualNP.Outside.L_lib_27603.Chk in
theorem PEqualNP.Outside.L_lib_27603 :
    ∀ (E : List (ℕ × ℕ)),
  E = [(0, 15), (0, 21), (0, 23), (0, 35), (1, 3), (1, 11), (1, 21), (1, 22), (1, 44), (2, 5), (2, 30), (2, 31), (2, 45), (2, 48), (3, 6), (3, 18), (3, 20), (4, 12), (4, 36), (4, 41), (4, 44), (5, 9), (5, 14), (5, 17), (5, 25), (5, 30), (5, 32), (5, 33), (5, 40), (5, 42), (5, 43), (5, 47), (5, 48), (5, 49), (6, 11), (6, 42), (7, 13), (7, 14), (7, 24), (7, 33), (8, 12), (8, 29), (8, 34), (8, 41), (9, 13), (9, 16), (9, 22), (10, 24), (10, 28), (10, 33), (10, 49), (11, 29), (11, 34), (12, 14), (12, 18), (12, 23), (13, 37), (13, 40), (14, 37), (15, 19), (15, 42), (16, 27), (16, 35), (16, 37), (17, 25), (17, 27), (17, 45), (18, 39), (18, 44), (19, 21), (19, 36), (19, 44), (19, 49), (20, 39), (20, 42), (21, 29), (21, 38), (23, 29), (23, 39), (24, 40), (24, 47), (25, 31), (25, 45), (26, 27), (26, 30), (26, 35), (26, 45), (27, 43), (28, 32), (28, 46), (28, 47), (30, 38), (31, 32), (31, 46), (34, 42), (35, 39), (35, 46), (36, 42), (37, 43), (41, 42), (43, 47), (46, 48), (46, 49)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE
  subst hE
  rintro ⟨col, hcol⟩
  exact checkW_sound _ fk 9 words accepted (col_sat 3 50 (by decide) E0 col hcol)
