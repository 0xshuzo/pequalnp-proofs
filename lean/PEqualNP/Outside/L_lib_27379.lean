import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27379.Chk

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

end PEqualNP.Outside.L_lib_27379.Chk

namespace PEqualNP.Outside.L_lib_27379
open PEqualNP.Outside.L_lib_27379.Chk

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

def E0 : List (ℕ × ℕ) := [(0, 2), (0, 9), (0, 28), (1, 5), (1, 17), (1, 25), (2, 12), (2, 15), (2, 22), (3, 8), (3, 20), (3, 25), (3, 30), (4, 7), (4, 8), (4, 20), (4, 22), (5, 22), (5, 24), (5, 26), (6, 9), (6, 22), (6, 28), (7, 14), (7, 21), (7, 29), (8, 18), (8, 29), (9, 15), (9, 19), (9, 27), (10, 11), (10, 13), (10, 17), (11, 14), (11, 21), (11, 30), (12, 19), (12, 27), (12, 28), (13, 20), (13, 30), (13, 31), (14, 24), (14, 27), (15, 16), (16, 19), (16, 22), (16, 28), (17, 18), (17, 21), (17, 26), (17, 29), (17, 31), (18, 25), (20, 23), (22, 23), (23, 26), (23, 31), (24, 25), (24, 30)]

def fk : List ℕ := [1,  2,  3,  4,  5,  6,  7,  8,  9,  10,  11,  12,  13,  14,  15,  16,  17,  18,  19,  20,  21,  22,  23,  24,  25,  26,  27,  28,  29,  30,  31,  32,  33,  34,  35,  36,  37,  38,  39,  40,  41,  42,  43,  44,  45,  46,  47,  48,  49,  50,  51,  52,  53,  54,  55,  56,  57,  58,  59,  60,  61,  62,  63,  64,  65,  66,  67,  68,  69,  70,  71,  72,  73,  74,  75,  76,  77,  78,  79,  80,  81,  82,  83,  84,  85,  86,  87,  88,  89,  90,  91,  92,  93,  94,  95,  96,  97,  98,  99,  100,  101,  102,  103,  104,  105,  106,  107,  108,  109,  110,  111,  112,  113,  114,  115,  116,  117,  118,  119,  120,  121,  122,  123,  124,  125,  126,  127,  128,  129,  130,  131,  132,  133,  134,  135,  136,  137,  138,  139,  140,  141,  142,  143,  144,  145,  146,  147,  148,  149,  150,  151,  152,  153,  154,  155,  156,  157,  158,  159,  160,  161,  162,  163,  164,  165,  166,  167,  168,  169,  170,  171,  172,  173,  174,  175,  176,  177,  178,  179,  180,  181,  182,  183,  184,  185,  186,  187,  188,  189,  190,  191,  192,  193,  194,  195,  196,  197,  198,  199,  200,  201,  202,  203,  204,  205,  206,  207,  208,  209,  210,  211,  212,  213,  214,  215]

def words : List ℕ := [
  0x12960113900a68932325da7395c62104a0c260667b24f972b64ae35a7a558db579165ae29601d51113988168b904daa092c6fb3b1bc00bb867a69911273c4716f9c1934089941333b1403173f7c149bd27f4f374c94181e9193a16fb3194697d600bb7a6957911895d293569a1920da9dc4b41d7212b372716f34089941333b1403173f7c147f4f374c1e041bdb31675a0e194697d600bbb0867a6e58561c08db1895d293569a1920da9dc4994172121403716f173c34083773b41db36c2e07334a2d47194697d600bbb0866e56301b08db0211360f205e0f0200617607253c09395c260629630527ac1cabb05da7621065d93b7ba61ba5d8afd7a9a65a0e5990579167af2b6125551f52133a092c6fb3b1bc4daa00bb8b866990d8a41bafd7a9a65a0e5791599067af2b6125551f52133a8a168975a793092c6fb3b1bc00bb86694daa199dc4994172121403716f173c34083773334ab41d1a04b36c1d482e07316a84159bd2838a9418460b93a145862d656fb381b6b1bc1946498e97d600bb69571e9172b21d3408b5da3770333b7212140371c317429a199d310c010b2a220599d1215657869218440b95a247871946498e97d600bbb0866e592408900213370f20600f02005f7505243a093d79781375aa5da7395c6210260667b22b640728ae3565ae296011337790a79300894d75753a095e0f3d7c6137a81b1202a5920f3200a65c4b381032914e0c78134ddc75aa4b3262100e0267a91337600f5d3577785f7505243a0939773ddb1139296065ae00aea68935964c0cac1c4b8fab267413020079ac4f3407226610120263a70f35113965ae00ae89765d04350005270722ac1c1202ab950f324a0c4ddc4f94a81ba57a7577032300aea6643910771063b067acaa1c7813ad96779000ae74644ddc0213340f204e0c02004d960527ac1c4b92ab62a41b2606a97c2b5e072500aea63d2810db0211360f205e0f0200617607253c09395c260629630527ac1cabb05da7621065d94d933b7ba61ba5d8afd7a9a65a0e59662e072d471a0467af2b611f52133a8a1689542205252b0c010b309a199dc47212716f1d4b34083773316d00b598866e56322008da020f3511215c0f0400617607253c093977741379914e0c4b950326aa1cadb177ab5fa800ae654c3a12d9020f3511215c0f0400617607253c093b5d280627620326aa1cadb15fa8641063d8397a00aea5662a12d80211360f205e0f0200617607253c093b78761379914e0c4d960527ac1cabb075aa5da7397a4b9200aea56312d81063aa65a874135e0f797961763c093b2404005d3503200e02779011334c0c4b92397aa41ba7d74f970728133a67af00afa88bd71065ab63a776135c0f797961763c09392302005f3605211002758f0f324a0c4d933b7b133a67af07284f9700afa78bd7,
  0x1005d740323005e390e06210213371121600f04005d74032338093d79781377ab5fa8758f64104a0c67b24f970728aee04d933b7b0f3863ad00a787791cabe0ade13b7b00aea787e002113613225e0f06005d740323380961a93d5e66102a0665b1296305270f38275f63ad00ad873ae17438095c0f3d2561a9060066105f36052165d9100213344e0c4b9503260f3863ad3b7b4d9300aeaba787e01689c98b528e171e0491d08dc51b4dc01f7a14bf9f7d99520d519bb61eb98d460b498b841583692e0745862d655635092c6fb381b6b1bcbdbf00ba94867e6954301c16df083773334ab41d1a04b36c1d482e07316a2d658415560e838a5987460b497f420a4181520d519b458cb61ebbd65ba3b945353c9618160393d1154198da559a1f4f19403f8381b6b1bc0094867f69da429a1916039dd3153b961832ae93dc7bda1940559a009894867f69dad4b61e9218bb9097d38a169c198951b9459b421c0416031b4d153e19401f4f009894867f7b69daae93dcbb916fb3009894867a695432aeda57ae00ba98927a6e695432ae4516aab81e1cddb7d4092c6fb3bb91009493867a69dc0211360f205e0f0200617607253c09395c260629630527ac1cabb05da7621065d94d933b7ba61ba5d8afd767af2b61133a8a1687de91c77e1489517d4e1cdaa9a69c195a0e9bd259a22357941897dc9fb9b1bc0098927a6e69565432da1aa1cca35b8e1724058dc82153009e908722de1791cd8fc6a21a7c14a15a7f4f22051e048dc821531b5086dc1d4b34083770721271c39a199dd325589fb9009897927a6e695432dc3595d51745b81eb7d457a1092cb1bc00ba93866e691cdd3595d217429a199dda57ae092cb1bcbb91009892867a6e6954321cdc072f6c2d47b21d1a043167b5731f4c5a0e360859a2356f9418701297d373c400b09d926e56321cda8a460b8215497f856a420a300741812f6c520db21d519bb573b61e3608b9d5356f9418701297d373c49c199bae45862d653f8381b6b1bc00ba98927a6e69575432ae147d997f40520d1803519b1544b61eb98d460b498b841583692e07316db41db37234083770721271c3174281b6b1bc2d65458600ba9b7a6e69575432ae052156232a92180a0197d30d319c199bc37012737036089941333b1403255519408a167e1489517d4e354b0094867a6e1d1608aa08356f333b7012140373c419439c199b300a010d2b2405235488168b52374c1e041baa99d12156921897a331675a0e593500b094866e561c1608351db36cb5da2e07334a2d4700b098866e5630201b08aa052156232a92180a0197d30d319c199bc39941701214037370193d36083572b21db56d3007334a2d471a0425551f528a168932a7a52f6600b094866e591c160835325da7395c62104a0c260667b24f972b64ae354d7565ae,
  0x1407e379fb96fb3092c6839bd9e7b983f80500d539c1745b81eb7d499d1921895a247872f6657a41b5086168b28893400baa59659545e0b4589497f8015420a83b741846a116dc1c01fbfcf8e1791c77e147d4e1c04856a1f4930072d6bb0391b508dc800bc98877a68463e2e1639199bc39d43701218036f6e153b3208374c1e041d4e7c147fc790178fcf3572be1fb21dc1c1b5be73b56c116b391b508dc800bcb098877a68163908354b333b1c0414031f4f19407e147dc68e1791d03773c01fb41dbfc0b3bd1b508dc800bcb0877a6b1639200e020200113305244c0c3a0907284f943d7caed8a89667af2b61133a397a4b9200a58b281cad27ab620400260603202b5e07250e023c09af9713343b7b4e0ca6324d7529601139397a4b9200a58934147bc57f4f8c171e0491cda21a9f592005252b0c01092f98199dc472126f6e32083773b41db3bda1ba71b40b2d6a116d78b16b1b47009a8e827c6834302d221ca8d8afd767af2b61133a00a8a58b96072d6b2f48b01d1c04b5731f4c3608336e6e1273c49c19992f0801b3bd71b40b2d6a116d78353c1603197769740d2b240521531b50009a878256503022148f083371374cb01d1e04b36c1d482e072d688015b5be85b800826d34301a781db36cb1712e0732082d68356f80157012b5be85b873b56c116b2d0a016fc2092f98199d43373d009a826830190c77de91649fb9215300876956502214740317451943b81e9c19b7d499d19218955f477e9b30400a0a01bb9d438297580d2b540d2405539f235abe1fa01ac1d0a3cd092c3f839fb9bdbf00916956502014640b458c4988b61e5a0eb9d559a200ba9556465f0003260722aa1c1202ad9611334c0c4b8f7413777805243a094f943d7c00aea978380e130f5f3661a91077661065215d740f3863ada7794f94af5d3d7c00a9873921334c0c10024b951322aa1c0621adb15fa800ae654e390e212138095fa83b5d6410280667b22b6407280f38275f63ad00af873c5d072f692d658215560e858b5b88480b477e400a4382540d519b458cb61eb9d559a2941893d198199b300a0197580d2b2405235aa01aa3cd3149bb469d4390171e0418038fc653991d4e173f1b5021538dc8092c3f8381b69fb900877d6914e0300a019a190d2b9dc424057212235a716fa01a3408a3cd374c90171e048fc61d4e7c1499417b3e333b1b5021538dc8092c6fb39fb900877e6915ab041f4c1d4e3608356f333b7012140373c419439c199b300a010d2b2405235aa01aa3cd90178fc67c147b98500d539cb81eb7d499d1921897231b5021538dc8092c6fb39fb900ba94877e69565416370b458c497fb61e420ab99c4181520d51987a147dc68e1791cda21a4787a15a580e22055ba3255821538dc83f839fb900ba97877e695654230213371121600f04,
  0x1230a4181437f520d480b519b458c4787b61e580ebbd65ba3961893d198199d310c0195570b2ab9459b4222de160391c7559a194057a4a41ba90ca7791513092c3f839fb900877f6922010d310b2a9c1922de9bc391c7705e7eab9fb9092c6813994100871513bdb21d6a11b573b16b6d7836082c07354b2f481c041f4f7e147d21559d3167ba1e5a0eb98d838a5987417e46131b508dc857a4a41ba90ca779333b7b3eb7440087681513116bc06d85be1f420ac1d0bd9e3f809017500d8fc65399008c7d6854402182420a3f7d540d519ebc1fbfc041846a116db884158189440b49885a0ec1d090178fc653997c147f4f1e04836959661d482e621b508dc857a4a41ba90ca7797b3e00876846151302113313224c0c06004b950326aa1cadb1641067ac052478133a09af5d39214f943d7c0f3863ad00a9870c072d6b316ab01d8415b3bd83b76a116dc1c01fbfcf8e17818991c7b573440b7e143608498e7d3f353cba1e1639b962bd9e500d539655923f7a1b508dc8333b7b3e9941b744008768462e15626bb01d2c07b573316a36088415354bb3bd83b781891c046a11440b1f4f6d85497f7e14420a7d994181333b7b3e3f7a006853462e1a15961db372b16b34082c07374c3149b5be1e046c111d4e6b847c14400a7f9a4382333b7b3e0068553e2e1a1592116dbe6bb7b41d8215b372b16b816834082c07374c31491e041d4e7c147f9a540d539cb81ebb8e858b480b5180457d333b7b3eb7440068463f2e1a157a39bd9e3f807b3e99411745478d00b98768512e15624b34081c0437701f4f72127eab6fb31b50333b00877069155e041d481f4f2e397e75bd9e3f7d500d440b539c478db81eb74499417b3e146217606937498831675a0e595e57a41b5086168b28893400baa5965437d49218b61e9557b99c2262520d51757f40180386168b28893469371760498831675a0e595e57a400baa596541462b884156c1183696bc02e39be1f99d18189c1d09218440b901795d5478d8fc6b81e7c14bd9eb79b7b983f808dc800ba96877e68514816758f9bd2838a9418460b93d4458cb61eb99c520d86168b288934316749885a0e595e57a400baa59654502214628f2357838a9418460b93d4519b458c1544b61eb9459b4257a486168b28893400baa59648301760579418227493d4519b1544b61eb945163757a486168b28893400baa5966954379850747a1423577de0943715ab7f4f1e041d6057a41b5086168b28893400baa596695416379850747a1415ab7fc790de23607d4e354b57a486168b2889349fb900baa59669541d16607036087212333b71c314039a19194099d19d317e3792180c0195570b2a57a486168b288934092c6fb300baa596695434231660c39a1970129d3173700c0136080b2a354b333b22de1c04140391c71f4f19,
  0x1519b458cb61ebbd6960cb3bd83b771b46a116d24b945160319407e266922151300870c052357252b94180c0193d1092f98199dc47223ba372153a41ba90ca779559a9b42160319407e2615130b2d6a116d2469220096870c814024520d498e519eba37bc1f9738c1c1a41ba90ca779559a353c160319401513bfcf8e1791c77e268dc800876d241271c36f6e9a1932089d43373d18031745b81e3572b7d499d1b21d9218b16b955f2c07478a2f69823331509738b5be73b56c116b62bb9d542657a4a41ba90ca7791513692200877e261271c36f6e9a1932089d43373d18031745b81eb7d499d1921895a2354b580e1c045b671f491b5057a4a41ba90ca7791513bb9d73b597386c116b6269220087553150d49218b61e9533b98d5175460b1760495e57a4a41ba90ca779bb9d97384589801585b86c116b62542669220087827e30331893d497a3b61e5a0eb98d5987460b495e9533315d373d180317395180457d3e0ab3bd83b771b441841b5057a4a41ba90ca77915134382bb9d00876b5562072d682f668015580e858b5b8800825649305e339bd2009587825033083371354bb01d1c04b56d1f4900b236311a5d6db41d3007b1712d68320880153770858b7212480b6fc247872f669819580e9dd35ba39618953393d4b61eb9459b42353c57a4a41ba90ca77900bab287827050441739675a0e308f59a2235757a4a41ba90ca7791513009a95878250331999c29b426e1216037370193d36083371354bb01d1c04b56d1f4930072d688015b3bd83b771b46a116d38858b480b453347872f66580e9dd35ba39637bb261b5057a4a41ba90ca7791513692200877e5426072d6b3149b01d1e04b3721d4b3408336e373d6e12180371c317429a19992f0801b5be73b50d2e1b5015139dd30b2a2205255821532f66580e5ba357a4a41ba90ca7790097876d382e6c110c016b84092f402198397c14bd9e7b98500d539c1745b81eb78c3f7d8dc869220b2a2205255821532f664787580e5ba39637bb2657a4a41ba90ca77900877e5445338f2357316d9418b41d93d1b171981932089dc437707223b3bd83b76a116d244181520d51987a149b427d3f353c160397d6498e194657a4a41ba90ca7791513692200bb877e54266730785a0e838a5987460b457d3e0a43851b5057a4a41ba90ca77900876d484034240b458947878015580e856a5b6730072d6b2f48b01d1c04b5731f4c3608336e6e12b3bd83b771b41b5057a4a41ba90ca779498e353c16031946151300bb87726b23429a19160399d119469218ba37972355a09d31c01f0c01bfcf95570b2a8e172274916451987a147f227de0bdbf092c21538dc857a4a41ba90ca77915130087692223bbd655a0c01fbfcf8e17916451987a147f227de0151357a4a41ba90ca77921538dc8bdbf00978769,
  0x1d66b22870c0097541a2324354b2d651cdf560e316a59238428092c25585ba36b2295d241817d99bf9f458cb61eb99c7f401803153e7a33520d5138bbd617429a34870c009769541a23491e0430df1daa7fda6fb3092c68116d37bd9e7b982558bbd66b220b30174295d29a34870c009754511a38178dcb91ca9e1a8a16a15a895422058fcf2129be1f0801c1c1a3bb0d2e870c00bc6d240a37072d652f69560e827759a50d2ea6326c11881669df8b5231491e0495d51d4eb81e7c14b79b7b98500d53377f40180317341541092f98195ba39dd3bbd66b22870c009a97541a34528a161e0489c91d4b8e17342491d0316ac01f8428bdbf68116d372d65560e5923458c8dc5b61e7a33bf9fb99c7d99418125585ba3bbd6092f870c0099976a531a1637ca8a16901789518fcc1c04a01a1f499f5930242005356f232a70120a01a3bb73b50d2e092f6fc2870c00be998c7c6d6a2c241a37cca01a8e179f598dce2005232abc1f0a01c1c1a3bb0d2e6c11692891ca8a1689511c04856a1f4930242d65560e5923bf9f4181520d519b458cb61eb9457d3f353c25585ba3bbd66b22870c0097541a1708340b478a497f8215420a81b63f83008469444028d09017c01f8fc98dc5bdbf88167a1468118b527f4f6d781e0483691d482e07870c00be7c6a34302c1a241aa1cc9f598e1720058dce232abc1f0a01c1c1a3bb0d2e6c11698391ca3e0a8a16437f8932480ba7a54787870c00be6a594440240823072d65315d560e2f48377059a21c04721294221b236fc298199b4216281f24b3bd71b45ba39dd300976b542207316a2f668415580e81895786440b478d497fb81e420ab79b3f80500d53337b4d2d471a285ba3bbd6418483b700976b5416280315441940b61e7e14b99c7d9900ba7a531633031544193db61e365db99c3007520d2d68518080153e0a858b437f48282f481c04bbd6418483b7b3bd1f2400976b541a1628652c07560e315d5987373d460b1803458c1544b61eb99c520d51265ba3bbd6b3bd2f481c041f2400976b54481a16286b2c07b01d316ab573841536088189333b440b1403478d1940b81e7e14b79b7b9883b7b3bd2f48354b7d4e00ba6b51481d1626221b231f24009997946b54220b478d497fb81e420ab79b3f80500d53997c147bc58c1791cd4586a21a560e9f5959a52005a6328fc9235488168b527f4f25585ba3bbd64184a1ba870c00976b541f2407316a2f668415580e81895786440b478d497fb81e420ab79b3f80500d53997c147f401803173c34087b4d334a2d475ba3bbd6418483b71541377072126fc271b40099976b541b2398500d7aaa539c1745b81eb78c440b4787495e580e57652c072f481c04315d5ba3bbd683b7b3bd092f377072126fc271b4870c009997946b541e1a22168b288934870c00a51339,
  0x1958b7c736c029b500d55a05381b61ec01f4028bb90bdbf68116bbdb25d856a30072f481c041f52870c00beb88b6c44362c1a020211360f205e0f0200617607253c09395c260629630527ac1cabb05da7621065d94d933b7bafd7a61b133a2b6167afa51300a88b000b4787495e580e57652c072f481c041f528a168958457d3e0a83b741846a116d7431601b5a6953438254225ba3870c0097221aa3cd9f59901720058fc923542558a1ba8dcebc1fbfc06a116d746953c1a05422009789583e7a1414627d4e354b1c041f528a1689542205212908010b309a19997473b50d2e25589dd37f9a54221b5a870c00976d74351c508fcc2c07a01a2f699f5982782005356f232a70120a016fc2092f25585ba37f9a54221b5a31600d2e73b5a3bb0099976d742f080198190b2a9b62220521599e1aa3bb73b50d2e6c116b60153ea1cc7a148e357d4e354b1c041f4925589dd37f9a542269531b5a0097316008336e373d6e12180371c31742009b723414621999c29b426e1216037370193d365db3bd71b49dd3153e7a147d4e1c041b5a1f497f9a542200976b316005215923549e1a8816a3cd8bca90178dcebc1fbfc0a1ba6a116d5a8fc67c147b4d25587f9ac1a054226953870c00971b5a1689548bca2205901721298dce0801bc370b309a1999c26e2373b50d2e25589dd3334a173f8fc67c147b4d7f9a5422870c00976d1b5a6f340870123723009c726e32162323173f36087c1435727b4d334ab21d1a04b56d1f4930072d502f391d358fcf477ebe1f400abdbfb1bc81b66fb33f835ba39dd343827f9ac1a0542200976953328816a7a58b52580e1e0457651b47870c005a2d1c500b498b45868415560e8369596600805a462f3915858b8369480b2e0745862d653149565f1e04943400bab08e806e461c1a1608341791ca8dc58a167a1489517d4e870c008e7e1d351791ca8dc58a167aaa89511c34870c00b0948e806e461a160834158369858b2e07480b314945862d651e045635870c00b094806e461c1a160834199bc39941701214037370193d009c6e371623723408b21d373db56d180330df15411daa7fda98ae95d5b81eb79b500d53331738b1bc6fb3092c68116d347b4d334a2d471a236b22bbd6870c009754226a8428300741812f6c520db21d519b458cb573b61e3608b945353cb1bc00ba6954322c17381fbf9fbdce520d8c17519b91c7b61e7e14b9457d3f1603193d3608356f8fcc7012a01a6fc215419f59981920059b30232a0a010934c1c1a3bb73b50d2e25589dd3bbd6334a7b4d1a2300976d54340d519e5333bc3717420b2a9a192205992f212925589dd3bbd67b4d1a2300976d540934521e048a161d4b895434082205336e21296e12080173b50d2e6c116923373d1803153e7a33520d513871c317420b309a342558bb,
  0x11d5188168b02b5be6c116b0f6920870c972200bb7a33211c041f4f1b4a7e1432087d3f353c16031946ba237bc515418c17981991d09dc43770c01c720f9bd2941893561d518fc988168b02870c9722006b210f4a1a0432081f4f353c7e1416337d99520d519bb61eb9d5941893561d5155133770720f7bc58c1791d0c01c8fc988168b02870c972200ba6b212338334a2d471a041f4f7e141633bb917bc58c1791d0c01fbf9f7d99520d511bbdbfb9d5941893561d518fc988168b025513870c9722006921201ebb91b79b7b98870c00b869511b723408b21d3309b56d30072f392d655b88565f480b477e400ab1bc81b63f8368116b1c377072136d1b458cb61ec1a0bb9d4382b9d5941893561d5188168b02870c972200552113178dce91cdbc1fa21abfc0a1ba9f598fc988168b02870c00c06b211c072f392d655b88565f480b477e3149400a1e0481b63f831b4a681132136b0f1d5188168b024382458cb61ebb9db9d5941893566d1b9722870c00725521138a8215465f816857652c093213b5be85b873b5941893561d5188168b02bb9d870c9722006d55211b041b4d1f4c7a1436087d3f353c16109bd21d5188168b027f9a1544b61ebb9db9d5941893569722870c007255322113c26e2398199d431803009a7232161410072f6c3149b21d1e04b1711b4a00b4332c1c09c26e2398199d43334a180315441a04173fb61e1d357c14bb9d7f9a540d5106539fbe1fc1c173b543856c02bdce7bc58c178f104586560e5ba6a80091ca1f5259a29bd2b9d5941893569722008b21020b498e477eba1e400ab79b3f8000b8514442061eb79bbb46500d18035399173f55a07c02c01f720fbfc06a1169091506b9d594189356bdce8c178f1091ca9722008b6c21020d539955827c02420a720fbfc041846a093513519bb61ebb90b1bc81b63f83b9d52d654586560e5ba6a80059a2941893567bc58c178f1091ca1506870c9722008b6c6921097e4639400a2e074382316d540db41d5333b372173c00bab0807a5a503e352c1308373d334a18031a04173f1d357c147f9a540d539fbe091f527bc5bdce8c1791ca008e8b6a695044342c1409241b4a316a3209842816337d994181520d55a0c01fbb90870c00bebc8b7a6a695044342c093317387b4d334a1a24316a84284181520d519b55a0356fb61ec01f7012bb90bdbf6fb368116b0f73026dbba21abfcfa1cc7dc69f59b9d52d654586560e5ba6a80059a294189356870c9722008f8b21101999c29d316e120c0171b40b2d09299bd294189356972200726b210f38bb90870c008b6954322c17092d6a110a0169900d31ba1e9c19b744994109299bd2b9d594189356870c9722008b6c211506031940173c7e1434087b4d334a1a02154198199dc437709bd2b9d52d654586560e5ba6a80059a200be,
  0x13851068c17bb8e437f91c7559a480b7e1445867b4d3309560e1a04b56d5b671f4930072f69478a6bb77d3fb9458f201d16591300832c17250a438541816c11520d6964559d9017ba1e8dc55198b78c3f7d7a14440b7f4f49881e045a5057651b47478a6bb77d3fb94521028f201d1600832d171423a5a61300591332881300a613c98813008f2054881300231c518813001d1616870c8b130088135b240000a300552400008b132b2400000d050d5381519e400abc3743856c116bb78215851c81893f7d440b6990559d498eba134787580e5ba657a1a80092188a16955789540b2a2205870c97222102002400199dc49b42721216036f6e153b32083773b41d354bb3bd71b41c50b16b6a112c076db8316a99d12f66580e5ba6a80057a19218955719466990ba138a1689542205870c210297220085241c3d365d18031b4d153e7a147dc68e178dcebc1fc1a07f9a540d51803e0a437f480b45898015bfc0b3bd83b741846a1c856a3013539c1745b81e91cab7d44787580e5ba6a8008a16895457a192189557220597222102870c00ba2413ce8c17bc378fc66c117c1c69dc7b200b2a9218955791ca8a1689542205539c870c2102972200b96a241c116db569bf7262bc1f9a19bfcfc1a0354b9d438e17540d1c0418038dc551981b4d153e1f5291ca8a16895499d1921895571745539c9722870c00b97b6a2320116db569bf7262bc1f9a19bfcfc1a09d438e17540d18038dc55198153e7a1c6bb782137d4e354b1c502c0791ca99d12f66580e5ba6a8008a16895457a11745539cb81eb7d492189557220597222102870c00ba3024139e500dbc37559a6c117e1469dc0b2a921895572205870c97222102007c7a6a52241c0d5126559a6a117e1469dc7b0f3f7d440b495e6d7891ca47871745539cb81eb7d41b47354b7d4e1c502c072f66580e57a1921895575ba6a8008a168954870c972200ba823023131169bf6b84bc1f400abfcfc1a043828e17540d8dc5519800907b6c523e0f03173c19773478832331491e041b4d7a25520d519b1544b61ebb1c0d2e6c116b0f692055131d5188168b02b9d59bd294189356870c972200210265565f2c07478a2f6931491e041b4d7a25520d519bb61ebb1cb9d59418935655131d5188168b02870c9722008321230b457d478a3e0a827841813149353c520d1e04160351981b4d153e7a1c498e19461d5188168b02551343856c116b0f6920870c00bb211c072f69316782155a0e818957864406500d53252d23331c59a2b9d5941893565513438585b86c116b0f6920972200bb7a211c178dce91c7bc1f7e14bf9f7d998fc988168b02c1c16c116b0f6920870c007a532125083572374cb21d1e04b16b1b471d5188168b02b5be6c116b0f6920870c00322d21236556db2c09b1716f6e092959a294189356,
  0x1be0006b90545044303005103c16c0000c100856c000043031169036b00006c00baa000006b001aa3009f0700a000ce8c0200bd02cb8c02009f07147fc77d2190177b025501410769038f20008c027e46070041070b450449070046079dba010055018eba010049071eb701b90500ba010e57a15b889218480b95d5478d59139722450400b905147fc77d2190178dcb55829e1a420aa1ba41846a116db8841581893f7d7b0269038f20a300832300450403bb91870c7b0200690345b81e1625b70100ba690344140100b7013e1401007b020b477e4586400a56644382900f540d7a14539f7f4fbe241e041b4a32083773b41db36c2e076db8498b316a8415511bb1bc81b63f8368056b01b9457d3f353c16032d1c21021d168323001401106c1131096b01006817054c1e0436081b4d336e7a146e127fc773c490179c198dcb992f9e1a0801a1ba71b40b2d353c7d3f9b421d168f20a3000d05006b17011fbdcebf9f8c17520d91c7559a51067e1445897b4d80151a78c1c185b84385353c7d3fb9458f208323006d3017109f520dbe1f5106c1c143856c116bbaa01abdce9fcb8c1791c7559a7e1445867b4d560e1a045b671f497d3fb945a3008f2059131d160068311709147b987d21500d8dcb55829e1a420aa1ba41846a116db8841581893f7d440b539c478d4988b81e5a0eb7d457a1921895d29a096925bb467f401803972259138323a30000161403b56c1172106b2d33090a01b56d092f307798192d1c9d436925bb4618031d160d058323009a1614091791d08dc5c01f7a33bf9f520d5582420a417e460b458c511bb61eb9d5498b9418841593ddbdbf81b66fb33f838f2097228323870c1d1600ba69162533520d7bc555828c17420a91643f83417e511b6877465fb9d59bd294189325bb461803171c31675a5057658f2021020d05832397221d16002d141c178dc59164511b7a1468a8b9459b427d3f353c576531675a507f4f1e041b478f20210283231d16231c002d17141c147b987d21500d8dcb55829e1a420aa1ba41846a113f7d692c440b0801539c478d0b30b81e9a19bb469d4349885a507f4f1e041b476db88415816899d1b7d4a3000d0583231d1600932d192572b21d3462b5be73b56c11692c08010b309a1999d19218955fb16b57652c26bb469d431803152517236bb7478a0d059722008323116db569bc7210b01d9bd2b3729418340893a13309560eb56d5b6730072f696bb7373d18031525172397221d16591300832c261eb9d5bb8e9418480b93a14586560e5b6730072d25b7442f69478a972259130083152534bb916fb3092c68116dbeb41db3723408374c1e04b16b81681b47478a6bb71723333b7b3e1d168f20870c00832d152508374c333b1e0414231b472c25353c1d16008317231fc1c1bf9f6c11520dbdce69,
  0x19fbe00520100000d550151030052011fbd02c10000]

theorem accepted : checkW (cnfC 3 32 E0) fk 8 words = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_27379

open PEqualNP.Outside.L_lib_27379 PEqualNP.Outside.L_lib_27379.Chk in
theorem PEqualNP.Outside.L_lib_27379 :
    ∀ (E : List (ℕ × ℕ)),
  E = [(0, 2), (0, 9), (0, 28), (1, 5), (1, 17), (1, 25), (2, 12), (2, 15), (2, 22), (3, 8), (3, 20), (3, 25), (3, 30), (4, 7), (4, 8), (4, 20), (4, 22), (5, 22), (5, 24), (5, 26), (6, 9), (6, 22), (6, 28), (7, 14), (7, 21), (7, 29), (8, 18), (8, 29), (9, 15), (9, 19), (9, 27), (10, 11), (10, 13), (10, 17), (11, 14), (11, 21), (11, 30), (12, 19), (12, 27), (12, 28), (13, 20), (13, 30), (13, 31), (14, 24), (14, 27), (15, 16), (16, 19), (16, 22), (16, 28), (17, 18), (17, 21), (17, 26), (17, 29), (17, 31), (18, 25), (20, 23), (22, 23), (23, 26), (23, 31), (24, 25), (24, 30)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE
  subst hE
  rintro ⟨col, hcol⟩
  exact checkW_sound _ fk 8 words accepted (col_sat 3 32 (by decide) E0 col hcol)
