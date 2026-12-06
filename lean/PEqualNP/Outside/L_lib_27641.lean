import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27641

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

def E0 : List (ℕ × ℕ) := [(0, 5), (0, 12), (0, 20), (1, 4), (1, 9), (1, 24), (1, 28), (1, 48), (2, 19), (2, 25), (2, 44), (2, 45), (3, 4), (3, 28), (3, 41), (3, 47), (4, 40), (4, 44), (5, 18), (5, 38), (5, 49), (6, 8), (6, 10), (6, 20), (7, 16), (7, 20), (7, 53), (8, 23), (8, 36), (8, 42), (8, 48), (9, 11), (9, 25), (9, 44), (10, 24), (10, 31), (10, 36), (11, 22), (11, 24), (11, 31), (12, 18), (12, 21), (12, 43), (13, 18), (13, 21), (13, 37), (13, 46), (14, 15), (14, 40), (14, 44), (14, 45), (15, 26), (15, 29), (15, 53), (16, 23), (16, 39), (16, 42), (16, 48), (17, 19), (17, 32), (17, 35), (17, 45), (18, 50), (19, 27), (19, 51), (20, 22), (20, 23), (20, 27), (20, 30), (20, 31), (20, 34), (20, 38), (20, 43), (20, 51), (20, 52), (21, 32), (21, 35), (22, 25), (24, 33), (25, 51), (26, 34), (26, 40), (26, 52), (27, 35), (28, 33), (28, 49), (29, 32), (29, 39), (29, 45), (30, 41), (30, 47), (32, 37), (33, 36), (33, 50), (34, 41), (35, 43), (36, 46), (37, 39), (37, 42), (38, 47), (39, 53), (40, 41), (42, 46), (46, 50), (47, 49), (49, 50), (52, 53)]

def vcl (v : Nat) : List Nat := (List.range 3).map (fun c => 6 * v + 2 * c + 2)

def ecl (e : ℕ × ℕ) : List (List Nat) :=
  (List.range 3).map (fun c => [6 * e.1 + 2 * c + 3, 6 * e.2 + 2 * c + 3])

def CF : List (List Nat) := [[6 * 0 + 2 * 0 + 2], [6 * 20 + 2 * 1 + 2]] ++ ((List.range 54).map vcl ++ E0.flatMap ecl)

def asg (col : ℕ → Fin 3) (x : Nat) : Bool := decide ((col ((x - 1) / 3)).val = (x - 1) % 3)

theorem lit_pos (col : ℕ → Fin 3) (v c : Nat) (hc : c < 3) :
    litVal (asg col) (6 * v + 2 * c + 2) = decide ((col v).val = c) := by
  have h1 : (6 * v + 2 * c + 2) / 2 = 3 * v + c + 1 := by omega
  have h2 : (6 * v + 2 * c + 2) % 2 = 0 := by omega
  have h3 : (3 * v + c + 1 - 1) / 3 = v := by omega
  have h4 : (3 * v + c + 1 - 1) % 3 = c := by omega
  unfold litVal asg
  rw [h1, h2, h3, h4]
  cases decide ((col v).val = c) <;> rfl

theorem lit_neg (col : ℕ → Fin 3) (v c : Nat) (hc : c < 3) :
    litVal (asg col) (6 * v + 2 * c + 3) = !decide ((col v).val = c) := by
  have h1 : (6 * v + 2 * c + 3) / 2 = 3 * v + c + 1 := by omega
  have h2 : (6 * v + 2 * c + 3) % 2 = 1 := by omega
  have h3 : (3 * v + c + 1 - 1) / 3 = v := by omega
  have h4 : (3 * v + c + 1 - 1) % 3 = c := by omega
  unfold litVal asg
  rw [h1, h2, h3, h4]
  cases decide ((col v).val = c) <;> rfl

theorem sat_of_col (col : ℕ → Fin 3) (hcol : ∀ e ∈ E0, col e.1 ≠ col e.2) (hA : (col 0).val = 0) (hB : (col 20).val = 1) :
    FormulaSat CF := by
  refine ⟨asg col, ?_⟩
  intro cl hcl
  rcases List.mem_append.1 hcl with hu | hcl
  · rcases List.mem_cons.1 hu with rfl | hu
    · refine ⟨_, List.mem_singleton_self _, ?_⟩
      rw [lit_pos col 0 0 (by decide), hA]
      rfl
    · rcases List.mem_cons.1 hu with rfl | hu
      · refine ⟨_, List.mem_singleton_self _, ?_⟩
        rw [lit_pos col 20 1 (by decide), hB]
        rfl
      · simp at hu
  rcases List.mem_append.1 hcl with h | h
  · obtain ⟨v, -, rfl⟩ := List.mem_map.1 h
    refine ⟨6 * v + 2 * (col v).val + 2, List.mem_map.2 ⟨(col v).val, List.mem_range.2 (col v).isLt, rfl⟩, ?_⟩
    rw [lit_pos col v _ (col v).isLt]
    simp
  · obtain ⟨e, he, h2⟩ := List.mem_flatMap.1 h
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h2
    have hc' : c < 3 := List.mem_range.1 hc
    have hne : col e.1 ≠ col e.2 := hcol e he
    by_cases ha : (col e.1).val = c
    · refine ⟨6 * e.2 + 2 * c + 3, by simp, ?_⟩
      rw [lit_neg col e.2 c hc']
      have hb : (col e.2).val ≠ c := fun hb => hne (Fin.ext (ha.trans hb.symm))
      simp [hb]
    · refine ⟨6 * e.1 + 2 * c + 3, by simp, ?_⟩
      rw [lit_neg col e.1 c hc']
      simp [ha]

def sig (p q x : Fin 3) : Fin 3 := if x = p then 0 else if x = q then 1 else 2

theorem sig_inj : ∀ p q x y : Fin 3, p ≠ q → sig p q x = sig p q y → x = y := by decide

theorem sig_p : ∀ p q : Fin 3, sig p q p = 0 := by decide

theorem sig_q : ∀ p q : Fin 3, p ≠ q → sig p q q = 1 := by decide

def c_Kw : List Nat := [
0x13f1063909c318490e0703642d284e122c7c380982a4b22f0cb39cde34400438180c4661ac52064250d4290cc2c1a8000000000000478000011d3891830007058d60c804028083400f118220ad100240b264e60081106875038012c4d71500310c841e4002a0390741f0f8100305e08c2a0181742c200bc0d05414014002590c,
0x127cc7138fa254f930464090531f81c12c423b0c83d8922acce000001b0e30011311c00350000a072290403dc002a88a188bb09c0034c3a28cc90d85b1b8cd2750a2b068181353c10522077370eb224931740036d2d0011a0012000119001310011f000370008e1fc000b8631440043c00000a72b4001348c194911a4d22e057,
0x1455330013245cf3470f5000ff2f8003286f19c132cc0042478410f80f11240c004a80000129000004a00000127000004980000125000004900000123000004880000121000df000ae3b4002c03b29881164bf1ed022bc00404cc13116374944ad0d3bcd51e8563f49e3c4da0005c4b8c346cc5308ee4d8fb3a897268b6294a2,
0x53000134078b9110343612c0c0820f44a2407d394764512f3f8c4000004444517c74214b5280ba184120000033d00000f4104211c4800fc5826c862dc4f00107420001408f21cb43a4e8154f21687306c6d23483098482f400]

noncomputable def c_K : List Nat := unpack 10 c_Kw

def c_P : List Nat := [
0x1434a142c971600f0381316c9604ca0000560410e455444a47c254004f5434a07c254004dd4249c7c2540041d414987c254003a5404947c254003453f4907c254002fd3e48c7c254002e53d4887c2540029d3c4847c2540023d3b4807c254002253a47c7c254000bd394787c254000a5384740242c0012d374700242c0008536,
0x1014f51343d0d41f1305803d0e5105b2591402513218b2034b53c4c6041111e8c312c680706d514851045402cc52145306ce2020e511102039011e464078674a80d340b94f400188562c0e00406a0e8502a8fe47127518cf414ce424cd350981385d35d03134e22087820502308103650131d0041d4112d37000c42106d51407,
0x130c4b4950c1a01c1901e1b54519cd40dc87214414080e1500b4045e3148514c1b2e53d00062158b00406a0e850248aa368fe4712638d48064c134cbd348480883e0a44728c41288bf4f80010844255471d0b713cbb138f8115200c4fd3911f158fb38cf60841605019314f3344150b0ae0001a030ad0c01d0ac0a010090a038,
0x102513265112285803c0e04c5b290131ec00158104510f524742dc4f2ec4e3e045480313f4e447c563ece33d82105814064c53ccd10542c2b8000680c2b4300742b028040346a25802255471145f0e0053d44d0f43507c4c1600f4394416c9610c89450093780a44c86374882c80d0d0162d4f10cd040250d31810488d54447a,
0x1500214d8004b01e3d0ab5300e3fc7c40c87458030d816464600d4880cc2d3700a0981f37c890ac36109472500236c5724c1225c6a320010300432c2502c300a538000cc46808111002b54b394d33d0cf3cca2358f8114fb1d4a13c8fd414f408418050f7318f3344150b05a03c1a030592841d22cd14fc0027856078164354a,
0x10680c0742b02804034172b8002ad4c3d44d024281600f0e00516ca40f43507c4c000560e92c2b0183e10f5382e08c500950e4a8153a90f4a52b39d10085363a5400012c4754d084f7390f3344fc1141a030f913cfb38c1d360b61d016050bb138192dd200c51d440e643ceb438240b91f35c231412a05529230150dcb94f4e9,
0x100062158b0380101a83a1c8cc4692c4ad530706d5146953cc554485540002c0e01a872450525480b1547d144c7390082007838c8520d11000e014884315510e06f2a8711185002c4c174551044f1ac4b4dc001c85221550034b3218b53c512024c6041111e8c312c002c1143106953c453f4e43ece33d821058143ccd10542c,
0x1120220341711ca302c51114272b800250022f0192ac4724c123042625c39320011082932c3e104610fc8d3700a0981f37cea0ac7e0d8160ccda23042244d91981e194790d4764000e3fc7c36c1140c4445803390084642338c1b149524554443d4e3e44f2d8742ec4e064b74803147cd72b46c4754d2fd3e0a53823d3b2e53d,
0x152817120ac000af05c1f0c80c0110b1b4090a0380143d2ac480884728c0b1444509c94008bc06493048c1098970e4c8004420a4cb0f8411843f234dc0282607cdf3a82b1f836058333688c1089136466078651e4351d90003903110c7268bf4f8294e08f4ec001889e158b00406a0e8cc2a8da3f8e5550050e4280f4ab02004,
0x1334401cc3a2e53d00062278562c0e00406a0e933558314844e47c562e874058142dc4f0549b3e14e064c52b8002b54b439441143f0241845152249484045e14c1b388083955449d463fc7c36c11144524754d2e53d00062278562c0e00406a0e8723311a4b0aa45d55040c5164c312cb203468070b52386d161145250e01d0d,
0x13d44f4484b4dc00210521cd5955d2d06819314001583a43cac2bd580c5211391f158ba1d016050b713c1526d1d534f8538b94f4000e8562b10f4b01855c314844e47c562e874058142dc4f0549b3e14e064c52b8002b54b1145f024280e0050f43543944451524048f14c234600345d552ac8c4a0154ad534754d4b41d46c2f,
0x1024282d48e1b4581600f0e0054514916ca40f435000562c0e00406a0e93243d5c008933209551c3e0a4430d82a07c270b4320584118435220dc028df1fc971b8294e000110da0d8cd56c002bd582b46c4a8152ad4c4a4434b4624b8060902e4c4a508cac07c4c08536000560e93243cf41c55a1e08131c833885002c4c17455,
0x1110962b8c957c472a9543200100062278562c0101a83a368fe328e53315e3d45402c72548002c0e01a91414052574002bd582ac472b54b320013355b0dc874080e3fc7c36c11458034648132c2046c634c0061500b4bc80144aa1b8381c55a1cd594045e14c1b388083949a2143b318103145930c4b2c80d1a01c3d44d1145f,
0x101c1a0310d5281f1bc180500027856438140701658802254a324c181182202004124ab034240f0050e56005c4802c300009e1583a43844258ad5854a07c32430070300442c6d024280009e1590e028160e5605281f0c90c01c0c0110b1b4090a0380143d2ac48088171204728c0b144ac00094008ab11c9304800278560e90e,
0x103903110e4020e306c525752b2e0cb081300192f0f0ff1f0db04451149155110f57133558294e08f4ec001889e158b0380101a83a1111759007434a142c641600f0680c16cc607c903d8213d4f2280d628cf4348e53cd1333cf33e0453f5072e8742dd064703147c563ece3059623453f2e53d0009e1590e05120071631910a,
0x1104610d4883700a40c4937cb946803464814c0064bc7036c57320014cd560a53800062278562c0e00406a0e916108cc329650143d090395800c010173600b0ac1c58d210cd2c05529230150dc09194aa000ad584af208cc578970e4420a4411843f234dc0282607cdf3a82b1f836058333688c1089136466078651e4351d900,
0x12c0e01a9144b12f59c911c038149521cca60902e08c504a8154a4431bc804b41a4b8062b8004c4202b425329653346e10c3925802254a32ac6524c181182202004124ab034240f0050e56045d644554443d5c4cd560853600062278562c0e00406a0e8440580a5985e388084000e3955e3fcdb0c8160dc7e0a81f09c8d0f829,
0x12500225c3924c121096532001334820341745d6400062278562c0e00406a0e844328af5a40225c3924c12109653200132c204c0064bd674b41a334822b8002ac37051622b430254510742b0296645d644554443d5c4cd5600062278562c0e00406a0e84405968244700e05254873298240b8231412a0552910c6f200214d800,
0x14bd6d0ac1c58c0a010150dc0919400278564380c480ab5b037051632a800484332bc1a4b1674b8064c56a2b448074d8059684554443d5c4cd5600062278562c0e00406a0e8445ac334b015481634a48c054372a8002bd694acb832c2000062278562c0e00406a0e90e1101c2b1315a8050f4ab0e428120220200411ca302c51,
0x13290245d6f574511485306d1600ce20211b124e5110002c0e01a914461035b81e1947919cd94000e2404240c493fcdb234da468030c816464600d4880dc7e3700a0a81f36cba09c8d0f829104a22500237c7f25c6e3300132c252b0002ad6c484332bc1a4b16745c3c3247023d3b0a53800062278562c0e01a90e4509203042,
0x10dc7e3700a0a81f36cba09c8d0f829104a22500237c7f25c6e3316545d6f0a53823d3b0009e158b0380101a83a4509210862329025c01f09c8d0ac7e0f8290d816104a20ccda250022304225c6e244d93315e1981e39008194790d47638c1b4000e1495d3fc7c36c11144520a53823d3b00062278562c0e00406a0e91424842,
0x11b8da02896008dd1849528800248ca378415cd710ec9c1acdc044e6268531d8a7264c91d4ad00062278562c0e01e09c4d5725c1035b919204cb081300192f5b4430980d090c00643c014bd09c930fc3917c445ad155110f57133558bf4f800278562c0e0040621a83a5c41e1947919cd94000e240423fcdb234da0c8160d488,
0x145092109324657708d1800c525491b0bc730e8002c0e01a914459335d82f4c806468034bd6d45c110346a4c4203680a258023297337461254a2100290fc8d0981f37cea0ac7e0d8164648f0d4760a53800062278562c0e01a90e450921083240575078651e4673650003890108ff36c8d3688f4ec00189020cd74004c915ccd,
0x15e96d4b8060346a4c4202580232973254a2100290fd7837cb946803465774cd7645c7c3f80e405750cd7400062278562c0e01a90e45092109025e4160d4880dc7e3700a0a81f36cba09c8d0a538000323783f5e00a37c7f36cba330010f82932c66104a22500225c6a0316d324704b8064c4813746000062278562c0e01a90e,
0x1104214d800278563810e21442249035f4252b000328012ad6c3346e0346a0009e1590e320ae480975f17a10c26300192f42724c3f11022124f6454a043c7b228830481321d0803cbb2605326c9c11c670e9712fd3e2253a00062278562c0e0270101a97b0e872549325dc5308d185b9025e400278562c0e01a90e4506224842,
0x1330010f82932c66104a22500225d7c484332bc1a4b0154ac500882e094a61c8384a443324701bc80085360009e1590e1c042248324bd7e028df1fcdb2e8cc0043e0a4cb1984128894008975f1210ccaf0692c0552910cc91c12e0192b14131204dd180220b91800d330e82529917148725405002c5306ce20211b124e511055,
0x14208b3d89814c480889b2704719c894e800270440ed8300d1b0bd1704532018da02931080dd0f8ca600df605195fd2f5f8335d1035f4001889e158e0438702144224982038ff1f1011d91600c340591b2e4373a80040832460df60429105730fd780004224832328de6003a4c8061c9504c48114c23000854b9195fc7f37978,
0x1620002b5612bc8225c6e0009e1590e1103a2a8cd61c44390084098138c1b3780a1480b36c1114452000e0150dc4603245d86028db044df6051600c335d11b0bd0311132018e40212f2011908ce306c6e0e05254073298240b9312e023140214d800188e01c0853712b6156c2a800484332bc1a0009e1590e030ac4b58420c87,
0x1628074348b42c6d071630e005054370f4242a800031842b56125d7c484332bc1a4b0154a5884ad850ed833746110029324121143f0fcc82498200062278563809c43870214426244440974390080c98638c1b458031495046c2f1cc3a4c8064c42032801335874657f4bc432ac8c1544100062278563810e21444320dc0e929,
0x124c123200132c3e371854a8154b41a034172b800335872ad8b2b56100062278563810e1c085258440e928630064bc804cc401b838330011cca632c3e0902e371854c4b808c504a8154b58a32447054370853600062278563810e1c0850e8ac4a0ab62d600e00505cd802c2b0f4240716303184484330009e1590e0e8ac0512d,
0x12b8773706a5ec4b4dd07504a74f0001889e158b0380782701063c3e371883280132412248022558d034172b800335872ac8c4a18c2b5610ed83114272f0193042625c39109892fd3e0009e158e02710e188702158e0143d2ac390a048088080104728c0b144001103a03095634050f4ab0e428120220200411ca302c5125002,
0x10191761931080dd0f8002c0e04b86a451181503232d92260d72b8d53386a0710433c6d51509334c55444e174532444d119075044b4dc0038068360841c5911184c174706384f1ac4b4dc001889e158e02710e21590638841e083388711184c1744f3350833d05338813dcd4260d92f10f1eca82c01204ca52bc0f3747429cd7,
0x135898354ce4bc80410cf1b838424cd1cd121c5912159041d4100062278562c0e0270680e0d81210e13d962e1300192a64d331000027856270384392e110cd65426300191097a2f42724c3f2fd3e00062278562c0e04386a45045650154b5844a48c034242a9870f0052b5610ed8325c6e0009e1589c0e10e3352a111935d932,
0x12144565052574c4515151606c0706b2b8d6260d53dc5131c801e0833884c1744f658856404b4dc001889e158b03809c1a03836048439980e496008425e8001889e158b03810e1a9142509265c39258021097a24c123200133595254a3118221159432d920cd741547d40d6e390084642338c851495231145454581b01c1acae,
0x1000622c0e0028921086a450c8669810cd7440d6e3780a4642336c1114952459761cc3a4c8064bd674b41a2b8004c4203743e2b4252ac6532801020043346e0346a000622c0e00286a450c825d99004cb648cd6552f59d2d610ad0c00a010c9048090609265c0d090335d0551f49528c3c015035b8e4020460883b60d1908ce3,
0x167c3e329803700a37d810cd740006224842369184099e671151606c07000188b038068028921086a6743e329803700a37d810cd7440d6e4659b4bc7036c573219a000b03800a248421886a4519c54873564855fc5308c002c0e01a9144b91966d6e40974464600c9803700a37c7f36cba330010f82932c66104a22500225d99,
0x13680a37c7f3300132da02bc1a4b0154a4434b97f374604ac50460030882e45c52094a61400b1c95014c1b3880846c49394441544108536000e002892108853210368404024650346a2a800258022b425254660000a248ae32da002c511485306d1600ce20211b124e511102679195fd2f1c0db15c5510400188e024842214c9,
0x161932019195fd2f10d280552d0692b614ae68131080dd0f8ca688335d103684c967c55104841e083388711184c1744f3350833d05338813dcd4260d72b86a67443098c0064bd09c930fc4460c0b0d03a0143d0d50e660bf4f9075044b4dc00278562c0e0270680e0623604868c7f379803300100092108c80c8ca688920c980,
0x1328014b14c324472a8002bd582b54b07c4c000560e90f3d0081107246900331a7040c7268c3408e4020801e0e306c833ac00380c421053699a4274bd1e4de00062278562c0e04e5a568c493d8d92f08a20ca82c08742039424a52bc6924c9814c7429c9b2c4773981063ca74f0894e800278562c0e018878271a400d1b0bd17,
0x1355144448a1a97b290b0038130ec9c044b12a4ec04cca268531e172264c929d3c00062278562c0e04d49c6a9a84045e3880846c633947d000563803a43cf4020441c8556a4874080e0d95b3fc7c36c1145803464814c0064bc801b8381c55a4cc40331a70003a43cf4020441c856469006a0801b8384b8061c55a4c4204cc1d,
0x11491a405ac23d1800d006a11b0bd32568700e1171486f2a85002c556a4f51345803d0e5105b25914025132f86a5c4001889e158b03804414872020104403a6ac8f46003401a846c2f4c95a1c03845c521bcaa1400b155a91cd5914da61145f024280e0053d44d0f4351600f214774394416c96360984500944cbe35cae314cb,
0x14c5ae4bc801b8381c5ad405ac000e0110521c808078ae3d11a6bc472a800320012b54b3355b0dc874080e3fc7c36c11458034648132c2000044020ae469004c5ae0192f10d3310128054cc52d2b1b0ac000ab5312d188240b931294232b0214d80011008078ae3d11a400716b40b144521547d45803390084648f38c5e000e0,
0x1229106ac0e04c001889e158b038012110521c8080e8106c9b03d44d1600f16ca42bc1707c3243807030044345a02c340005638044148720210a0edb11b0ac0012a054ab5312910d2d1892e018240b931294232b0700e06f2a85002d330bc5518d1a6bc214d800110521c808078e02b8f46c0002ad4c2b54b4b41d334404c806,
0x11c92a4bdb60552910d2d1892e018240b931294232b0700e06f2a85002d330bc5518c214d800148724a91b6d4683d1b00700c2bc1707c3206c6403004429b102c340005638044148720ec086d030028042b158034172b9b03d44d1600f16ca407c4c43807434df041b20edb142c6d0242800062278562c0e004844148720e5b3,
0x119894008ab19493060086d0971c4480884719c3a014396cc73564294e0001889e158b0380120f044210526e4064c4814cc40460033300145c11324573680a375b74bdb6405ac46db5000e014872328de0c92a6e00e3fc7c40c87458030d816464600d4880003246900375b70b825188232b12c054700e12910c6f200214d800,
0x101d120250f524001889e158b03801042910451bc01d0d1690b25d0f5243a5c40e04c116e915238b4034b31646b32c001889e158b038074048c56ec1c1a47a1b515440091e0a744ce01dce6000741a914045ba6dd016b11b0bd32018dc0292f1c0db15cc8004cd208ae001312e0ad1b12a6e0330b42607cdf2242b0d84251ccb,
0x11103a0f8dd701bc4448a42c9703813045ba454581b01c1adbe1a44b308103647731c3b211bd315bb114a92188322cb20f4cc04ca8271aa1d4ad4d0bf4e5a54dd422253a0009e158622c0e06fcb0295142a4ec350981e0a735cae1dcdc29d3c000743606b6f9a6149b900062278562c0e00483c110c4211bd5c43b1686b2f90c,
0x120c0e04c711188b2c83d330132a04c1749c6404f1ac335d0894e84b4dc001889e3805643902040857097c484332bc1a4b0152598c4a588324573680a4ad85375c00fd7800062278e01590e0c8851c0440e8de704022558d24c1203417320012b800335872ac8c4a18c2b56125c391082932c3e1046100062278e01590e21470,
0x10009e1590e1103a070c82b920714381bc801cca64b8060902e4c4b808c5008536000704c92b7102e08c50094a64a8151c8384a4431bc804b8064c420328014b41a334820853600070321322bdc3068ae0012c054ab62d2910cad52d2b6152e5fd0123cdd181186051b2e4cd1fcde704090a0380143b1690c01c452a50b25c86,
0x17240224c122558d321c3034172b9c74adc40009e1590e1c0440e81c25932720154a48c4b4332a800481c53255f2b5610009e1590e1103a070964a8ae71c25328012b000335872ac8c4a0154b433481c54adc42bdc34cc2f468033245745d863680a0009e38056438540c870460de1103a070dc718002ac372b5610516325d7c,
0x143902150101c118111cb0bd320191a00d3108117044ca6012f5f8da678430e4960089306008010956340d0903c01439580173600b0ac1c724df604335d0001889e380564390215070460440e9ca6340d05c94008ae57c93048c8004cd10132720970e4420a4cb0f841184dc7183f5e000278e01590e150321c118378440e81c,
0x14c42045c11329804bd7e3699e10c26300192f42724c3f111cb37d81464231c49114951215c2044e0310100cd744480931c9a1547d40cd44549643ca4390081981e1680f38cb41949d164f83b82a1783d444b33b45430c72174ed2c1bf2fd3e000603c062278e0159cc04c0f25c132a10a01c9c60d0d1683a728001889e38056,
0x14a4432bdc34b8064adc44cc2f4c4202b425468033298045c113245737d813699e0cd74000620611c1c09210918409ce1591e0c416051210cc150dd2c054aa0012910caf70d2e0192b711330bd31080ad0951a00cca60117044c915cdf604da678335d103110e40211908ce306c00188e00611c1c092108537342f4c80646803,
0x12a800484332bdc34b167324704cc3a2b4304b99b1c9520299c1acbe448094548e2d00d14dcd00062381102c8184707024842464b0740be1a952448094548e2d00d1ccf52c4541500b3b02a144523bc9d458031901e46c4919cd4409ce14dcd000f0188e0440b20611c1c0921091873c56478310581448433054374b0152a800,
0x11c1191089274856058144783105437484332a8004b0152b4252bdc34a443329a24cc3a4b97f4ad853259f1c838211511bcaa310101400b0cd7431c9a1547d40cd4390081981e38cb41949d3b82a3b45430c722c1d037460461cf14dcd10c26300192f42724c3f2fd3e000f0188e0440b20611c1c0457441405c560543747831,
0x13900838cb43b82a3b45430c723746014c23000f0188e0070184707046408320b174c56058144783105437484332a8004b0152b4252bdc34a443329a24cc3a4b97f4ad853259f1c838211511bcaa310101400b0cd7431c9a1547d40cd4390081981e38cb41949d3b82a3b45430c722c1d03746014c23000f0188e0440b20611c,
0x12b0000780c2ac3706c2c0501405c5647831484332bdc34b1674cc3a4b99b1c9521acbe448094548e2d00d2c5d3324120241814c23000f0188e0440b20701847070464937500402c30034322b0000780c2ac3706c2c0501405c5647831484334b0152bdc34a4434cc3a4b97f4ad851c838211511bcaa310101400b31c9a1547d,
0x1758cb1980b144004281c0611c1c044255d71690c01c3a6350f1300d0c800428442541f7585a430070e98d43c4c034320780c06c2c0501405c5647831484334b0154a4434b8064adc44cc40330013245732c663680a2500237c8925c39109d224dd44c48137460115d1000f0188e0429102c81c0611c1c1197540402c3003432,
0x176cbe1a96e448094548e2d00d2c4543b02a3bcb4388084080e3947d405ac1500b000f0381102c918468503f852768434a0154b8064adc4000704c12c4c9d90e4960084273c003c062381102c8184707046094249d8711331012a054cc0052d0cd29230c911d200c4aa0011f158ad120af05c160500c010150b0091a41a0301f,
0x1255d7465d5115d1000f0188e0429102c81c0611c1c1de0552d0cd29231200c4aa0011f158ad1201605015770af70d2b710000701847070020c84c9dd0100b0c00d0c8ac0001e030ab0dc1b0b000070082b815771740c98640c441547d3900838c1b149da3fc7c144aa458031b83846c2f1cc3a000f0188e0440b21c11837133,
0x10f5112d50b278f33e45d30056730d14fcb94f4003c06227860381e1020e32d0e5268ee0a8c6040ed150c31c8b077cc5544851ac732984e174240b8532444d118232b070778214d84b4dc00188e0429102c81c3c018471e02f86a5491202515238b403400381102c8521c8b077c3e32801371db334404c9dd3241202418249d8,
0x12bc1705814030040542c024690680c07dd602c5111427250022f0192ac4724c123042625c3932001108293344032c3e104614c8063700a4bc3c36c114580346c631500b4c4a514c912fd3e00050460de0f8180710a1c5e27811d418b61d0bb41c19414fc114fb1d41d1a0f93ccf4084ce394f7458d33d0a2358b3304a13e85e,
0x11600f2d48e16c96000602c856455e509c44758bc06494008c1098970e4427381e030930601b1a408775330bd1a00d17044c915cda028dd78c71788bf4f80018850409183783e0601c4710a79040330014c9dd324120241824802255d7114272f0193042625c391082932c3e104612fd3e0003e0601c4710a1c0dd78c002b448,
0x10f9100601c471e960c3a6344509cbc0649400893048c1098970e4c8004420a4cb0f841184dc028db0451600d1b0bccd100bf4f800460de0f80c271337a1dd3241202418249ce10de60006227902460180711c1590e270704c9e760c3a7204509cbc064c1098970e4bf4f8002781c1590e270704c8437983d174ed17cf82c00d,
0x1104612fd3e0009e0f856438382712a375eb265120245803d157945b31857300f60845c0f4f53c85f3e8a0358a33d0d2394f344ccf3ccd14fc001809e2c9103e5ea00d170f11b18d2e0185402d31294532447079d337a09d2a01204c1138112025157950f1300d0c81e030572781b1900f25d0a7900018062278502c902460de,
0x1071e9474fb2ac3705014000601889e140b2409183783e440560410e058187b83925802109ce24c182558d02004034240f0050ed83115ec00062409180611c02838270707b42630019109ce2f42724c3f2fd3e00062409180611c1c0457b0022558d24c1203424320010f005335930ed83114272f0193042625c391082932c3e,
0x124c3f11193330012fd3e0009e0c856438382712a320ca7c1eb3700a4acd736c1147831458034754d46c634b4621500b0902e14c9108cac085360009e141183783e1590e48038270717bc002bc172b46c031e84a9eb4c8063700a4bc3c36c114580346c631500b4c4a514c911c1ed274a80481303c97428070e5604348b02c2b,
0x11c5ef274a80481303c970e5604280702c2b4354a0700c484b72bcc507c6f061ee0fd7837d810cd74000601889e140b240918440560410e3d01a059f26283b60c150dc450fd2c764aa0009268131080ad094ca7c1330bd1a00d17044c915cda028dd7ac3f5e00027832460de1590e2b80a0e09c1c12a7c42630019109a22f427,
0x1044e044809455e53d5f4000601889e140b2409183783e440567d5062d874471e92ed07065053f0453ec75074683e5ea2e53d000601889e140b2409183783e440f57d14d471e94b5840646f034320780c2b448074d8059f206cd13c821000601889e140b2409183783e440560410e3d8f47cd4c4b41d2a8004c9c42b46c4a9f1,
0x12785040918158f40790e0e00a0589c7e0002bc172b46c031e84a9eb4c8063700a4bc3c36c114580346c631500b4c4a514c911c1ed474fb2ac37050140006227850409183783e1590e0e00a0589c061f7358a3458a13e8f60845e0f4f33e45d300567d4f57d0001889e140b2409183783e181107d8c63d9f31680f43d4916499,
0x14cde8474fb0646f03432051620780c0742b029fa0009e14102460de0f8562710e058620e01a7ec680700c3d1f807c6f061f70006227850409183783e1589c438160e01a029fa2b4746e9342fc1004d392f4132a13750800039141a89d7e54c4b41d2a8004c9c42b46c4a9f11c5ef484b72bcc5061f70fd7837d810cd7400062,
0x10c8001889e14102460de0f8562710e070ac07dff7f41b7f0001889e14102460de0f8562710e059fe7887079d337a11d3ec191bc0d0c8145881e5281d0ad0c01c0a5810b1b4387ec0014102460de0f8562710e278620581a7f48b430070716242c640542c0009e1590e0581b7f00345c3c46c634b8061500b4c4a514c911c1e7,
0x140cd41981e2cce71949d3b82a3fc733b49f30cb61444a381e12fd3e00062278f018202800ad1201d360167f80027850409183783e1589c1890e8054d471e44b433064b74816342c640542c0680c07dff0009e14102460de0f8562710e1881c2b20000d170f11b18d2e0185402d31294532447079d1d535337a12d610191bc0d,
0x118d304e9170b10a4fd2f3c52e1852d0c52c4f5430bd390014580c0b14c91154631c1d94cde8468034b41a0341745c112b9a04c4203699e3298010c26300192f42724c3f1118302c340e8050e5092605326cb1041490f43543a01275f91accb3101031cf12d00d455e52c4b315cb503c8a441f60fd7837d814648f4000e0cd74,
0x1148723d1322b0714b0c81110f82157439440ec9c044b100056454ac4b01826e0729c7937877399382fc1004d353240f2ed37508000487426606385433f541464ee0a82c428f13f0314614580c2f4e4003b067814e150cfd505193b82a0b10a3c4fc0c5181981e194794000e3fc733b49f516030bd3900102188e18120227d31,
0x136098354ce064b7410cf48031424cd4754d35d031385d324704b46220878134464b8060902e204c71c1c44c4b847cd72b46c08c501400b4a9b54cc2f1546304ca01cd592253a29d3c41d4112d37085360005638052210f44311546e0919894008ca004971c4cd2089306048088ae000086d04719cab5303a5681f13000158e0,
0x137c89320011094732c6633482250022b80025c712ac6524c1812022021b411c6700056380521c8dc0ecac1120b2f0a82c0d8644a52bc6924ca74f000380841c4758280132c6633482250022b80025c712ac6524c1812022021b411c670e8050e46d4280743e08114a92188322cb20f4cc2705326e07266061d4af290b02a4bc,
0x12685343c35274cc00056454980f60f2244251cde6e0940092b1b0cb094971c493060ac82c48088086d0452a48620c8b2c89c14c9b2704719c894e800158981c832380523703b839174ed334fd32500e1288d650cc2284fa4f543516030009e17e0d1744f3344d3890833c821e105338813dc4b4dd0750400210d58300a36c57,
0x13d03a0204443c3640614000af560001583a43caa2b2130193108133074ca0052c530c911c003d01e3312e2ae12000af560ad0c00a0100d1a896008ab11c93320c80043e0a4cb0f841184001583a0210f33042250dd8440838c1b386041480b40c4915463469a8404791901e00056198f4390500e8081110f1c862840b104144,
0x100d1b12502039018501f13000158f40e8081110f460fe0da16125020391a6a1018503717090108ff1548d16c628408f4ec00198f4390500e8081105643c728540224c1225c6a320010300432c2502c302b2132ae124bc3c4580346cb93780a376112554710c363355b0a81f36c9209c2d0c8164648f0d47607c4c0a53800056,
0x111008078ae382196d073564094345306d22354e202125430e1810640786316c8c109274d10321c911708f4ec0015866210e40ec440de1816c628108c1090321c9117036858ff1cce00211908ce306c52564728550e01d0b1b44517c090a0380148f4ec00158663d10c210e41403c0ea1784cad52cab848cd56d2f0f0db04516,
0x12e4294e0000f8363f91b870013241232c25248022b000255472ae1210c363355b0a81f4bc3c36c9209c2d458030c8164648f0d4764021a46c631500b1cd590a538000f421050110960d808078ae14a1b000ab848ad52ccd101320192f2006e0e1316b8716b4003d0440201e2b87246900869b01cd5914c1b38808000f4210e4,
0x10da1f6d92e01873565312045308c00211324a919878360a81f1094709c2d250020c81624c120d476320014014b32c252b0002ae123355b4bc3c36c114580346e1c4642314a1b3fc73382192bc1707c32030040a538000f4210e41400a110960f8360221d0a441184430d8dc0282a07cdb248270b432058351d90003903124df,
0x183c9981813281140245131d111e87524c801e0680708340c6b2b8bf4f8894e800158663d10c448841b0e435e20020e306ce11cc5202cfe8705518d1a00d198792b1b0ac00133100af208cc00517044c915cda028dd22034058330b42607cdf2242b0d84251ccb19894008ab1949306008874294e000210e41400a110963d03e,
0x1120220de1811c6702c340ea172fd3e00056198f4430843903c1105088c1c1a47a1acdc440091d8a7454a01e4ca001121b07404e2229c77370793286a0701204c691e8112c5100249a14d1583c9d33000159121b0740f40e2622187c378603f348bc064c134c971c448088452a48620c8b2c89c14c9b2704719c0b0d03a85c3d,
0x1564ff1550117853698626fce202117148e11285088c452a48620c8b2c89c14cc532c9b2c46a0701004c3d884b12cc691e80f2289981813888894e8001589e198f4431122106c39074446250d84251c2a07c94008971c4270b4930604808832838086d04719c294e00015898110e0148723703b890d22f0190fa1f304d325c71,
0x129d3c00056278663d10c4488431e2820c8b2c8872a49c14c448909b2703a898dd1811800d1b8247356501178533ace2020821e117148e11288131c3d83c894e800158f443084390984545189c0743da842c6d1145f024280e005000563d10c0f1001c91a0ea2601d0f6a10b1b4090a0380143b890dd1811800d1b1250203873,
0x136c9209c2d458030c81646e1c0d4760dc5c4000e240423fc552345b1881e1949d464233b82a1480b40c443c4841547d3922319e050a53823d3b000563b0f4430840283c110960f8508a4b2228832705321ca926c9c112230ea17146270f60f45009446252660604e221d4af290b02a4bc3609835e203949a1b5003560c2253a,
0x12345b46803189bf464602c47237224308101cd593151114ceb2087845c523844a204c7142290fcd22f019304d325c7112022114a92188322cb20f4cc2705326c9c11c6702c3423d3b2fd3e2253a00056278ec3d10c210c62603b8a8002ae122b4252bc1707c3232801030043241202418248022554710c363355b0a81f4bc3c,
0x18b85c0da16240423fc552345b1881e1949d3b82a3c48439217144c7200784642320ceb14a2c2be2b07c4c4380742c6d024280e00519e0523d3b000563b0f4430840e8440f22d1f45402ce485c51128e06c07356400158663d10c2103a1103c0201e2b8528b030028042b15803417000560e80843caf8ac5c240420da1c3fc55,
0x12c4b32cc59440093114545458000b4448841b6312c0a92f0a52bcd82607429cd72b877370a74f000350781ae3017c448b4380143d8b83b8a8001589e3b0b43d10c44884318988bcbc2a0b036098294af35cae1d2211a81c1b545314592c80d2c4b31a47a03c9744009428074560f43c353560c29d3c000562d10c448842603d,
0x108c5202cff1cc51128e0020e58cc4517c090a0380148f4ec00158ec3d0543883c43c3a8d2140dc5c4000e240423fc552345b1881e1949d3b82a40c443c48419e0523d3b000563b0f443c3a0204439633818138887524c680706d8c46b8c079379382fd35324988bcc78a0d58306781537508001589e3b0b43d10c448848c80d,
0x146c494047940a041901e18e35464231480b3fc731444a000663d054078442583e020ae498e18d812320012480232c25255472b00010c362ae123355b0a81f4bc3c36c9209c2d458030c81646e1c0d4ef0dc5c490d52404248cee2345b0a53823d3b000f4078442583e2b9263f91818e3516c628108c1090321c911703685919,
0x121c91170368e08f4ec00198543883e378323fa3902c511285308ce00211800ce51111704502038da029011d8dd220340591b87000150e20f8de0c8fe0da3823d00039188d4ff1546207865274ee0a903110f1210e4020e18d927340af05c0c01067814003b0f4150e20780a110960f8088dc064bc3c4cc3a458031ca1a4c5ae,
0x14e8002603c1163d0c81e8dc0c0100906092008971c4480884719c0b0d03a014391b50a01d0f8ec00158ec3d10c150e20f03e250448f018248020223725c711202211c6702c340ea3407c4c000563b0f4150e20f03e2504443e3b0a8f1210ef274e402064078e11cc6315467814003b0e23fe3a078651e46316d000388c10903,
0x138c8526606450093101004e224447a30c4b1d493000563b0f443112150c61b0699000742c6d43e340e0050ec6711822124d3300192f4d20fa3e2fd3e000ec3d10c150e21583c1123f0b4328e42607cdf2242b0d84251c948f0ff8e867814294e000158ec3d10c150e20f0440fa3e14c9d2c89b2708a20c3a014872a43917c89,
0x1541011785306ce2020e5210f00a8ff154ef39c9d2f4626fcb2035382fce12d8b11c9352b40f374c2040746f8c532cd91dcc70ec5510537508001589e3b0b4430851c06b90c2630019109a12f42724c3f1118302c342fd3e000853809c40cc80ee4204c131ec112c50e01c9a14d0b1b499424004300e270399063f1163d0f60f,
0x1711185b9330e90203872549011785306ce2020e5210f00a8ff154ef39d151606268cb20346c070e12d8b11c86912cd91dc001589e3b0b4214701a80c1209c4383830e44028db248df1fc327c0cc004cb094ac6110f0d40d0903c0143b90839904c91c12c7652e5fd31204dd1811800d2b7111b12517149330e9020385002c72,
0x15b90203901178ff154e2020626fce5210e12d8f00a8c2040ef39cc516439904b20349d7e4b12cc0f22910025151606c9146b90c711184c174c70ec551044f1ac848c84b4dc00278ec2d0f41590c44a460706990000158ec3d10c448543186a1b245028db248df1fc327c0cc004cb094ac610c91c12c7652e5fd31204dd1812b,
0x12790c3b0b443914038383100c2164a2a44460c8620c3a0148b3d83d2ac48910894e800278ec2d0851c0c30310e158382706a9243d174ed184942c00d1680f2cc861649900056178b444e48919132650d284f51345803cb53105b250600f4ed30c5d4685f834001589e506479110f0d4492ac0d0903c0143b908c91c12e5fd18,
0x11163d0f62e264c94d0bf4e4de1e2301a81c1b6313560c2164a03432314590780c2c80d1a47a0e46d06c6403c972c4ed44009428071703d4549643ca4184941680f1644d074683d24644e48394842d4e83c02a19e0517e0d0a5382fd3e4dd4200056278ee430ec92e49275f91ae431c446308101305d31c3b13c6b12d3700056,
0x14dd4580c001589e9381c1ae301b6313560c000b4448681e084935bf3849f2c45418cf000056278ed931bf3847318c553fa1c468034661e4ac6c2b0004cc402bc823300145c11324573680a374880d0160cc2d0981f37c890ac360fcd21094732c662f01925002304d325c712ac6524c1812022020040de1811c6702c340e805,
0x1204925f51800c4379917149330e91b1245002c7254102039011785306cff154e2020626fce12d871118c20404c174c70ec551044f1ac849349d2a079328c51641204cb2034691e80f228b13b5100245c0f5152590f290612505a03d13920592843b1681d22c1137ce5210b53a10c92cf00a8ed930ef3f5423854191c5f8344b,
0x1008c1098970e44294093060080100d0903c014bf4f80021470381320e00a0c8620ea51680ca688af70cc967c002147038132028321889210a5009c44634bc06494008c1098970e44268493060080100d0903c0143b908c91c12e5fd1800d1b124bf4f800214e04589c0e00a40e4f5f1210ccaf70c967212c764c9048450fd31,
0x11c10c078e04c89c0e0ff954640680c428070742b43c3502a510f005000851c10c078e04c8380c8620ea544546c0707829c6b6f800360681d87494c263001910a502f42724c3f111830ea5118c550ccdb3f80e40e4f02c2b0700c06c64428070e64143c7b274a82fd3e000851c10c0780e381004c91604e5209c44634bc06494,
0x143c3542c640f0050680c0ec340742b02a4f4080e3fe550e641274bd4e0bf4d4ad1d2531dce60401304e5245c524cc3a1400b1c9504045e14c1b38808384b630810314592c80d2c4b31a47a03c8a3647731c3b154414dd42000b4390851c10c07911958263001910a502f42724c3f1118302c340ea5418c550ccdb2fd3e00085,
0x12d8e095c6d16114025119581f240f60850d284f5134c70ec5510400158f22d0e421470448599600743c3542c640f0050680c0ec340742b02a4f4080e3fe550e641274bd4e0bf4d4ad03cdd1d1be1a81c1a44b45c524cc3a308101400b1c9504045e3148514c1b388083647731c3b154414dd42000e4214704301e1b0e095c07,
0x14cc1d2bc1a4b14d4703147c562b448058140646f034320a53800066150e23f8e1051204601f96c0132c3e3346e3700a2580236cba24cc80fa1c0dc5c240422345b18a0440c4937cb923d3b000fe384c82511b9680d2c4b32ccc1440091783d45496184941680f1665800056170f22d0e42147044a5932c6a914c4040ed27cc3,
0x12545100066150e23f8e1051204600b978002ac8c2bcc54a015060144acd705c56478314754d00014480ac4b25d07c270b42b1f8328e43656cdf1fc294e00019854388fe3683e110cd9701f0ac7e09c2d0d95b0ca391143f0fcc82480237c7f25c6e3300132c204c0064bc3c36c114580346e5a254510280432447024652a800,
0x124042330012345b32c6618a042525a40c4923d3b00066150e23f8e1110c846e6197ccc004cb081300192f0f0db0440019854388fe110c84c9179801f0ac7e09c8d0d95b0fa5c0a53800054388fe19844368cd97e5c1143f0fcc82480225c6e3300132c204c0064bc3c36c114580346e5a324472a8004cc1d2bc1a4b25d2b430,
0x11444a2dc4f0549b380083fe3a3e04538c853ec7507468310103d0213b45430c7243ca43dcc62c00d1680f2cc861649944a591c4461305d31c3b1544113c6b0a5382e53d12d3700056170f23f0b4198e421663094ac974ca0052d074cd97d32980db0451600d1b9840019854388fe3841448118110c898a1c0fcba0dc5c36a5f,
0x12ac3706c2c3d821050143d47505ce33e8453e44f2d8742ec4e064b72e53d000f23f0082b121996390fc8d0cc2d0981f37c890ac360a538000663f8e215043992390fc8d0cc2d0981f37c890ac36109472500224c12322621145f0e00525c6a0f4240300402e5e0ec5a4300742c64024690680c07e5b464234844e1480b2e874,
0x139669040c31c8c532cb00346a070b52386d160001a0c62c9159a00345c3c46cb94b8063780a4c4203743e00132460da32e6700d170f11b2e52e018de02931080dd0f8ca004cd1b896008951440a010c911c09194aa00133074af0692c974ad12016050191bc0d0c80024814481183681f9980402c2b034170700c2b80007c90,
0x132447024654ac502a8000882e4cc1d2bc1a094624b25d2b448058140646f034321444a08536000e13f8144803607e6c1045402c848785308c00141324a9199ac3f248021115b25c6e00036250da3366a0f4613105f3e0b40345803cb12cc572d510025159a05d46940385433f4b339cee0a8f1210c72694580c003b05a44868,
0x1480360203a3200b9c01a2b8004b25d2b430028040366e2ac4724c1200014489200d8080e8c99bc1f09c2d0ac360c816109470d4ef1145f490d5250020e00549cd025c6a0f4240a538001220d83a2480d9b824030040f00502c510e45f2526a1115b000360203a368cd9b40132e673366a36c11458034666b46e5a2545102804,
0x126cff8e8e002062078f8114e32d065274fb1d41d1a0ee0a867814f4084ed30d0f290f7319403845a03cfd3fd43308593e0d23945e0f4f346ccf3f85d3a49e938214d88f4ecb94f54580cd14fc00390603c0569c4013366d32e6736c11458034666b4ac500882e4cc1d094624b25d46e5a2b430254511444a08536000e13f814,
0x11411899c220b933074251892c97521994ad094ca004cd9b4157703b1681d22c214d8003c8fc14036320082b8da436729ad2b1411899c220b933074251892c974ad094ca004cd9b4db24832058353bd24355273400c0100b9c0c99bc3b1690c01d0b190091a41a0301f9b0371712113890108ba1d051129233b88d16cb713c15,
0x119cf51a0992ec3a0141c0300e04c3d0d41f130131ecbf4f80039010198e23f8500d80a068382490f9d26b4ac50462670882e4cc1d094624b25d054372a800486652b425328013355b1163d264bb0381304c7b438074367236c920c8160d4ef490d549cd02bc170f4240300408536000f2428103f122140363200a022739ad2b,
0x1000d233a7d064bf4f800300bc9f0742e53d000ba2da7b2c0a74f0002a0a49e84223d3b00090232791744b4dc001384c9e01f0a5380002a09a770b8214d800090229d84e2e8744826c2dc4f0549b3e0453ec753d0213dc902e53d000f23f0e13f83607e751048487c549903f3484251cbc06494008c134c971c448088458f447,
0x1428103f0e13f9220d8083c8140ea820d82a9dc4251c270b4458f432058992ec353bc0e04d2435494008131ed27340971a83d090930490e01c0c010c89cd0d1680b0d0003c90a040fc488500d8080ee819cc0b9c0c99bc51128003c90a040fc384fe48836020144803aa00e1516030014050a7f2fd37508004e1349f8e53453f,
0x13fe3a380081881e38cb41949d3f4ff3b82a19e0534a7d3b4c333cfe5027f044e027a0d50cc2448091783d444b542c9e3ccf9174c015a714548e3c4e8184c4000e42d6859d093060390a00039010198e23f8500d81a0290f02684a083ba04150b0091a451128003c90a040fc384fe4883606e8312016050ac994192dd20a0000,
0x11c5ad1ca1a4c5ae1163d264bb0381304c7b2bc170f42443807030044348b3d46802c2b0005007808428104011a076879b8930480c010c89cc0b0ac1c0303ba041ba0c1f9d4ff1cc51128000d8e13c8fc0210a04122a1a6e24c1203004322730ee8102684438074348b02c2b0700c06e8307e750dc5c242791444a48cee2345b,
0x1974ad52d2d074cd10132a292ba2521138ba9ecb713cf8114fb1d4f4a21316b800140fc078084011a050ae1128b00d170f1199ad2e018001411a4c12a4ca8a1892c974249d8ad1b02314000051204ae8900d170f1199ad2e0192b711330e8716b472869316b8001401e02100468ae110f4a200345c3c4666b4b8064adc44cc3a,
0x11d2064d4c92d685000e43081e4311204899a38002ac472bc1a322704b25d486652b4300ec34028040368c0542c0680c0768746c494047640a040d01618cee0cd0448a8607e753fc731444a00036384f23f00842810a347b43807048134345a03cbb0e8052623d0e45f1128b2bc170f424000503f01e0210a04100468140368c,
0x138c1b1480b3fc731444a00066384f23f01e020441529205c0c010aea3c0b978c898921a40ff1cc00198e13c8fc02044150e2460940529112016050ac994192dc003c8fc02014486900100b0c00d1a8ac00096008ab11c9304800020942b8c9a3c0945668446562cc591c446310101327831c3b13c6b2124d1e4de1a4934e27e,
0x19389f46c573e4003ce96390fc994f608520974f3344150b0003d0ac0212c06e9516c628108c9e50321c911700038437a50931a24d1d2221e4ca04a8e2622e1b63144c991600f15c9e4280743c352d685000c20785a430843903da4cc80fa362480249cd02bc1725c6a030043d46802c2b0700c06c2c052912554710e6446423,
0x10e8084c8c80d91836a9a6f8753746a0700e04c6d1601328114025112d45603c592841137d0ca6113218b2034b11c86912cc2040c5214e2020b5a14e5110d91dcc70ed02038848790123c000785a4c92a1c0e03f919a640945458446561b2572d6850001e1c0e0214e44490ca62700de943fc730ec340000b02014480c838697,
0x194d146e8773986b6f800318d82c0740469e2f5389f89c905352b40f37400430391d69d0706912c6b6f8c204075374c51640e04cb20346d16013280b531114024600f5112d45d3005603c592841137c00168c6360b0179124369c00d1b871170443f2e8daa6919a64000785a0e8084c92a32070380363fa9b004cb99ccd9b400,
0x11683a429321c0e00c862214eda843d184c4174c02d00d1580f2cc861649944a9f0005a0e90a4c8703803218885078b017aa0040c5164c312cb203468070b52386d16114025112280e04c11a786b6f875a74131ec389510e01d0da70d91dcc70ec000785a0e90a4c87038032188852c05e44a9f164c4040b2034c312cb523868,
0x1a911a00d1987885a89171f063154000785a0e90a4c92a1c0e03fea56d473564004a88446c52a90b438a3a3b82a3b4c33c4e85027f2d00d50cc22ccc1000ff2c05fa8cc12c80d17aa02d4e82c4723c02a308103bcb43148538a3a3b6a131c3b18c550ccdb0001e1683a429321c0e03fc85a8aa017cc250a7f504c32c4540001e,
0x118c5b0cc2d4000e2327909a7740c872445c0ac7e0da9b3fea5386971c4ac3268f08a764ae894cc1d2bc1a09462486654b29542c640542c024690680c2b430254510ec340742b3ce96000f40785a3f00ba9ce927a021703d000623c05e182a63a49e8085c0f4613105fa8cb4034b1150f1210b3164ec8e8e4020c4698e306c52,
0x11b01c0469e1adbe000b0448c63606804874aac7c458033f80e46ea4406a814da64661e000e0311024c92a212aa1b50aa8438944e127c000785a028623b4324c8700e885aa5b51cd59469ac14da6000e03112a40484aa1b51cd59469ac14da6314592c80d2d4c4182a617cc250a7f216a1504c32c4543b2053c4fc1981e19479,
0x127c0ba9cf3a58003d01e168fc2d0623b4c44483240932abc2211c671163d0e805000980e0480f2ae2b5349f874aad392f4132a09c60c45ab06912cc20403aaa4d91dcc70ec84aa92b710e127cb1150000785a028623b4c444832409321c2ad098c09f042940bd09c930fc0002862380324c87021445ab0094448a4545803813,
0x1311124687404901ac41303c97044b1428072685343c35274cc000122610c0f6b02790a01c568b90f0d43cab8491c50d22c960081c0309519893060390a01b1a4ca00408994cd209200c4ae00099818138891f35cad1b0758286d514ab5311d5352a6d8c91c0851ad2d188732992e0184e9e0249d9312944d118232b070ab4e1,
0x126606000f40780a2c0e0311120c8723311a1d012ad40c06c690748b02004432b0034240001e028122603dad0172ba1a030040241824802256b225c71122ae1163d000f40780a1c8cc46898400dc0e03cacc0a36c5737c89320011094732c66000cc37044256b212c68aacc2040d91dcc726884698e4020526b0e3178002c0e0,
0x109c4460cbc9f03a014c10983d0904267c930480c7a0c80043f5e0cb648df6051908c399052f59c52540551050da700f2286b37084514d9404c7401100247629c6c889152809d2a07932812ad52d0751b0bccd100730e8003d01e1680a178622c0e0311120c9024cc74ad8172ba1a03004024280e2b31163d0f6b4375b7406b1,
0x11e4ec2a27a294af1a4930001e1685e2d0b03811239075ae027111832f27c0e805304260f42410829031e8104610fd78371864580337d810e69d464234369c1495031c3b154412124d274bd364bc1e4ec4e27e2a27a4d4ad294af1a4931d2b646c2f1cc3a4caaf3849f2c45402ea7000f40785a3f05e2d0623b4c44483240ab7,
0x133440406a846db54caaa4ae89486900542c024691cd5914da63ce96000fc380c4210444081bae84d3d2b71600f2d4c415cb50cd74182a64400940c443c48445458392981b01c1a44b1c4461adbe30810132783647731c3b13c6b18cf0000741681e3f0e0448ed178c443085ae6981c4464369c1327831c3b13c6b2124d364bc,
0x1311023f2bfa70d91dcc70ec84af50caf099818e127cb1150001681e448ed178c4408fc06d2004874af8302b25d02ab44b41d0f23d4caaa112ba4ae890542c0001e380c4408fc06d2004898212bd8f444ae83dac085ae499818e127c001681e448ed178c4408fc06c121d10caf2a63c4e8184c400062178b5aee5d2b54b4b41d,
0x13200110c2632da0334403027c2bc174caac2f42724c3f030041c4461118302c34132780e80513c6b0f4352124d438070e69d274bd1e4ec434df4e27e2a27a040134d4ad294af1a49303cdd1d2be04ca04500948690444b542c640542c024691580f0680c1644d074683d2b70cd742d6bb3849f18cf03ce960005a079123b45e,
0x1258022b4302545102ab40f23d24c3f112c24bdb64ae89486900542c024693ce960001e3f11a400720489806ec3974ad52d2d068cd208ae6b93001933b040046900020144812e112c2974ad52d2d074cd100004690002014480444cec10f4614d45d300a235856938a13c89f3f8f4084ce9f4f7390d33fcf3a5800178fdb019f,
0x143099b2046132781c25813c6b212c644c991600f16ec52d6853ce96000e40790c2647815ac712c68934c2b10b5a14003901e430991e112212c60301b1901d1a10a01cf40850f290f7318f3a58000790c16ec524c74888689346d8c412a38b5a14003901e430991e0c221112b1020328014c0063268f4cc1d2bc1a3346e4b25d,
0x10150b25c3dac00e04c132811402437a5111958e0a60711184c9e04f1ac99b20b5a14fdb24f3a58003901e431120403a216ca3f89e834ce9f45eb00d33fc003f6c9ae05f304e12d8b11c8b29a0c70ecc2a391402484935133806924c1004c74818131ed0e01d112d50b27856b1c79379389f9353240f2ec5bb14b5a14003901e,
0x11c40d1a8002603c02897b3c412121f152920fcc802418248021444a3ce963f6c900036198e43841e1100a3d09425ace05cae8640c010f51a00b0ac1c0301bb3073564003809802044390523110007812212cd12502ae91ab0cfdb240038098110c44001e048841c81bb328d0de943f6c93ce960001042808386cb0a008a3438,
0x10f43504c7b43807266c8434df042cb4869042c640542c024690de943f6c93ce96000e43841e1981bb481d4b25d4ca672b4250001448118368cbb44853101038a6431c3b154412121f0fc8d09a770ac3610947252ce25ecf3d46802c2b1163d07e7530cb61444a3ce963f6c900036198e43f8e12603c076d00a038ab80801049,
0x14a932020c8212d42645803d12b28572783b270112c50a01c9a14c84a4d0f0d49d3303cb4099b205bb150d22c1c0301bb48678141f9d437a50ff1cced27cc32d8fdb24f3a5800390e1b4ecf02c34258020ea6f24c123200132ed12554710c363355b0aa7748d0436c9209c2d0c8164648f0d476402c346c631ccf5152921163d,
0x1000e4148c4400661585c448c3b5ce91726327a4e15ed544c8617cc12c80d2c4721c446308101327831c3b13c6b2d6853f6c93ce96000e431066216d61301e95d0e01d0da706d1605b25114024600f5112d50b2785d300d91dcc70ece1b4c00390851c0b01791215ed5044daa691600c3721d1987902aa91ba9000380523103a,
0x11b5451cd59216d6386d32d6853f6c93ce96000e4148c4400661585c448b0b602d09a770c8160ac360d48810947372240de18250020e80524c180e42825ecf022cd02ea71163d07c900f6b03d821434a13d44d1600f16c94264c91803d4d27e17cc14e4de04cca2c80d1e24d2c4721a44b1cd59216d6386d32d6853f6c93ce96,
0x188c458f45189c3da4c99b201f240f60850d284f51345803c5b25914025112ccb0b60c3b5c85b58f3a580039052311001985617112b642d09a770c8160ac360d48810947372240de18250020e80524c180e428022cd1163d25ecf04e220f69302ea71d6b8266c807c903d821434a13d44d1600f16c941803d17cc12c80d30ed7,
0x12a8004cc1d2bc1a4b25d2b448058140646f0343207ada4bdb64ae894844e2ea7b2dc4f0549b3e0453ec75074683d0213dcc61cd593f6c93ce96000e0148c44008416edbb50c9a3d33074af0692c974ad0c0951440a0100d0903c0143917c44b08091a43b1681a0310cb151ba912ba240038052311002105b070144812e07ada,
0x1149001c85a4281e3d2de0bd320191a6dd2f1c0dcac8c8004cd208ae001312e0ad1b12a6e0330b4269dcdf2242b0d84251ccb1989400897b3c458f43d0d499b210e01d0d22c1c030ab194930601b1a4e1b4c0039052400724281e02809b76d944c99174e91600f27a4e000e4148c44006616856b70340ead4028043244702465,
0x1b50c9a3d33074af0692c974ad0c0951443b0d00a0100d0903cb7c44b092f6d91ba912ba2521a40150b0091a41a0301d1a0f4b785bb6c73564e1b4cfdb24f3a580039052311002110a07ae01690cb203a014988f43917c003901e1143cb7c5a432c80e8052623d0e45f111b02bc170f42403004026dd02ea7386d33f6c9000e4,
0x1a985fa8cb1150633c0fe038ec81503350f13f066b8501178c52145306ce2020e1b4cb5a14fdb24f3a5800392e2b50c911c09194aa00133074af0692ba252c97521138ad120ba9ec16050b713c1526cf81143b168fb1d50c01cf40850f130f7240191bc1eb810b27856b705bb6c85b58e1b4cfdb24f3a5800390523110019ae1,
0x1000ff2c6e8a71132185b250b2034600f4b5aec5fa8c63154c7b90003fc5c3610d2c2e7110e4b880040ee6210e4b88003c6e5268e4b880031ee41f4e4b8800156e3b54712b084aa8229d933074251892ba252c97521138ad120ba9ec16050b713c1526cf81145603cfb1d459134f4084f7240191bc1eafd132185b250b203460,
0x1bac0e40ee63fee900100ba81d4caaa4ae894b25d214774844e2b448362e72ea7b05814430072dc4f0549b42c9e174c03e0451580f3ec751644d3d02143c4c3dc900646f07abf3b02a44c863bce73145916c942c80d182a62d6bb17ea32c6e83847318c5540ee63f6c93ce963c6e5000ffba48538a3a310103b45430c7231ee4,
0x113cf4084b69ecf7240bb1381eafcec9a5200c45f3045b2591d534b277d140252d18911228249d80e04d1f35c2314073564133292aaa0533ac788c1132f8c532c821e0d58306a070851dc6d404fdb24f3a5903b98e4b8900ba80004068200b0380d9bbc8f402ea00119bb85e402ea000e3bb479402ea00065bb076402ea00035,
0x131ee43c6e5196ec40ee60010dbc80132ed13366d3266f486900542c024690680c07ef036c920c8160dc5c2427948cee2345b466ee3f6c93ce960d6eb0001c0e863bc69a32412024184cc1d24a664b25d4844e2b4482ea7b058142dc4f0549b3e0453ec753d0213dc900646f466ee3f6c93ce960003a0d8da07ef0114fb1d4f9,
0x14b25d50cc24844e2b4481783d2ea7b0581418494174e92dc4f0549b1680f27a4e3e04515c9e3ec751644d07468428073d02143c4c3dc900646f03432196ec3f6c9436f23ce960001fbceef205021a44b3629c3081044c863145916c942c80d182a62d6bb17cc250a7f504c32c4543b2051981e3860418ef10ec5a0748b044df,
0x1be57440ee60caf500062be0920caf5000dbbdc2d0caf500027bdabf44c86314592c80d2d6bb17cc250a7f504c32c45418c5b3b2052327919a392445c0fd7837d810d8163f6c940ee607ef316ef438eed3fee9156e3466ee0d6eb00032bd6c5436f207ef30005bbd0340eaf1028041881e0246519e052a8003b4c32bc1a5027f,
0x1bf045c0400257028f43dc0099bfc0011701ac10dbc813bf899bfc000f700bf413bf800266ff1e910024689a5132645803c572790a01d152810f1ece4b885bbd0edbe90dbc80004efe9a46924d13380748181004c0f2ece4b885bbd0edbe80026412bf4360aaf900043bf07e0aaf900037becf018af8000edbea7709ef60002a,
0x1c2c002b70d05c0cc28002bf0c004cdc0cc9c240032b0b0100bc1409c20000330a04892c1c003270906092c1c000270800895c0897c180024b07b3c99bfc3dc000bc140025f06bc43b0d01d0ac62be00002f050dcaa00014b44ad094ca004c9a3d19bb8dbbdccdc0c95c0800480082bb0456cdbbdc37bec45c04003370351c43,
0x6653ce963f6c9027082b70d4830e0030fc1009c20afc30004830e094ca]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat CF :=
  checkW_sound CF c_K 10 c_P (by decide +kernel)

theorem no_col (col : ℕ → Fin 3) (hcol : ∀ e ∈ E0, col e.1 ≠ col e.2) : False := by
  have hab : col 0 ≠ col 20 := hcol (0, 20) (by decide)
  exact unsat (sat_of_col (fun v => sig (col 0) (col 20) (col v))
    (fun e he h => hcol e he (sig_inj _ _ _ _ hab h))
    (congrArg Fin.val (sig_p _ _)) (congrArg Fin.val (sig_q _ _ hab)))

end PEqualNP.Outside.L_lib_27641

theorem PEqualNP.Outside.L_lib_27641 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 5), (0, 12), (0, 20), (1, 4), (1, 9), (1, 24), (1, 28), (1, 48), (2, 19), (2, 25), (2, 44), (2, 45), (3, 4), (3, 28), (3, 41), (3, 47), (4, 40), (4, 44), (5, 18), (5, 38), (5, 49), (6, 8), (6, 10), (6, 20), (7, 16), (7, 20), (7, 53), (8, 23), (8, 36), (8, 42), (8, 48), (9, 11), (9, 25), (9, 44), (10, 24), (10, 31), (10, 36), (11, 22), (11, 24), (11, 31), (12, 18), (12, 21), (12, 43), (13, 18), (13, 21), (13, 37), (13, 46), (14, 15), (14, 40), (14, 44), (14, 45), (15, 26), (15, 29), (15, 53), (16, 23), (16, 39), (16, 42), (16, 48), (17, 19), (17, 32), (17, 35), (17, 45), (18, 50), (19, 27), (19, 51), (20, 22), (20, 23), (20, 27), (20, 30), (20, 31), (20, 34), (20, 38), (20, 43), (20, 51), (20, 52), (21, 32), (21, 35), (22, 25), (24, 33), (25, 51), (26, 34), (26, 40), (26, 52), (27, 35), (28, 33), (28, 49), (29, 32), (29, 39), (29, 45), (30, 41), (30, 47), (32, 37), (33, 36), (33, 50), (34, 41), (35, 43), (36, 46), (37, 39), (37, 42), (38, 47), (39, 53), (40, 41), (42, 46), (46, 50), (47, 49), (49, 50), (52, 53)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  intro E hE hcol
  subst hE
  obtain ⟨col, hcol⟩ := hcol
  exact PEqualNP.Outside.L_lib_27641.no_col col hcol
