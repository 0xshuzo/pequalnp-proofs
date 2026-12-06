import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28012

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

def E0 : List (ℕ × ℕ) := [(0, 34), (0, 75), (0, 81), (0, 90), (1, 19), (1, 54), (1, 84), (2, 3), (2, 8), (2, 28), (2, 59), (3, 29), (3, 36), (3, 37), (4, 15), (4, 51), (4, 56), (4, 86), (5, 6), (5, 55), (5, 70), (5, 90), (6, 31), (6, 47), (6, 68), (7, 11), (7, 22), (7, 46), (7, 53), (8, 45), (8, 60), (9, 40), (9, 50), (9, 71), (9, 78), (10, 16), (10, 17), (10, 32), (10, 39), (10, 77), (10, 87), (11, 62), (11, 73), (11, 76), (12, 35), (12, 40), (12, 41), (12, 78), (13, 27), (13, 45), (13, 87), (14, 26), (14, 49), (14, 69), (14, 91), (15, 30), (15, 45), (16, 33), (16, 79), (16, 83), (17, 37), (17, 38), (17, 83), (18, 31), (18, 33), (18, 68), (18, 83), (19, 35), (19, 41), (19, 88), (20, 39), (20, 48), (20, 66), (20, 89), (21, 55), (21, 63), (21, 75), (21, 90), (22, 62), (22, 64), (22, 71), (23, 27), (23, 58), (23, 82), (23, 87), (24, 51), (24, 55), (24, 63), (24, 72), (25, 60), (25, 70), (25, 81), (25, 90), (26, 40), (26, 76), (26, 80), (27, 34), (27, 42), (28, 36), (28, 45), (29, 58), (29, 59), (29, 82), (30, 51), (30, 63), (30, 65), (31, 55), (31, 72), (32, 54), (32, 67), (33, 45), (34, 44), (34, 58), (35, 39), (35, 89), (36, 56), (36, 86), (37, 56), (37, 82), (38, 51), (38, 56), (38, 72), (39, 88), (40, 89), (41, 54), (42, 44), (42, 45), (43, 46), (43, 53), (43, 62), (43, 64), (44, 74), (44, 75), (45, 47), (45, 65), (45, 68), (45, 74), (45, 79), (45, 85), (45, 86), (46, 57), (46, 73), (47, 70), (48, 54), (48, 80), (49, 54), (49, 84), (50, 54), (50, 67), (52, 63), (52, 65), (52, 74), (52, 75), (53, 61), (53, 71), (54, 66), (54, 69), (54, 78), (57, 61), (57, 62), (57, 76), (58, 81), (59, 60), (59, 81), (60, 85), (61, 64), (61, 73), (64, 76), (66, 82), (67, 71), (67, 77), (69, 80), (70, 85), (71, 73), (71, 91), (72, 83), (77, 88), (77, 91), (79, 87), (80, 89), (84, 88), (84, 91)]

def vcl (v : Nat) : List Nat := (List.range 3).map (fun c => 6 * v + 2 * c + 2)

def ecl (e : ℕ × ℕ) : List (List Nat) :=
  (List.range 3).map (fun c => [6 * e.1 + 2 * c + 3, 6 * e.2 + 2 * c + 3])

def CF : List (List Nat) := [[6 * 15 + 2 * 0 + 2], [6 * 45 + 2 * 1 + 2]] ++ ((List.range 92).map vcl ++ E0.flatMap ecl)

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

theorem sat_of_col (col : ℕ → Fin 3) (hcol : ∀ e ∈ E0, col e.1 ≠ col e.2) (hA : (col 15).val = 0) (hB : (col 45).val = 1) :
    FormulaSat CF := by
  refine ⟨asg col, ?_⟩
  intro cl hcl
  rcases List.mem_append.1 hcl with hu | hcl
  · rcases List.mem_cons.1 hu with rfl | hu
    · refine ⟨_, List.mem_singleton_self _, ?_⟩
      rw [lit_pos col 15 0 (by decide), hA]
      rfl
    · rcases List.mem_cons.1 hu with rfl | hu
      · refine ⟨_, List.mem_singleton_self _, ?_⟩
        rw [lit_pos col 45 1 (by decide), hB]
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
0x82901a03c291912fc03818820010088c98180202047d20e2780440604106a6780e01f46e4a8090d020a100180171a20d80f0031c08341782d02a2a4968f10001708316805c0040582703421c0281d2ec0501092f0262581e00207210c1209d04c0940b093050110000042c40247800700c3ec678860b23a0158950360ccb3a1a,
0x80040e00113800412654ec1bd35876ce71c1354750fc9cf470000569c800056ce590e1384e8d397f316559118b3362578b219a2625dc000002821a0000fd2240000000044c748908c229c48c0017412e510c294b36a5800012640c0009f94a2da670ab87f2100e83f0ba2303b46a0f51c67d46b02a1aa6a0cd95929235c7700a,
0x93226061cd0128192640be15100014c810002d800000000000001148462122487088d11c560798632141905b1520001800022800022c0017d1123b08c9452f642c2a8a20d43348203d3c27c8f71fb4447bcea9bc3c45543c9f61ca19c238be0a82787211a0ac1406e1dd21e228fb9501902107b8a311031ca792e0d61d46d140,
0x8f43a64b03309f442388c60bc35c71c3d06f2d6318c41803125d4c714d2e46cd051a63c6444398340a20e0c19860be6d8d49c33c8808dda183886e8eb1393b823d0a1ca0323651f0232c63d8329482e03485f9661727a8d191f20e208f30f20fa2006f12b2de2b03a0cb36839d128ae0008e4d080026a0dcd91e83246282f1b7,
0x84523640c578a40ba5a88b17a35e398fe9a20964d04c0a618851c7fa3a0005e09218441e2a89484d09220c3e071286240f38723fc001158002003ac7c0610ee49c8813b07e67c3d83e46a000000ea2d2000bc8e90004044a04f1f8360c10322983e40022a0004940015f2840010e0b733a5706606c1682946003b26c26850858,
0x9983f876909a0031e8800021d0008f00000046c1291a23d2c2450860b517a5b89011e1761883c18d3484dcf4953084694ad0003927810c9964086f90b80046600000232000001188000008c00000045e0000022e000001168003a287cd823b000878ffa16332708f81b93b27b1091f135a8900022c00086c001330ec1a47f117,
0x42404e3984e0698b1170470ca04c000518370ce2ba2c0778911b6454538c127a15d041cd32e7cc001df2a8374590df0da5ccb285b150434c088538c82d081fa356804f5a0342a778001f43a044c501710e07e0160c32446fd061ed38a75ce021140a7945589918a2304d91d1941689f1b8]

noncomputable def c_K : List Nat := unpack 11 c_Kw

def c_P : List Nat := [
0x8d33cc4052200019c2a087a4c464448b300041292d189122cc00101a4a460448b30003be925179122cc000e0a4845c448b300033a91d169122cc000c5a46458448b300023e915159122cc00080a44454448b300019690d149122cc00056a424501710c80016e905139122cc00029a4044c448b300006a8fd1285c4320000da3e,
0x896366944171393f84d4d90ea04c248210e92d22543700026c258731b54a00485989316a5ccf801f0300a8f78a502a304001f202c2c070a4f33a66d1c19f46e1b84902a10a1c4d882921a6752380004c1c85fa4e46c6251a98d4684e9060ba25c4f5198b92d062d230b74820009f17f49a0ec52a1b14e6707f1671a007081a1a,
0x8103669445fa4e36e368399b304e4c0a695d0000844b1b43f29542d90d43c42d0e9c61f26f9069c931c70d0e1c1490000e210e27e9500c8e518638ccf95606a1a8139531ca1a4978000d8550700e74a601cf69cf3d6308b402f2c0058b29812be3e0001e82c459858a5203a544cf14f2e8300100940842f41f0932d4000a60be,
0x8003d05a8488e102c960f38bc0401b8490bf49c1ccd00cc2ea324b58620861c47306531e7d8181f50ba1a01386b2623a0130eb0b8304879b60206cd2b1f94aa6d52802726019c8706d09e32d2180004210c4b1361cc95cb58c82ea188218cd340194c787249c7d8180be4a27d453027260534ae8cb4860001086612c7e0d9a56,
0x93f06c3e8b29b40664f80709402657c570951565786d0861ba4880896c02c960598933e007cf78a51c094c732572aa19c9b91103839c6fa3903e5d83684f2c6140f991006a8fc56a420368f8000213d05a82189112c82d2c8fa06e4fc1993e2dc0fc070942da1bc0894a026524b32520300a85824f2c6140f991002a3041aa3f,
0x96939e59c379ec00e5b01f9eb1845bc9f96002c0d87d15f304594da03327c2301180e1282452c8132be828c80ae12a81cbb8ab2bc368430dd244044b603547e825258ad484000109e82d410c470de12c5880ba5b4184f50f93b4767187c9be41a724e81c3474705240003884f887a5a1f62d00916805e2c5291670de5b01f96f,
0xa5a27e124c00112fe5a05c12e1765e04b94c2700b89b91103839c6f92303e50080a4416e9040da3e000084671c43d05f0b504311c4d0709574ba3e81b93f0664f8b703f01c250b686f022528b32521600485994b2c0058af98216a5cc0994911808c0c02a1229600ba5b02a3041aa3f000084f416a086238708de12c5892e02f,
0x96c27c9345509502c0a8bf01115e4900c94d3023a46f0861744b86d9771723a10319026c0b9059762723f00f0e71ba60c0e8672a80d4aba5d02a3049a84a2a639456a4216e90504a4b0368f80002119c710f417c2d410c470e71c2978b38ff26440ca090a0b62a01d90d0e229cce0a536a3400e08c04634c380910a05892e10f,
0xa063204d81720b2ec4e47e01e1ce7cc998193a2374c181d0ce3900c9544a63852f0e333e1a8139350941a49786d09e2b5210b74828252581b47c000108ce3887a0be16a08623873a5f05e59c891653027a8038b00247b4158b50625880b15f30423011961284244c28d00385a4c20a849834cf30121284392a00f24a2cc4b011,
0x9840225b0b402f02c0a8b298102a50c0c94d01e4945509515e49056a4200037cb30b14c0250099840225b0b402f02c0a8b39122ca6040a9433d401c5801216624cf682b16a0c4f801f2c4058f78332be608460232c2508489851a00705424c1a67988725401e4949f24d154254bf01115e490c08e91bc2185d12e1b65dc5c8e8,
0x8e11fc394e895206a0601515530605c910dc10c36cbba0632082cbb157280825258001c40506f01f4c63a05c12e26c95c5d8e912e3145ba41000084218e63029880283d29e0eca71da02e4c0161d91d64ccb004c0106600d84f28865c750fc05a310099d71884bcb68f91fa30c9303910e6545380035a1287d0c628e9844a013,
0xa5f0da13c0002119c710f417c2d410cf908e4cc2186da0e1ba488a903502c0a8ab8c3032744720191c2990aa86703839c0fa631be980b391202a50cf5007160048f682b16a0c4b10161c625c598933e007cf78332be6080da3e0007a0361f21cc58046a6504c3acbc8e92625581a86a04e54c7f06924e000360e62a838532019,
0x8100dc2485fa4e36a450388e60e6680fb0301985d4fa97b1925ac65a43000098d91f80c69a00283b18e0f4631d802e4c8161db1104c48984e0106580d84d2f46647f8fa05a318099d71884bcb68f91fa30c9303910e6545380035a1287e0c428e99c1189130a235329612843400e0a849834cf310e4a84f92697e022605310e7,
0x8113021249f25a21c16c8593221a1c47f1671a0070819411a62d85403b14a5f0281610aa5450805141a514ee1923c2540330430c69a0fc9911ca61836027366454a98e526a1283492f0ca224358db41e1e05385e2c20dcf887241292c0da3e16e90480a440a6900efa49000338e21e804c5f02088f1ce9a4100c121e2f4f39b6,
0x9923c25404b8790cc10cdb0100c69a03288941e1e05ba4120291029a403be924000ce388098be04114c7e09b1b43649a8039ed0567ac8916202c5993015f1f02c0090b312c2d4800160547c80f81929a7bc52815182378430e003236cbb8e328c374c1a063205501aa0b2ec55ca001e1ce0748893605c4e4bc0ba25c2e4b417e,
0x97c29e1e82816117c0802a9511820d9080510e4249069450de4d0ee1921905d4f095019a40480a440a6900efa4919690c000ce388530be20e14c2485e0700ce9ac171392f04d4d90ba25c248210b92d0254c397e0226042493e4b44382d90b264434388fe2ce3400e10328234c5b0a8076294be0502c2154a8a100a2834a29dc,
0x85127c9350884b2fc044f0192302314ee85212c958310430ce9ac388e63ec0c0fa8a617a0f84996a3649a8da96926e684740263f2644759b604e4c0a695d0ca225078780a6900efa49000084671c42f8104530e60da9b12d13f0924382d98002242c9910d0e25fcc38fe2ce3400e09408440ca08d316c25cc40a80765400e8a5,
0x9f43647e1378e63ec0c03826b3f2320330430c69b45e83e1265a83288941e1e0000ce388098a617c082298fa1b34dc95087a4c27c9345488a2fc0442a1613023142885f12c9450605117e9390884b0e6680f01921985d4ee8521925ac29a403be92465a43000338e20262985f1071b30c69b4450542c22a1260510be4392a20c,
0x8e912e314c00112fe9349fa5421e9305488a0a85842885f4181450884b3c0648ee8523680403104336e368338c83f09bcd9a6e3ea174340270da9b073a6914e1781393029a574328890d636d0787816e90429a403be9240002119c710f417c08223d380261d6170749a136c0409b26a36a450fb030000338e20262f8104530e6,
0x8243ca3703d8b83440d0c701e34a22cc98c924e5483f9473ce2dc001a043a640a5a721d02e0971364a02ec7489718a6000897f49a4fd2a10f4982a4450542c21442f8e725e830289b40201a013a110966dc6d06d322780c91f84d07742906b1b683c3c0b748214d201df492000671c404c5f0209b20c69c4740b825c4d9280bb,
0x8f722c3148c8ef0a6000d6a1243a104a3a7500a0f4a783b0e87680b8f400075c8c0f30d21280404f2883f0168f92dc1d00a8770e6134818d60083553987922e0300d1d91303ec3400b0fa364548f722c0001c212010874771494e80390b90242a1f07800a0ec0547687b0ea328002121dc1e06aa7315048cf41253447881087c,
0x9183b231c250080740142785407a1a87b0001ea2645000114632cf30213c67a0910a83ca370d10343b62a8d288b24e5480009e3400e0920f209852d3b0041aa9cc6b9030f2374260081f899c278880961a4ed0171e4000ec8c71ea1d01d00507a3189902c26244ccb01b3323fc630133ae3109796d1864981c88732a29c6c8a9,
0x94800451d3c1db29e4cc6303c00a0ec3a0f40003dc9a8a2002284359e404279d3b84d206358021e33263cc8d0d50988600621b2de494d100013c6801c1940108706c0c40ec5283ea7903665c899991fe4c0160c60264bcb68c324c000ca0c426451d3c002292268a39a43440d0910a834a54c939a3000680a51243ce9dc0b9d7,
0x89e1ec7910ca7b1f80787393805c074339371d0551299350942e0970e64c42ec749800225fd2693f4a843d260a9114150b08510be38452a0c0a27b80fa0f34a7c43908e4cc1b427a112a806d1f0b748214d20000042338e21e82f85a8219f24f40b47e9441f25b8270080e8054259180f245ceb017018068ec8981f61a00587d,
0x84a0f052d4001b332580cb8ea2640b06201325e5b461926000650980c628e9fc0621b2508653d8d60083dc2a0d91980004f21c1a879027a7e02a1d4b70791563e0168d80083ecbd0d72060006a0fc0ec1353e8a82467a0939e93c40843f0243ca46c3e96f0001e8921e64369f0008a31962844c9e60423d0001e33263cc8d000,
0x81b47c67523800168598351f80dc24813a831f40cc9f03727e0384a16e07e04ca496d0de044a5018054599290152862c0090b32965800b03547e000f416a1685780b16250440c260081ac01027a7e0002782521c3c83606a28101013d3f04d4fa3546507402a7946e0771d86881a00a034694458fd0ea0341c80013c6800421c,
0x94041292c000b42cc5487201f5082585901202c0a858a600325340a8c11bc218700191b65dc719461ba60d031902a80d5059762ae5000f0e703a4449b02e2a63949a84a2725307302612c108759b61ca6187496912a1b836027368040d98a60d2174db90f3e80c0600203ee3985f9b10e0248398ad33c674cd8ac17a26d04a4b,
0x90d0e229cce0d003834c380910a024cb50bd07c405220003661c03394c2f8710870ce2c6a1c7c9c743c724d390c0b60181910b3fa00c76800008710870cf50c0e04c9d213a8810f028354101109a63525540009a34c88811a8512c2c8090160542c53001929a054608de10c3800c8db2ee38ca30dd306818c815406a82cbb157,
0x8093aa3791484733006cff00d32e3a8fe87e18804c0501a18e18006839186154e88460000fd120083287e8a5a890c03180994a004314751471fa5243e9960363e01680a0346646f0fd1ba0348b9d401e1e00a9d31dc1dc3e0c30aa7442300007e020ca0741f48554403b152504529b520459c460231fe4c8479a521416d0726b,
0x8481de5ccd504744222cd414536e114f69593d860d0780036272cdda8c3725e0678881385dcdc0873524108282c19c41cf582f3285086f9413fe5c0821753d4424ff08b350514db8003625c81817a30ea2c050ef15c3c42421401c360022130fe3546507402a1e46e8fc05a3ecbd0d7206000762160ec3e026a8a19a74807a26,
0x9181e01187791b378124e98453dc45cca800372560e503151c41482a112127c0a00df2343c0a19942326ac170ce05a6a4189d310c270240ef20e7bc449b908e6ec459a828a6dc229ee22e654001b13725e5469042ea840b89ff2b8340a00df2b6758a19942f033c170ce2ee754169a910c270449ba3084a4c3a8b2f6750189d3,
0x9413ae000169703046bd4880b362a34d79972f033ca10df2f6704a29d835a658001403725d884a9037a568681181e05750811b3e05d08210820a5cd091073d65086f9413ae0b06703151c72d07982252614dd02f3802204e15937e414dc0873aa22cd414536e45cca971400000d89b930c5dd479be2b8340e70802b66f4e69f1,
0x909526414cc1825246b4cb17140021cd49173b4504eb80005a6e54a00b35e65cd8a8f28437cbb29030e7f8a29d835a65800140372425499ea2e8410c31292e6848c29ba28437c4409c28a6dc459a836002cd7a9110e6a4a09d72e2800d69960000b4dc982524808b91043084a4ba9d930e804a20df114270a1997112708439a9,
0x8ae18a3a90a00e32c06d0b8af332378048b93424700003832827876147294350792120ec7554b1c539c200c31293967b0c29ba2b03404409c2ba710459c32f433cc19982ee6e0000862f0730ad10552a33cbd9c32ee6fc4509c2b0340449c22b6810d700b2e4410d89b72ea764aea0328837c8d0f02f27bca19eb2326b083105,
0x8a824e7a4929360fc090f227b0f63450c00c4361107a00043a2a47b86a1b00101e0051ae2083e8810765387700a2609fc7890218e3fd0b00e33006d0a8ee32e1b0919a41aa0f0798690000e0ca09e1d851c25a123a6a5c1207b1a21f53ca180188748b0f600086c940f50e83580203a00a3642407f20c0f4630f00144c93c0ef,
0x9d50da8a00487d10289c268ee0147f006a1d1523c4241ff2ac3600200c03435c3980b1d81d80a9fb1601d43fa125303cc348d50781280414b0ea1e46e84f2883b44e9d108c0245c9233480001c1944482781f84c28e3f54c87c4280383b29642e2bcea00f3a6a5c7689d3a21186a83c1e61a4000383282781f94729412d09298,
0x8c51d46580d9991bc750079d319a89804a2908e7f8069fd0fc0280d0d91560348b94b5121e00a9fb1601d43f83910e65453a250ac3b44e9d108c0245c9a12381dc950fa05a3e47e80035a2781f9471f884d4d0a824e7a4929360fc090f227b0f63450c00c4361107a0001ee1a81e0050765389827f18e3fccc01b32e1b0e900f,
0x9d51bc6600d9971d43114da135341dc950fa05a3f54c8f91fa0e44399514e8942b0ed13a7442300035a2781f84c28ea714c14b0c0129338c60260e44399514e30c2aa13534000d689e07e51c7e0c45363443d0244300303ea790fe4190e9161e00287b0004364a0778821ea1d06b004074014798691aa0f01e8c609499c99278,
0x81a0163b03b0154321303a8ca1a80106b8820fa2047700a0b6114ff9371e24083c8f134a22c9686124e548068394500250b00e294009138cd42a3b8a48763a403c620133aa378638ff1861547689d3a21180022413c0fca32121b06654e8041ae2086a8ca1dc0283a0151b2330789020f23c42700842c03825a9742a3b8e900f,
0x9a31344ac3b9250823ec34226012850071480048a436a1715e52c301d401e318099d30d8314751960366654e8fd2883dc2a0d919830c2a8ed13a744230003288904f03f28c84827a9e0481fca387b23c8700612215086c8d92526c790109e316279c659a0068288009a31182843185800615c311280284ac8e9fc01a7ec83808,
0xa1401c520012290da85c5794b0c0750078c602674c360c51d430c2a8ed13a744230000706511209e07e519090d41f065d4f8240fa5bc3d91e434030910a843a2dc939a33cc0850ca7b3c62c4f286b3400d05000134a380519090b400c2b8622500509691f3fc034fd907010a203f9060ea5b87800a1f00b42c9083fa348778ae,
0x9d51bc31c7f99803665d4f9d72303e4850f30d23541e04a01013d4f0c30aa744230000706511209e07e130a321254000c2b88d0b655cd02792580503e0242522e83d8d13f40350c00c3fe5590ea740180690d92801234c6b0040e80546c8480fe4183c8dd1e00287e02d0b2420fe8d21de2b83b87c2561dc7d8680161f513009,
0x8932c252c001ee2c423859aa205a3ec950f92141d80a84a0101e45584f198000260741f836550a76342234929360ac00cf227b0b23c90c00c2540510d8442522e87a0003f4a247b86a01234c1e0050e80541d8c70ee4a8ec0171f40b42d8453b62a8968611fa1d514009294009138cd2921d90e8a90f22ace900f18804c6c29d,
0x9691f6064b98b45460d51f8ad484000f70e42a8588591e8134a90af0aa12a368430af2be37c918121285581a80f27c54c7f0321f43800c83727e38c900dd2445b81f8165045ace3098070274959ec00e7ac8916d0de044a51664a457c7c0b00242b52103547e000721542c42c8f409a168a8c11891220234c11f203e5780b1f1,
0x95f1b4218090941be48c6e9220225b0ab03502c0a8a98fe02a304700191c625cf801f3e64000c97315a908001ee1c8550070b554a0e04e92b132718f60072d40fcf59122da1bcb793f2cc0bc1b0fa2ca6d01993e01c2500995f15c2545595e1b42186f9231ba4880896c2ac0d40b02a2a63f80a8c11c0064718973e007cf9900,
0x99c11e17856a4206a8fd01a4a0007b87215434c5890f0ce14ea9c430df24636caf15606a2a84a9531fc2bcaf8e00320484a0e324037491011294059411664a457c7c0b00242d55280f27c0c87d03727e5b81f96b3e6800bea053e46a8201a91c25b4d689a5482b52103547e80d250003dc390aa1a62c42c8f42a612a2acaf0af,
0x8231a62d8489850005886708e152aa01a95724654c7f0de10c3800c8db2bc38c900dd2442a84a816054054a18af2be064a48b00240484a0b554a044a500f27c598178321f45a4b803727e5b81f96b3e6800bea053e46a8201a91c25b4d689a0702742ba22050884710040645944f89913c00c6a1e854c2cd510072903480e0d1,
0x8161480ecaf921152aa0b289f132278018d43d0a9859aa211e6950726b14ea9c4996a34e7208e12c24271c150850524345f0201820d85e83e04e2b0cd19d33e2b4390920de4d06417519a404a686438a0610f88e15a9081aa3f4069288fa4533a91c65a430007b8d98700ce390aa1622f8204672a902c584a115f3043400e08c,
0x99d48e32d218003dc6cc380671c8550b117c102aa8430db2bc374910aa12a058150af2be064a4812128044a500f27c598178321f45a4b803727e5b81f96b3e6800bea053e46a8201a91c25b4d68df2462681c15606a2742b9531fc05460a220503800ca211c438c4b8040647c00f8072907cc880d2038240118d1284234da960,
0x9f2354100d48e12da6b44d0382ca27c4c89e13a15cf42a64440a05994b442388b0016008a18af88f19caa487a5a27e124c00112fe61c4a04212e620a801d43e238e281829a1904996a29e1e8d39c82384b0909c70542141490d17c0806083617a0f8138ac334674cf8ad0e4248379341905d46690115a9081aa3f4069288fa45,
0x8282a00750f97e29a57410058046a15118571380e00014e04869840098134ab0bea053e4804f99aa0805a81f9a91c25b4d6a03494000d316e136aac1a95724654c7f0de10c3800c8db2bc38c900dd2442a84a816054054a18af2be064a48b00240484a0b554a044a500f27c598178321f45a4b803727e5b81f96b3e6800bea05,
0x9c52b0008190071aa7b003a211e67ac328001007a0021c8136ab81a9531fc55c918e0032378430e324037491016054054a18db2bc2a84a8af2be064a48b00240484a0b554a044a500f27c598178321f45a4b803727e5b95589a5585944f89913c7a1530ad4840d51f8003dc390aa14e048698b1080164ab4128833b6214b1220,
0x89855826d571c93a04382d90b264434388051ac3f8b38d003840ca08d316c2a01d8a52f8140b08552a2840289e924233c47a0f34a29c2f15e02c239511612962c95690148814d200004187b87215429c090d3162100ac07c9c7392714ac08204a0081908527001c7a000100010e422355e094429381067251102838c3e50f9f4,
0x8ad4840d51f91f48a675238cb486000d98700ce390aa163102ac95517d0442015814f0f4094b19a73904709612138e0a84282921a2f8100c106c2f41f027158668ce99f15a1c84906f268320ba8cd20247d2299d48e32d218004187b8d98700ce390aa162562588a801d108094a695d10676c100584400a011a85446abd0f9d2,
0x94a01e4f8b302f0643e8b497006e4fcb72ab1340e04e8572ca27c4c89e4440a0f4007442388f5829008a186728721e9689f849300044bf9871281084b9882a00750f88e38a060be82229a1904996a29e1e8d39c82384b0909c70542141490d17c0806083617a0f8138ac334674cf8ad0e4248379341905d46690116a0c4f682b,
0x9231c00646f0861c64806e9221b65780b02a1542540a94315e57c0c9491600480909416635c0894a01e4f8b302f0643e8b497006e4fcb72ab134ab0b289f13227856a4206a8fc000e42a8538121a6168200f4ab306a54c7f1572463800c8de10c38c900dd24436caf0160542a84a8152862bcaf8192922c0090121282cc6b811,
0xa0d3ea2f41f0e722a4052211f48a675238cb4860001f9ee3667dd5b9622a00744202529a574419db04016110028046a150f9d2130ab00014e0486984009a444ad8388d00384302d8cf1da43ce8002064721578071e80006908000842911ab50a283cd2a112a2238118542c2234da8512f814d2000041824052ab406a54c7f157,
0x83b1525045399c20459c6801c1fe4c8679fd214ad5112b614aad04d86500a0a4f50073d2acc40ab23da0ac6987016a0c4488502c4ac4d39c82384b0909c704a58c1508504e2b0a787a052434cd19d17c080cf8ad1820d8390922aa6b8379341d0098641751d66d87298619a404360270cc10c388e60d66243298f0c67d8349dc,
0x95a2384b09095904a628d504034e779108f33523850017d1340e1029dd13a2ecb703f2d6818190fa06e8140909401e4944c89e006350550953d001c579243d6448b686f0225286f2632cca100f0e703a19caa2642a63f80a8c11c00645e83e1ce4545a8313da0ac8fa454069281aa3f15a9080da3e0006cc360721c458c722b8,
0xa060643e81ba05132278018d4024250f400701e494f59122da1bc550952cc9805792417a0f88fa454069281aa3f15a908001b30e47b0588101beae4c713e49a7207c97e0227140c17d04471ccd08004a0101908527001c7a18118a20c7aa220502592894e03a87cbf14d2ba0802c0233320a04295133c0ace50c00402fd27027,
0x8e45707b4158b506206d1f0003dc6cc360721c4558b1aba31c4f9269c81f25f8089c50305f4111c7334200128040642149c0071e8604628831ea888140964a25380ea1f2fc534ae8200b008ccc82810a544cf02b394300100bf49c09cad11c258484ac8253146a8201a73bc884799a91c2800be89a070814ee89d1765b81f96b,
0x8e722a000f71b30d81c8711563d82d15e81f3e64ccf88931c8064590121c2304589430007b8710b402aaf091016054370430193a236d070e40325481a8e14c85543381c1ce07d3181b47c0007306c1c45586f0145760d4aa8672a68380e0e71b42180fa631beae46e9220225b00b02a02a50c5801216624cf801f3e64cc0c9d1,
0x936102afc0897f49a6046293f31c259289c81f22fd271c733409cad004064470960071e8484aca220506a8201a73bc884799a91c2800be89a070814ee89d1765b81f96d0de5981796513e2644f0031a85343217d0447140c21f11c47d22a03494000d98722d05a8409e957c04858ab91662580896c02c0a80c94d1bcaec0aabc,
0x8bf49c534ae8272600005e07229c0856003813a15c4c98b4440a0d3040442698d4955356564110582404b0128b223a568a801d0429541324e29e1e8daa5017c9444b8c5300044bfa4d27e95087a4c152aa06788f2bc058b08c2136194f50073d2af90f88e38a060be82229a190739150e66cc8fa450006ccfc9623d85a04716a,
0x97f49a7187c93f4a8000871803907116185b2166bc868713883e46801c39269c6994800c0c8019f443c0a1109db38e7240000419c43911083584728600200542145fa4e04e5688e12c242564d50403525541499904416010ac034e62ca78f51300e04102513a15c4293804a4e48fa450002f03908013488d6099e180080a801d,
0x8f33523850017d1340e1029dd13a2ecb703f2da1bcb302f2ca27c4c89e3d001cf5ac423e91501a4a0002f0391623d85a04716a100b140e0d10e234ca410c0b60181910b35e00cac1c4586725099811b02101288358488d6090f4982a5540cf11e5780b16118426c328050520005e0722c4238401eb5888f09d20c2f80449ea1f,
0x8ad4840007306c1c455807ac74a843d2613e49a2a55417e02233c4798118a5780b096084584610952e27a80393657e7a55f1c50305f41108058a24cb50bd07c1ccd98003667e4b11ec2d0238b52c604a2149c0831ea8881414e58087cbf0200b008ccc82810a0ace50c00402fd270272b4470961212b2094c51aa08069cef221,
0x89d25601c6a8bd07c5343217d0447140c11f48a000d98722c45a8470813dab2c090b52002c47c1f203e5780b1f10e45841b8003dc5885908f5940fcb79dd2da6b50217d1340e1009de13262d01a4a0005a84e1a759293054aa819e3b40103200a668e30f921c950e498e000588e200611c4fd6412415c2546f2bb1564940a99b,
0x88504e568149992384b0110582425641298a354100d48e1134b3410ac044276ca78f523e914000bc0e4270401a6106b38e921e0502601c2235820005e0721382011009a59ab0ce4a13302360001c421c21566040352554d59590441609012c04a2c88e95a2a007410ac004c938a787a17c9444b8c5300044bfa4d27eb20d3ac9,
0x91c2580882c1212b2094c51aa080084bf1a91c28781409a59a8847100406400d67a232702101288359c69d64881596274958071aa7b16308f5945ad030321f45a4c203740a0484a0b312c044b60bd07c1ccd991f48a0d51f8003dc6ccfc96201c05d6824c21cb3054aa838a560678ed00058847085006b3c100c13942fd2702a,
0x80359e88c9c0001781c8b108e1386980308010ab50201a91c2269669ab5a2084bf21e0500005e07213869840222440b4c4a01129404d0296605e0d87d1653ee0cd0303547e000071682d6b48100c13942fd2702a10a09cad029332470960220b0484ac82531447d228001781c8101ab5a2080609ca17e9381508504e56814999,
0xabb02aaf05aad602eb4007ac72c6ae8ab9791d4098749311c667c350270e66cc369913f00c0fbab73ea298739150d27700003f3dc6cd6bacb100b54038d534eb244e92b3d8b18b5ad211e1c8f801f3e6400b48fb17a0f8399b30007b8d99f92c40385aad604a20d670855a80003916211c270d30bc00c2016a83200a389102d3,
0xa211c408cd80040645380e80359e88c9c1512c4000b108e138698a600610ab6c6a9ec58a0196a9a75920003916211c5a0b509c1002f16d0381363cc4c89e4400a0f40074463d0f68d500cb209f24d2fc0450f88e38a060be822000588c008e3d427040ad91d02e0971364a02ec7489718a2dd2080036a398c0ad829a060150de,
0x96210809441adc29a0f45e2da102b64d3ac913a2ecb703f3d6448b686f2d6b48b32602d26105801211eb28090941662580896c02c0a80c94d1bcaec0aabc01eb1c001ee0e41b0710942ac58873180168b74210932fe25cc417c0225400e97f47a53c7a800128600a60835b8100d48e13566284d0380481604c9d20425f90f028,
0x8a955033c4795e02c584611ea00e7a44f09807026c79a2005087d6f1ed1aa34ca40065b669d64a2327008cd814e03a544b10002c45a84714c10a2716f840352384d598a1340e0120581327481097e0000884e1a643eb782c0212fc094c521e0506a8202211e66a47089a0702644f1e800e08cd81ed1aa5380e8065b688c9c151,
0xae00001c84a1623005a0b508e100b88959ec58a2716d0002c4238b416a0e42005e2e135e4282d9c45984343890f4983400e0a955033c478d32905780b006064584610050527a8039e913e590179670de5b01f9ed2565bc5d89c5be00d6788404a20d6e000128588c01682d42384014c5c06bc8505b388b308687121e9306801c,
0x9ee1c437cb4ae65c823c391f003e5ad691f32005a47d8b45ba6056c00f58e254370003dc1c8361b51c4558b10e65ca1bcb603f2cc0bcb78bb2ca27c4e2d93d001cf58c22c0058af88f19cb8cf68d521c950032c827c934bf01138a060be822100b88000942c4600b40722d42397224c152aa00016211c43c672e35c22f41e94c,
0x9671ae7c80f8b25947c43908e5c85ad691695cc03c928aa12a2bc921811d2378430ba25c36cbb8b91d0818c813605c82cbb1391f8078738dd3060743395406a54c72935094399728950dc2b5210b74828252581b47c000f70720d86d4711562c4b9c150172d80555e0101282d47d813308064a680f24a2a84a8af2482b521000,
0x9ab29abad6f0233608781414e03a88c9c1512c4210128835b80004a09c34c880c0080298ba81e94c5b82f16708204a2041117c0225fd2693f31c215098000e42504e1a63007257481d2a2588a683d29e6c042025178b44112de1022381097e43c0a1118f400c0c8419c900a66800072004270d322035671d742841ca4cc5a900,
0x9aa080884799a91c22681c1a75922745d96e07e5ad6909913c00c6a00f24a7a0038aa12a7ac8916d0de5a5730af248599420de4c64e47e01e1ce0743395406a54c7f0e0032254370155782b52101b47c000f707236a388ab0b43d83917682e26e3a09a84a1704b8732d81763a45ba410006d49c1815d8b445e83d04257400072,
0x96b5a4599301695cc3795d80f58e000f706c1c4558f6014162268732f00ce0707395406a07c7e1531ca4e1760e65b006d1f00036a558c0aef2220707393605c07d3193509437d300e64ca59c891612847a8038d00387a46a0cf1da06d1f0000d8388691ec0287c85888d27000d770183883e4402ea392ba4c0aec29abace3ae8,
0x9e800e03c929eb2245b4378aa12a599301695cc2bc920de4c60787381d2224d8171350943997809b1e6880142231e80181900533400d771c61f24e4bc1c931c2e89713e49a2e4b417e02287c471c50305f4110ad48406d1f0b7482000f706c1c4558691ec0287c85888d300205788381322784e8bb3d001cb703f3d6448b686f,
0x8910a0589738950dc000f70720d86d4711565e819caa03503839ca98e503e98c732bb0368f80006c1c45580a0de5e6baca62ea354101108f3352384d3ac91340e04e8bb2dc0fc4c89e2d6b48f400701e494f59122da1bc550952cc980b4ae615e49056a420007b8390e21287b05898010037d790bb1380e0b703f132278b5ad2,
0x8251645400e94f1ea2081280017c390aa14c1087b05a0d22142017b83b1525045399c20459c6801c1fe4c8679fd202910000d214842d7b08505671c149992404b01105823a72010a2223e9140002404c69d7aaf31bebc840af1302bbc4602316004847872166258f801f02c0a8f9933032744722ed02aaf0f682b1a61c05a831,
0x8004182f8721542982109f1ec168888b1afb128044a500f27c598178321f45a4b803727e0d51f800024590b7afa33c5400e8c004053cd80bd1360882c0265ea0851100017c530121a75f22186d95e1ba4885509502c0a85795f03252456a420003780a0135f0ad911ab5136194028293d401cf4ab334ebd41389b1780806099e,
0x80406401ca40d25f800c6a0d12847a12916002c58d7d82350a57c7c0004182f8721542982109f1ec1626984d0b42cc8897e8e2008a191002821e9690f88e38a060402f72167f46701c0002f8721542982109f1ec168888680d25f807067a861a21c4028e221816d1002821e9690f88e38a060402f7216bd852ab41a61c048850,
0x8cf008711800fb168bf4b402f2ca6040020c17c390aa14c1084f8f60b134c269111665fe16c86871216bd887a5a1a007052ab438a560678ed1a61c0488500040c8b125200a0a4b386f3d401cb603f3d2278b59c61300e04e85700e3d00020c27c7b05896e13488d7f01d29e3d4a88b2104094120581022381097e43c0a1108e2,
0x8123d82c5822fb16a0c40020c17c390aa14c1084f8f62222c6c0d7d8b50625880b1612843400e0d329033d800060640147122005087c471c5030201808031a87a0039eb2245997fa235fc26d5595f1f0001060be1c8550a608427c7b05896e34cc085902456c5400e94f1ea20812800298210d309a44420180a8621e9680013e,
0x8003dc2f8721542982109f1ec444588b0b062903480e00606433d800051c48801421f11c7140c00027c88868002102c141900729000c6a0d20387a1520d12842cca596002c58d818cf60026c798051c48801421f11c7140c08004a20c7a94e03a88c9c9511640917c9a66045bd7d16530257c7c0004187b85f0e42a85304213e,
0x89c34c43868b084b47140c10e0b62017b90d0e242d7b0d003834c5b0a80762955a0912202d4b98a70bc7c9278180542395101712c2c95209b0ca7a8039e924233c4795e02c58583163606054608004187b85f0e41c2550a608427c7b05822260eab4d3af904a2c8a801d29e3d441025102c14018d43d001cf58c21a25085994b,
0x9e9614960482b402e2585203b164a9853aa72c61c0548b62d67186901c1300e067b00136194028293d401c0020c3dc3907095427c7b04e1a6388878681e8612258592a602c960b1850120ad0b59c61480ec4c0381525044d86520459cf50071fe4c8f48d421416c0103221a1c45399c00a35880a44000830f70e41c2550f6006,
0x90d0e20146b10b5ec3400e0d316c2a01d8a5568244880cf11e29c2f1f203e5780b08e5447c449961296001061ee27c018b10b3618c206830921e9690f9f438a5600103200a0a4f50073d2c28d3af913a15c1293900e3d111307162c100020c3dc2f8720e12a85304213e0247b185aab2debe84d0382ca27c4c89e0000484e1a6,
0x8e42a85305f0841c2c41531e961469d7c82561c3446b00406400d868b361858c1589d25601c6a9ec616000f70be1c8384aa14c1088309f01261e094418f5102c14a701d4464e4a88b20005304213e00434012b0e05088c9ca211e60917c89a5486995321f3e87a46a0003dc2f8721542985885900361a968e295821c16c01032,
0x8d7164048589430280a8b49840325240b92016a40052ab4122440f901f3e225c710191c2c400020c3dc4f8721542982f84201362616c8687121e9686801c216bd8e295819e3b4698700040c8b130c000830f713e1482cc02006624c30b182b00e3540020c3dc4f8599ed62248c6f2f82ac0d40930f2a63f80a8c1000830f713e,
0x9af00656029a40000580022101187158b05b21a1c487ae31a00706788f2bc058b185012008c001601184286908e62a0b89a84a26e4447302603839c7597903e98cab2f31be5340c02a0368f8000161d038836138028c512d1c50304382d8805ee4343890b5ec3417e2231e834ca4006624014149ea00e7b5889e913e59017967,
0x8c00402f41ea225845316e08204a2041117c022254370bf274000870842fc0104d0ce36a6018c1610a217c2a88a4181445403b41e6945385e11cc548593214a86c7f167206868699e60a690080a440005810808c21ec5c2d90d0e243d260d003833cad8a40762a4450542c21442fa0c0a283cd28a70bc2398a8d32900181910b,
0x91a1e00c0671193580bcfc10620a11877909382124ea17a19e5dd8d0453da45cca82d5285e5469b82766ed461bd40e000d89cb208c6c7811b378464d603019c4188282f380424ff088138619478873aa22cd411732a0b54a0003626e482177634648ee9453c2541060510cc10d078780ca224efa49000840310416320d8392c1,
0x9b11440fcc704c1b052d8f00113e2cc508993c40847a0003ce2dc7b9163ca4d90e00c2482a10c8d12464783d0240fe4187800a4364a077882000288761260f83c86bb1d1e0464de91b3785686803019c574e202f3285e8679421be5dcdc1414224118d97951a0b54a11732a6e09d9bb518564f614536e6f50380036272d8e1bc,
0x8983b005ced8881fa5103a87f3f62c000213294158d11d609ec7c5412526c48c8f1e40421e8121e716e1fca39e31668700609e00286c220a11323d0000f70a81380421909812c1e0d400835d8e8f31b20e00283b29c4c01612f2166500d87d2ca65c7519003c310099931924cc5a1272a431c3003d1ec664b20c30aa3b44e800,
0x9490d03e8168fd1ba0348b87802a1dc398d60083e4850d50781280404f63e75c4183800a68c6e03b0e8790108f400079c5b8f722c1d43f9fb16015c5a8f314078c5980007884c260d829427d0eb2001a7fc8f9fd0fc4b00a00a0344ac7900d22e1600187802a16c700772546901a0fa05a6848e1293183e47e80917251801149,
0xa272104ac7905800616c701a40686848e1293180002b1a24507f0a3b220284ac7912d23e160019fe01a16c701fd0fc6901a00a0346848e1293180245c946004524340fa05a3f46e80d22e1e00a9fb1601d43f800294158d10f80ec84d908142563c89691f0b000cff00d0b6380fe87e3480d00501a3424709498c0122e4a3002,
0x9d802e84d8f9db1103f4a20001d8360a50563ac6891404f64800c2c9080b655d13009258051129cb2522e8fd00d3fe5580601a01234c3a0150f23747e02d2561dc7d8680161f4a400228ec88fe8d242803909b2142e4087800a1de2083b8731ac0107c90a1aa0f0000ec1b05282b1a245012d9180d3f672cff91f44802496014,
0x9842525106f9833305050891744650ccb9bb398000d79860584159381a01241c069173f40343c0153fa3483b87c0001d0051fe42ac980621d22c864260f6000350020f514235c818001b03c90d04d64a0106b8821aa3287700a0e8054789020f245d0b00e0180683b92a42a3480587e1f40b4fe3221f23f4048b928c008a4898,
0x9c2376730b8b2820ac9cc39c528665c001af39e0b08c32a42c458781581a046cef95b3ac6f09d97819e6e4f71773c2110778473f00b86717b3860c4e68493c0574df00037473c16118116ca48290742a424ec1842525106f983428504ff8002846188217165077cde13b2343c0dca002326acb810405c338b9a022ea76418a08,
0x9cc0006bce7b2c3f26f09d9742086e4f71734041107798425211cdd98342e5e0678861385dcdf97b38222ce69581a04208283019c56cde9073580bcd59186545c59410564e224e114332e6ece60493c0574df18738a000d79cf058cacca9b8276458781bd3f246cf81742084208297340441d0a98425260d0b88613822d94889,
0x97e008268671b565ca54821052b66f4839ac39a7c4bc9bb2303c0230ef23677c249fa212760de13b28837cdca9428275c8b9da10e6a4229ce28665cdd9cc0006bc16b2d20a41cd61053704607817619e46cef9093b05ece19793766f09d9441be2284e0461de6e54a1413ae45ced087352114e702c656124f008938450ccb9bb,
0x8ba170cd04a8ad484000570aa66658429a40000150283321ce06d1f00003c07198b2e19ea184d86500a0a442acc2fe9349fa54000558e210e36a7ad980113023a4be97f1744b8490421723a04a97126c0b89c8fc03c39c0e8672a894c9a84a1cc0987585c12e1e45ba410368f80006c1c03a0bf1b765ebbcc031800055887084,
0x82017a0f45f93a298b7041025102088be0112fe9349fa5410ab304a86e302bbcf5b30000558e210e36a0380233d320825258004148199e17d40692800204400cecc91df492000f01dc674834e0a48000708df33933a6752380033c6699c12c23e91400120238cdcb3901488000810fe66c5d465a430003306433525c2dd20800,
0x8bf2747ad980003de2a0ab1c421c6d4073405926996709d2567b0039e92425780b16106e2397096b5a45a59f000160200418bc0e47a80716267e058af9212c252cf4007164048f69cf16a3ec000b03d4588b4b3e5a45a96496939e698201ec00e2742b9a91c27a46a2225842699700206433d4300734e721619ab5d61cc1b0c0,
0x88f06e7187c8ce4985818b9c93a0439a01815de2fc9d0950dc234198b109c001081ef150558071c436ad08920ae666379798ab24a054cd8000d8388ab00f6820ec5295b14e1786701c11c08c69870122140b133f1a23580233d11a0cc5884e0e60d86002017a0f4a62dc104094408222f8044bfa4d27e95042acc12a1b8c0aef,
0x8491241089f24d12a61cbf32f12e1e4db01036ad090895411a0cc5884e3662987493101ed04ab8c31c8064708a51c667c350270d21743684f00010cf78a83ea711a1ad913a2ec402e02dc0fca683d2da1bc5e0202cc0bc608362ca27c392e43d001cb5ad23da354b48fb2c6140030321680484802300a668018ed3d63085994b,
0xb3e0002c007080128600a61603d4880b13455c05ad691691f658c280b4024240118b329623c1b88d0662c4270003de03840094300530b0b4407e5b43796f1765981789c5b25944f8805c05ad691e800e5a47d9630a07b46a8b40242401180606400c769eb1842cca588f06e014cd0ce4985818b9c61f2534c690e4a8724c7181,
0x88c150714b1b47076294ad8a70bc3380e08e04634c380910a0589a2a211c47ac148d11ac0118b161688534c69810922482113e49a254c397e65e25c3ca112a8234198b109c3a49880f68255c618e4032384528e333e1a8138690ba1b427881030711a18000867bc541f536ed19751a7592274959ec00e7a49096b5a45780b169,
0x9b314c1a42e86d09e844aa08d0662c4270e114a000219ef1507d5a48e13501004d2cd356bac3983634eb246002013a4ac5e83d2d6b48f6007298d14b4b3e3d2485108e23d60a4af016008c584683316213840818000840f780e38a2505f1802c4581a401c1a23586795b008c585203b2c20dc5385e11c08c6987012214000210,
0x89d2567b0039e9242884711eb0525780b00462c5841b88e5c22040c000420230391c52c45a0b50bc69610c3298f0c65acfb030190cd4fc9b319a680000663e81cda50360e4b90600202d6b485e83d2d2cf8a63443d6308478372c0d20b1b47302bbc5f93a12a1b8da01036ed1840818388d0c07b412ae30c720191c667c35027,
0x9e9242884711eb05288c9c1512c45780b00462c2101296106e20d6e08e5c0605a60950dc6d0081b71b47e0181f71cc1c0491b307c5341e86f3ce2f1a586d09e844aa08d0663845287369419c87081030000219ef3e8714b11682d4d34a30e2032551298e51863996c1565de000360e036a605a6138108095112d3106b38d3ac9,
0x9f91b4304879b60206cd288003e81c8a60963682f9a83162c2308028293d4cf8b434e2c6d1d0895411a0cc5884e3ead24000433de2a0e2b4f186559a08e403238c90016054064b98b40242cc6b8153365981780e5a4594fb96a69a1b4278b109c384528000867bcfa1c52c45a1a72c934cb784e92b0466c0f600743c0a0a701d,
0xa4e3525545f350044160dab4c12e31410a7a300044be82229a1903684f0e6d283390e00010cf90e03e8710671e82fc090b51a6102d482c0251640849815003a0992714f0f42f9a802334c6d5a609718a8801418002287c4717d0445343208004a20d610000d8380fa072008438420ce2fc889a88920e2398379e73ec0c05e020,
0x8e114a000361ef2d003daa318302d30da35012e620a801d17e938a78f529a0f41389b1040945e2c1102d48d398b2d67184c03813a15c12939444d44bfa4d3d248467a8627e95042acc2bc05887b172c23084d86500a0a43684f422550468331c229439b4a3ead243390e38ad3c000433e47bc541623d6d4d688bd1366a820026,
0xb55422550468330e6d28fab490ce438e2b4f2d6b4807b540da13cb4b3e162138000433de2a0b11ea100d596e181698254371b46a025cc415003a2fd2714d07a09c4d8bc67e53c7a8e114a03daa16967c2c4270000d87bcfa0722c47a8400836aa30cab3411c80647192002c0a80c973168048598d72cc0bcb29b402a66c5884e,
0x8a82c4d658b96106e4392a08e5c84f92689530e5f808800420230391c42c45a0b517c300d612a10f62e4f92696106e5f80888e5c8605a60950dc844aa08d066384528736947d5a486721c715a796b5a403daa06d09e000219ef150588b417c36ad5c0e94d07a53cba0bc5c22517208f06e5818b90e5986046c1512c421012883,
0x9c569e1cda51f569219c8706d09e844aa08d066384528000867c8f78a86b415c4e2c94440a0d3040442698d4955356b441105804a2c85e89b0424c0a801d04c938a787a17cd404b8c5300d60dab5743e238be82229a190403562d6b4807b542d2cf8f5b530da13d0895411a0cc5884e0e6d28fab490ce438e2b4f00010cf91ef,
0x8230a0cc8489850aa2285435a11a0cd0895400010cf91ef6b6c60c0b4c368d404b98817e938a801d29a0f41389b29e3d45e2c110409440b5234e62cb59c61300e04d8653d401cf48d40040c84e85704a4e4038f4444d44028d62fe9346801c27e95042acc19e56c87b171480ecb083714e178470233da0ac69870122140b1359,
0xb412ae30cb69ad1c80644d35c1ce4bc709270d009c35b5d0ce4383684f3da0ac0aabc16a0c4000433dc388391631627d0da35e2f23a81315657a39c8a9b20206dc6d1f80607dcc48e92622d4189ed056000361ee1c41c8b19f43681adae8c32acbc0720191ce4bc709270001b0f70e23d82c40a09a0d2d7028a0f34a8342f88e,
0x94c2700b89a84a2aa19c9b9111cc0980e3311d65e4728c303e500ab2f41d25a45f93a12a1b8698b62164c87f3362065045a8313da0ac0006c3dc388548800e458cdab5f1362f1688264d00852b9aa08069d648620862745d86531e4dcd096e07e7d8180e804c5ad691f91b43ac2e0970f26a4709695cc6d8080de5e66cd5e80f,
0xb5e36ad7c0aabc160048f682b16a0c43684f00010cf70b21c42a4400722c6d84bf8920845f0088952e85fcb414e03a2e19a1811b0544b10bb2f02117b93805c55433937222071988e518607ca00d316c42c990fe66c40ca08001522005a1ec17c258a61342aed806c1800222117b97f2d05f4bf94d31a2e19a0920842ecbc097,
0x83d04e26c5e2c52d6b487585c12e1e4b4ae636c0406f2f3366af40aabc36abd007b410001b0f708e1c4200391623d85585a3621d22e99a1805e42e4740952e24d8171391f80799881d0ce5501a8de5e655db01531ca4d42514d07a398130bc0403ac2e0c121e25c3c8bf3623a4989b60201c04906a04e6cc5306f4481a42e9f4,
0x81e6620743395406a54c72935094398130e92621a8138690ba7d0181f91b43ac2e1f71cc6d8080701246cc1f06f3ce2f16296b5a45a47d8b46c403da09b55e8000361ee11c388400722c47b0ab3631d22e99a1805c82e4740952e24d8171391f80799881d0ce5501a9531ca4d4250e604c3a49886a04e1a42e9f46a02fd2714d,
0x819038cc4728c303e5000006c3dc389060800e4588abb670225f4bf9811b02482108404a254ba0831ea25ca617f2d02e19a0bb2f00004013929ed99581a75f20945915003a000f720c1005887215417c530a73650607e46d1f54486d80806e1246d49d071362000391b23ec2fdb20e9174cd0c02e41723a04a97126c0b89c8fc,
0x8270d2174fa3501d61704b87936c0405fa4e3660f8a683d04e26c5e2e12d6b48b49cf3d8d8c07b4136abd0abb672c6d843684f41a17c283320aa228000433dc238590e2152200393680206dc879b50dc300100940842f41e89331a531b294f6cc2fdb20972984e0171f73126cc8a9350941a8138e64c81a4939550ce4dc888e0,
0x8df2d05a8a636c5d4605760950dc00040138298270d322036adad701815d8254371b40206dc2e0ea04c39c2513405c4ddb480011c200d90e82705a0b514c2c4da8748ba668601700b91d0254b880011c200b416a2985889bb691d22e99a1805c82e4740952e24d8171391f80799881d0ce5501a9531ca4d4250e604c3a49886a,
0x9695cc378430db2ee8199e00f68282cbb1572804e47e01e662374c181d0ce38c4b8000d87b8f88801806c8741556da3a45d334300ba85c8e812a5c49b02e26a128730261d6170db01036adad108f31340e0d3ac91322784e8bb3d001cb703f3d6448b686f2cc980580123da0ac5a8312c4da84787216624c001f11006c874138,
0x89d4400546095606a6a8200e04a654c729a92aa398130220b069d7a8eb0b8094b19b60200a8429b527453c3d02921a2f8100bd07a084ae8d316c8342f8506641544510b2643f99b103282000361ee152200601b204c3a0aa14d6dc0b89a84a26e5c4730261281087585c12e1e4db01036a4e85f02017a0f44998d298db0b5ad2,
0x9ee1643887315613458db82b6446ad44d86500a0a4f50073d2accf682b16a0c4b12b034ebd4128b22a0074a7b662700b89b911038cc4728c303e500ab0352a63949a84a1a62d90685f0a0cc82a88a2164c87f336206504001ee1522001315429839db7ab6446ad44d86500a0a4f50073da0acf4b0a2c4ac009af81ca30c6f923,
0x8000867b8f88a9100dd45d89c6d65b955a211e60004014c2706d44d9a66e8dc4f69cf16a3ecb43722c6dc09c9fc01ed04ab9791d40980006c3dc238590e21006c87414c1cc269b9b6a2d6b480008e1006c87414c270038b11686e4bc00aabc1600480006c3dc2c8710e62ac268f60b46e2bc00aabc160048f682b16a0c40006c,
0x81f3d61944e8574440a1108f343e2380006c3e47b86908d1025584d9806ecbcc0aabc1beb985a8fb2d0b48b503f2de7750233b402778d33742da6b44d37336804007b4136e170ab9792727f0750261cedbca6b6e2aadb4749310d409c138ac3662983485d334ce0fa34a33e2b4608360e4da03390e0da13c4787216624c71897,
0xb7a5e60555e0df5cc2d47d8000d87b8711562d2de5a50725a27d4530bd07c6c9bb9aa08069d7a86721c000218e0350090c082004cde0181f50ba7dcc786804e1902186b26218d340e865e7e46d1b602019c871b56981b42797f49a4fc24800086380c0826364ddd788155782c0091ed0562d4189625b223c390b312638c4b9f0,
0x96e07e7ac8916d0de2cc4995f3042301189130a23c3914d0c8201ba96b5a45a5bc80f68255c618e403238c4b9f003e7bdad86d09e000219f2152398701676f65688e33704cde09095904a62810a62354100c03763523843684f1a62d84602312261447872100dd4ab8c31c8064718973e007cf7b5b00010cf90a91cc380d309b,
0x9422c60c4b0265168048f489f162604b202f2cedecb5ad22d2de407b412ae30c720190da13c598931c625c460231226144787229a190e2818100dd4f801f3ded6c000433e42a4730e06f8cdc8e95a24256413378354100d495504416012b0e0429889f8491a2508018ed10ab7cc02d92c0058672a82c6dc04db7a34eb244e8bb,
0x84f16624c718971a62d8af98211808c4898511e1c8be82238a060403753e007cf7b5b00010cf90a91ccdf9681f806058dae8736947d4531b20207dcc48000cc1b0f70e20d66d80b80e368df59b91d2b4484ac8266f06a8201a92aa0882c0214c4095870855be6016c9a75924fd6409d25601c6a8031da7b0038ce5507ac610d1,
0x9ed1aa7ac610065905800b1c50304f92697e0225f41100011c578409682d4600b137f0de5b01f96605e5bc5d96513e2716c9e800e7ac611ed1aa5800b00659058db813e49a26dbb17e022605761b46fa5ad691696f203da08166286dc2e1572804e47e0ea04c079988e935c0743386a04e5513206924e054608e06f819c8706d,
0xb32206504698b61226142a88a0da13c4787216624c718973e007cf7b5b00010cf90a9702bc40aabc160048f682b16a0c4b137f3023a45d3341723a09b02e2723f00f3312d6b480e8672d2de4aa03501ed044787216624c718973e007caf9820001b0f91ee1a4234409342a4559c006f2d80fcb302f2de2ecb289f138b64f4007,
0x82715800c7699a670094590ce03867c5695003a344388726c853c3d10c0b62f98810f4b44fc248851b06000897f2d02e19a0bb2f004d7c13805c054609550ce4dc888e0032071988e518637c9181f280559c01f73121a8139b322a54c729350941a4978e66fc87c471c50305f41114d0c8201ba90b2648342f8fe66c23011850,
0x8d0004200a70737080805f90d17a0f414085298c381596310a3609f8491820d8138ac334ce0cf8ad000604680020e6095c18ac334ce0132f533e2b4d32ab0e4d904d2fe04ac385f304444c14a686410a3609f8492debe8b29810007b8721540246c8fb1813d82c5060d0004205c102b3d8c24b12a63d2c284e85734ebd511305,
0x90f36a1b8600201281085e83d126634a631017ed9039b8429ed9840b820063b46701c1a2670b7afa14c0ecb298141a788529b5160048460233da0ac6987016a0c44885012e530428d827e124001ee11c2c8540e41c2550091b23ec4e4c096370abf9112b6136aacd3af504ae0c138ac334ce0cf8ad27e124001813d82c50616e,
0x95e02c018191612840146b0d071000d8694d70c25ca60003dc2c8721540246c89c88427c5885f38960a88c2b88070e271851e854c69d7c82561c00d868003dc2c8721540244e44213e2c42f8a60d0710ab4a7b660007b8590e42a84e4b102434c201c381036e43cda86e1800804a04217a0f44998d0006c84b0be29ae18081b7,
0xaf504a58c1508504e2b0cd33833e2b439364052434a7b660007b8470b21c8550d91f62722005fb8b2843418296002c88c2b95f24200c6a08070e271851e854c69d7a8252c60a8428271586699c19f15a1c9b202921a2f9c496370a4fc248851b0000f708e1642a0720e12a8048d91f6272605c5065134a90f50073d2484f68d5,
0x8251645400e94d70c2fdc594f6cc2041117c022605c517f2d02e19a0bb2f025ca613805c7dcc49b322a4d42506a04e04d7c0e64c81a493815182554339372223800c81c662394618df24607ca00000d87b8470b21c42a0abb8c56c88d5a89b0ca0141490b5ec7a8038a536a7a55988c0467b4158d30e02d4188910a0589c39a7,
0x9b70b83a8130000d87c8f71563644e0740e62c6e3c081b71b46d57a1f80601cda50000cc1b0f70e22ac6c8fb1f471c0c0fa85d3f23683402736c0403593136a940740261ce394a90352aa19c9b911038cc4759fc12e5300f8fc0001b0ab1b23ec4e5c6af614a6d4852f711808cf682b1a61c05a831122140b138734ebe442962,
0x9c50305f4110806e458dc794d07a2f0100c106c605760725e82fc9d1b40206dc2e0ea04c23c3916b5a45a5bc80f68238c4b9f003e000361f23dc558d91381d0399c836c1bcbcc40b7602aaf046023134dc06987016a0c44885011e1c8598932d6b48b4b7901ed04c0aec29a0f45e0201820d8392f41c625cf801f17e4e8da010,
0x97103a444aa03526c0b8a98e526a128733901d24c4350270d2174fa38e272e344787216624cb5ad22d2de407b411c625cf801f000198361f23dc558d91f672495087ae327c9346788f2fc044af37f38a060be822100db4608360e4b90478720001b0f71f12d05a8d90e82aa250c016272295087ae327c9346788f2fc044af37f,
0x90e2d6b48b4b7901ed04abb8c152e045989311e1c8718973e007cf7b5b0da13c000433e46c9ca012162d785a83136a45039b4a3ea5ec310430ca63c3390e00010cf70b21c47dcb1b9306c1c9790c06da205c00b0024230119ed05634c380b506224428162722378430db2ee8199e1811d282cbb0ba668079988dd3062e474095,
0x9db1101380407f28e13592a1c0180ec511970b412c1e0ed0f6864260c50ec4c45e1910b27644c00035e3546c0402923c90d3950ae27164a220506982022134c6a4aa8220b00945915003a87c4714d0c82017096372653c3d1ab5a22f8100bd136084980264d01cda51f91b4304879f52f66d8080620866d48a06531e7d9c9067,
0x8c200a0a4fb0303d401cfcac63d2af8f6acb38a060be822100b84b1aba0e6d28fa8a61ce4545e83e364e50b5ad22d2de407b412aee3054b811c625c5989311e1c8f801f3ded6cf990c324078c78b80f40903e8811dc029089541e22f43684f0ce4382100607e1546101318e3fccc01b32a42c9702c2663181e00507220ceb017,
0x82b1a61c05a8311221406d9772c4e450333c3023a505976174cd00f3311ba60c5c8e812a5c40e9112a80d49b02e2a63949a84a16624c478721cce40f801f2d6b48b4b7901ed04001ee3645587106c1d04e0f9396592699a909d0ae0949ca226a25fd2693f0922146c0e124e43d8b9806b033c4786804e2353295e02c1acc4961,
0xa4d4440a0bf01143e238e28182fa0880018000488040b9a05c4dc741353642e19a0920842ec7489718a0009c094302e64130eb0b839c251b60204d0171b50dc4dcb88003643a09c095730040da93a36e1e45f02012c1085e83d126634a62ea0006c84e1a644030040180128e5c1b0725e4301b68817002c00908c046378431ed,
0x89573069d6489d1765b81f96d0de5993015f1f02c0090b312c0598a0de5e60555e0b52007c9cb13971a5ad691f73123a4989696f203da086a04e000f70683645587106c7380d8603970e4bc840b9a4423cc4d038132278018d43d001cf59122cc980001ee3643886f8b11386984a1803d8e6ccd1c61f2010191c931c01c7a13e,
0xaca11cb6cb182b00e354f639b1600485a9003e407cf8b6c302e644ab982d6b4807925154ccc579242d2b98001ee364388741381be2c8401a6138214a639e10a0a48682b2c62f8100240b02f41e8212ba0006002204c535ce81036a4e8db87917c0804b04217a0f44998d1820d8a63720e4b9040b7f11eb28b182b3d8e6cc0b99,
0xae111eb28001ee2d02c8b50801781c8b13a173c69d6489d1765b81f96d0de599420b5200210129f203e20d6e1f16d854c7f181732255cc1391f82cc4b016054064a696b5a403c928aa6662bc921695cc379318151823800c8003dc6c8710e41d007c4014c740040da93a36e1e45f02012c1085e83d126634001b2128300a6b9f,
0x816054064a696b5a403c928aa6662bc921695cc379318151823800c8003dc6c8710e403e250408b4746bb4f682b16a0c4b13a1368040db90f0e60d86039f17a0f4a63a012ae609c8fc1d26b85989602c0a80c94d2d6b4807925154ccc579242d2b986f26303ccc40e8672a80d4a98fe02a304700190007b8d91561c4390403a2,
0x831168e8c8725427c934bf01138a060be822100e88b5ad201e49459896154ccc0b02a302e64b4ae615e4900c94d12ae606f2632723f00f3311d26b80e8672a80d4a98fe02a304700191ca6183639c0001a0d91ee2ac389d237f11eb28b182b3d8e6cd3ac913a2ecb703f2be3e0b686f160048b32842a63f8c0b992723f059896,
0x881164048b10d027c699d3857444c144e30a006350f42a634ebd4138ac334ce0cf8ad0e4e94128b22a0074a787a17ce249f84910a360c00112fe5a05c3341765e0a68642fa088001ee0c46c8aa0e41022c8091621a04e5d3101198cd4330431924d03298f0dc248fb3640e26c4000623642fc393a511e579bf8ce5c623d65163,
0x90c0b62156610f4b4534321c5030000f70624186c8aa0e41022c4090d23d84289f3a967067c5699b1581c9d28265ea2f97c9a674e4fc248251646000895003a5fcc394f2e8250210933644d01713974c344a116002c5343217d044000f70623645507213612c2045915e024589d4057444c144e30a006350f42a60007b8aa0e4,
0xaf63da0ac698702c4ea0099490300a8af8f802a50c5801227e124c00112feea8be8220007b83120c364058aa0e41682909b0961022c9d582e2725e09a9b2174cd0490421725a04a9870004d84b17f754c28d3af53d001c4e85704e2b0f5829444c14cd33804a2c8023000063b4cf8ad2a00746701c0e4e94a787a1a21c45f304,
0x9671ae2c9d593f09260008a1f11c7140c17d0445343217f754000f70624186c80b1541c82d05213612c205d787121816c6801c216bd86994800cc4867b0021e968001ee418290e213e166011d70ad0e4e94cf33817c080cd8ac17a26c0006236430013bad67067c5699b1581c9d28265ea2f97c8000c46c8a602434eeb1d490b,
0x82810a5445902b2c6000d909604c53812bb25ea6995982576000c6a1e800e7ac148d11ac53c7a88204a2146c000364550720b412c0984013e3d860402bb170c2fd2714c61c1cdc18851b0000d909604c4f8c08d0004095d83ac34caac129392de5c0b402f1340e04e8572ca27c4c89e4440a0f4007442388f5829008eb8f6b11,
0xab6446ad44d86500a0a485af63d401c698703d2accb12b034ebd412bb229e5d04a0421265fcbe011302eccf6b110007b9061b22a83905a0a412c5f8130801664f9da2ae3d2acc4d2b634ebd412bb24463d0e49a700cc4802bb129e3d44102510a360f6b110007b9061b22a83905a0a412c098400b327c605d9b8617e434a601d,
0x8684186c8ab3b83644d0170920844e5b30952e80009b09610053ddbafe3da0ad112b62c4ab44daab0007b9061541c82009f0b21625b8d302429ced95b22356a26c328050527a8039ed05634c381e9566589581a75ea095d914f2e82502110b43a24cbf9be6725f0089c3438604248003dc830d91541c82d04b17e04c2009fbb5,
0x9a7182ee9d287306c2f9c30c075a531d60265ea000311b212c69c123b95ea699db02576453ddb96f5f404ca4818054594c08152862c0090b37684fdda88175e09dd697f754304878970f26d8081b52d24dcd08a55683a0130b5200244880e71ca3acdb0e530c7c80f95206a1b0139f112e554a306b33e05c900e2748000f7062,
0x8624186c8721362a8258d3bbb568291d70912202c9c49f203e58d819f112e7b4958e20322701c0136263858809b1e60147113f0922146c22005060008a1f11c7140c13805c5f4bf88076e4d4250920845380e8e64a02543714d70c6d0080bf74a6dc8787306c5fdd509931654459223272091dc8003dc189061b21c84d8aa096,
0x962560000f715434c830120e429c201de2b4148eb848910164e24f901f2c6c0cf88973da4ac710191380e009b131c2c404d8f300a3889f84910a3609c02e4400a0c001126a6c90f88e38a060be822124108a6b9d100edc4a97417e4341199929cec81408504eeb460bba4464e4123b905671c9033723a7204c98b2feea8001ee,
0x8b3126054cd9f003e039529f320058c188003dc188d90de1c84d8aa09634c2045abbe75242d7b1ed05634c3816275004d7c15f1f00555e0b002438c900b312c059d793f0926000897d0445fdd50003dc189061b21bc3909b15412c204520b477aad911ab5136194028293d401c85af63d2acc52ab43da0ac6987016a0c448850,
0xbc274a1cc1b0be70c301d694c03a099d9151164091de14f76e205e01a7776000f70624186c86f0e426c5504b3c177e2d5df1a7776000f70624186c86f0e426c5504b081780ea009af82be3e00aabc1600487189716624cf801f3e6440b1850120ad0523bd000189061b21bc3909b15412c7b8408b477e484af3a83d0a9809af8,
0x99317c664b007e0484c81607b23c4bc969221500e0029273460f4351e60423d8001e52363d42207d2de869ca9e31663cc5003b14465c2d0c50ec494209311786442c80035e3546c04029227de18261d25a47384a3680409a02e36e1e49c94c12cf04aa86726e4440e3311d65e4728c31be48c0f9402acee0000620d0830f71b2,
0x9311c667c5e83e1ce454fa8a60007b8d986c0e423835bc63ec189e120d3ea1a4ee03e00c10de20001aa100921903cc7b8d93c5018874a3a1b4f81f81207b1706380f07d10264c860ee0147c9ca0f117a3b43da190980006a924320798d9043788f08d9ad741a7d4349dc0c67d81f00608638c630133de210618f731c078ca01b,
0xb5213a15c12939444d44bfa4d27e95042acc21ec5c6788f11a994af0162c2308028293d401cf6acb3d2af8b5ad23e64ccb4b7901ed04720191ce455089541c249c340270d6f1839b4a0ce438fa8a60da13ce28180007b8d984311c558409621c4f1d631ed5962017096b5a45a5bc96357403da09572f27e0180ea04c7dcc48e9,
0xb813e6430c901e31e2e03d3c80fa2047700a1e22f42100607eb5cd93c51da1ed0c84c00035420124320798f73cb718559e486d09e000f71b30862a0590e211cf296916a742205e39696f258d5d00f6822f41f06d09e1cda506721c7d4530003dc6cc218b21c4238ab3c9018874a3a1b4f81f812000430490f307c0f4f21649a6,
0xa1c0184885421b2364949b1e4042864260001aa100931923c4799e68441e80010d3951e63641c00507a3189902c25e42cca01b3323fc630131861541f006086d6cf990c324078c78843dcf2cf38cb1ee4d45100113ef0cc88592622f09284118a1d81d8a232e168001af1403546c040292f303908e79438c4b8b31267c00f8a9,
0x89e0028745b8a3196799e69e31626801a1a3118160018570c44a00a1db154694459931924b4309272a45280114979851c5c8080344ac8e80b0fc104331fc01a748079fb1607444821201c85c788d91560348b83b14412c1e21909816c229d50da7fc2380035e2806aa294281e5e70843dcf2cc701e3225943e0240fe51c3d91e,
0x8bc24a10462876290008a58aa3b405cec8eb3ae20c9792d28e47026008070014d003409e1501e86a3462307b0000b000c7a8440fa5bc798a00ae2d50d00c13c0050e8b734a54c939a314632c1d8a232e1682583c1da1ed0c84c0006bc500d50b479de78173b23aceb8830980201c00509e1501e86a1ec0007a8441e62810d00c,
0x9fc01a164461fb20e6881a0085006944592d0c216c229ff08e27c599a1162000252290f078d0e14b7a2020268eb09e510ec0171f80b4eb8c41f23f40004a1f4768a3bd07846cd6ba0d3ea1a4ee0633ec0f8030431c67bc420410a63180998e03c3b8050c31ee64c5f0f120c6500d87e048664b007b23c4c8161221506442c931,
0x80a080648a5bd40284a43112b23a158019fc01a164461fb20e6881a0080346944592d0c20341c94a004525e91477a076ca783c00a0e46c8f20003dc9a8a20026845889f166788109e52363d42200b1d83ec950000742802505a3fc7983b992436f4c5c18e03c1e93e1910b2494208003cc6490d9497a4050948622564742b003,
0x9161464d4000a04307987bbd664a3cc6c84c0100e00284f1100f4a79da7a05180114b7a8525e60d91528700621b7a60ec5104b078864261ff08e79de785b08a02c760fb254000d78a01aa8a43b840324f54310560064a00a0591184ac8e9a20687f0069a11627ec839e279a0200d1a51164b4309272a40341c8001aa168ff1e6,
0x9927aa105ec0fb2541d80a9970b41d4651d50da76dec8f77ac79de785b08a8642604b0780ec5100035e2806aa290f0f68000f51423cc6c84c0100e00284f1100f4a78000741287b1db7b2240e800f4249cce98661de14c000d53a81e020bd86b6108031ee7960006a9e63e4490c803e080f5c109e523678c59a1a01827800a1d,
0x9b21d44d840222134099eeab634ebd412bb229ed984b94c0006c8402221340989cbdc03a535c314f6cc25ca613805c4d4250e604c3a4b49b40206dc8795133c000d90ea26c2005f0c17b642c9702c32806c998c63323fc1e00518c04c1c883186154eb01707cf5cec898322164988bc24a10462876290008a3bd03e6430a58c9,
0x8792725304b3aa2fc044c084927c968e28182fa088403de21c16c868711a00706788f0006c8750621a4428af9367bee945f3db0e60d8603ad04cf744daae446ad4f492100a358e49d021c16c868711a00706788f0006c8750621a4428af936100f795b1a75ea095d914f76e25c3c9b60206d4b48e804c39c2513405c4e5ee000,
0x9377c0000d90e41d45506910a1687b04b026100f88c216805e0498516513e2742b9e800e889829eb0523446b00460000c7693f092339351800227140c17d0445fdd50970f26d8080000826c8fc13614c7b0b302636869840be106a54c729572803981301e6623a4d081d2220007515426ef80130e92d239c251b40204d0171b7,
0x9b6000104f79b20da189f207a17cc0ca73b24464e49f84910a360123b9300044d33e12fa088a6864100f8813bad2feea86090f12e1e4db01026ef810685f216bd8698b61500ec5297c0a0cc82a951420c645a8313da0ac00041364390751f82a8188531632cc6d1f1bdd446ad44d86500a0a4f50073d2accd3af504aec8a7bb7,
0x90f4b44fc248851b07140c180022201b017d2fe535c30920845fdd50972985581a93805c54c72935094398130e92d22fc9d0950dc6d1f19671ae2c8091ed0562d41896202c57def90b5ec34c5b0a80765841b8a70bc8342f8a52f823811850664245048552a28418c88d0662c4271f93224ddf015528c3880c8e530c384528eb,
0x85700e3d04c98b4440a0d3040442698d4955044160128b22a00750f88e29a19046833162138001ef02c080d50a829c205f301c1a23586795b0080c85203b0063505385e3d001c470233da0ac698701221400008c150018f51637ca610b402f024c28b289f3d001cf5829008c006701c34eeb06887113a15c1293921816d11303,
0x8b109c000f78161781c9080802c47a9f49731680480c02a16635c0a99b2cc0bc072d22ca7dc000b002c5a0b5be80242d4b98b31ae0601516605e594da0153365a59f00e67e7ac3288204a26960885270000580161781c840162446f9cb98180542d0090153362cc6b80e5a45981796967c58df29653ee7ac3296a5922681c09d,
0x9f52f6774290c92d6189f20172403880c9f9322394c320f0f0234198e114a000209ef3641b5f5ac210409467a8610ab30e2b1621ec5cb08c200a0a4f53e9446f9c46833162138001ef02c2f039210100589f52c934cb4c4e92b44276cf6007104094f492110ab30af01621ec5cb083738ad2c472e12d6fa0b4b3e11a0cd11be7,
0x89b1040945e2c110a4e000041364269118ce38818c390807d8194f53e5134b04038f4444b08028d61040946801c10ab306795b21ec5c5203b2c20dc5385e11c08ce2b471a61c0488502c4fa840be629e1e85488a17c0802a33218243c2885f36c04106051356b44da91442212c399a017a26c109303ec0c0f033a198cd413268,
0x85000a0a44d865000104461b21cc7d0b19eb446fb8201a92aa6ad688220b02f44d8214e00993897d044201f607369419ca80626327819d2112a2774a28546648315a0512f80949c9a73162601c09d0ae000209b23e82404789a446338e21e814afb4370940846d00809731024cbf9b71b45400e97c4e27e13414f1ea5341e827,
0x8620864399806719055cbc9f80603a8131f72283a4b48e725e7d42e8000c8230349603d6710dabef75a099378c133c7e46415003a1982194f36018c290220b07719d0214e07842597d0445343221062e2015a90e0b642d7b0a57da434388d00387a46a1c52b033c768020640949c8071e8194448d30e029c2f16106e23811891,
0x80505226c328000c87bcd906c0d2580f5a222a8200e23f167066c5619f15a099378726a233d8010f4b44fc248851b06000897f7544ddf01f91b43ac2e0970f26d8081b57de7140c17d0441944488d066384528e725e7d42e86804e1b5f586b1b629c2f16106e014148000827bcd908f3d6888aa0817e0ce8f084b3ba14908317,
0x9343ec0c0643353f2320669010cc10c318523b8ce8f084b420c58e23f1102fc03288911a0ccfa85d0d009c36beb0d636cb083700a0a44d865000104f79b211e7ad111547e4d4467a8610ab3087b1742212cf033a0e62b4ee85233cce0313ad3362b0133dd2feea89bbe01d61706090f12e1e4db01036afbc468331c2294fa85d,
0x88941e1e05884e0007a8e28413e8230b00e03de1b0dabf40a47719d062086784258671908418b1f8060711f79f72286d0081b70b83a8130e935c551f92237dc0141486511239c979f50ba1a01386d7d61ac6d96106e238118910a0234198000827bcd91633d6fcdee9377c009dd68eb0b83041b1b60201c8491b52281c47306f,
0x8c92d61898ca112a2151990512f82901d8a916c3480e0d11ac010190071aa7b0039e924233c4796b5a403daa15e02c5a59f0032b029c2f16106e2c42706d7d6000f51c53641044608f3de7e0b13f56a8039a416967c58da38a9114151990510be83028a110967819d1dd0a4188218671907e0181816987dc8a0bf27425437065,
0xb3a3c212d083f62de5c0b402f2ca27c4c89e2ce35cf4007164048f682b16a0c4b13f529eedc9b9a11d0098fc8da1d61706090f12e1e4db01036afd036beb1621384081841e1e0b08371c249c7392f0007a8e29b20827d04608f0d27bdfbb320aa2282885f150d1d060510007150708c2c6841fb34b0e66805e89b198cd413268,
0x9b2082230479ee7f2f8813bad1d61704b8791820d8db0100e4248aa94636a450388e60de4d0710193ec0c0643353ea174709273f2320669010d0f08330430c61490685f3b8ce8283323c212c2a951420fd8f682b1a61c0408182166bc3288941e1e0001c5364104461ee168390b1bf8556269561a7772095d902775a18c291dc,
0x86d3227e13414d07a09c4d8bc6961cda51f52f619ca80626327819d2112a2774a28546648315a0512f82901d8a916c3480e2211c43446b00406403cda0071aa5901796b7d07b00396967c7a4908cf11e2c47c1671ae05c4b15e02c2c9651637f0394998b5200244881f203e00cac0810301ac6d8a70bc5841b9f10e4000f51c5,
0x9ef7f85d04a2e429c074c08d82a2588a683d1080945e34b106d54399a0198cd4b5ad21925ac07b540c4c64b4b3e422824b185012008c47bfa1020605884e3ea174340270dafac358db000714d90411187bcf53fb7ee7d42e86804e1b5f59ee7f21ac6d8003d4714d904111823dfd345302d304a86e1c249cda0100d009cdb8da,
0x88e62a784258552a27b46a8d32908418b0060645846100505200cac08103042cd780038a6c83208c3dc7d0f5bfd2287d8181b40207e4641b70b8198218ea04c18c290e935c7719d1547e42398a9e109688c7a0d32908418b006064584610050527a9fd9f50ba39c9786804e1b5f58032b042cd78651121ac6d80038a6c82088c,
0xa7225a1846386018a464e986632e1691393c000104c821635e874a5bff03c64c6498f1705280107a0485242087d344000c807e28c495ff3e204eeb47585c12e1e46083636c0403909236a450388e60de4d0aa9463ec0c0643351c4064709273f2320669011ca4cc5a9000d0f08330433e407c3185241a17cf88723b8ce828332,
0x8391060f4631d602e4ca001d91300ec510003a41d10b1af3b4526008473fcc99140094280391295c426240e800f3aa378cc01b32a42c9702c2622f00587d32e1691393c0007483a21635e4c8a4c000284ac79129174160019fa01a7fc2385b08a7f469228012850072252b884c481d001e7546f1980366547b85711a308099a0,
0x9b52281c47306f2683880c9f60603219a9f50ba384939f919033480868784198218630a47719d1e109639499a100a27c80fa0d3c47bc1988c80419444a0f0f02040c0000827c0e29b2806514ee33a418f08f084b0d21743197b420c58fa3fd00a0a4f53fa2c20dc47023122440f901f3deff032889000104f81c536423201005,
0x82a10a09c5614f0f40a48699a6702f81019f15a3041b0721241c47306f2687d8180c866a7e4640cd202198218630a47719d1e109639499a100a27c80fa0d3c47bc198651121ac6da0f0f02040c0bd07c39c8a9f514c6ca018000827c0e288d808ef012bb234eeeca7bb726ef8013bad1d61704b8791820d8db0100e4248aa946,
0xa0d80eef0d3af504a58c1508504e2b0a787a052434cd33817c080cf8ad1820d8390920de4d06433519a404330430c6148ee33a3c212d080510ca22507878000104400bc3dc390aa0704190181386d36c1a4938ea04c3800c8e935c38ca30000d43987215580a09c369b60d249c750261c0064749ae1c6518aa3bc34ebd412963,
0x8523f00c0ee33a3ee398f084b0e10190805141b01caac0511c08c72933122440f901f0ca224358db41e1e04081811b0105e83e1ce454fa8a636500c000413e0714f74087d05a9a596967c2c47c01712c7ac1495e02c2c9650736940118b16368e19ca82112a22a4451e0674151991dd28a1442f96106e000e288c1787d0f708f,
0xc0c3127d81806a80a7d4530e722a551de1b27443949995724638c901f203e3797c0160547bc270152862c0090b50625880b1f10e45841b8192920010615e100538121a60262c8fc08f816ad911ab5136194028290003488508029c090d31eb8140706788f1a2358af0160080c8b182b00e354001601a4008f6c0908619c64063,
0x88b81a224e100035e72cdec0f3a85e8678481de5e4eb0473f05686802e19c57501831378000160442b05d88dc0e32a458781b827646cf81bd3f4420828481de41d0a91935611cfc1842524159382e19c61d0083139a6ece602d65a114f698341e000d79cb1170341207d2de1fc8321a0183c0052190983b43d8001dc1e90e0d5,
0x800082640a59af42d044dd97819e1187797b388124e995c1a00c06715b37a0bcd59181e045cca9b82766f60791b81c5dcea88613822e069593d8114f68893846ece602d65a000d79cb820410b9a042e27fcad0d028037cae9c428a820bd0cf060338bc9bb05e7e0230ef2ea7e4249fa28665c16b2d08a7b4ac9ec2ee7544309c,
0xa7b1ee4d4510011e61a42500809e9f8f28dc3440d0d088d13e2d42b0030b23c8950142522e826a7d3f40346ac0c3fa3483b87c43affd0a00e1de14c7e87525a184d288b0f62e0c701e326325098900b6114ff8474500251295c3a003cea8de33006ccb85a32a3dc6101318e180629193a61991393c1422fce6080397040e7b2c,
0x8eb3c6f4426008097048278cc43a51c6c0040fc090f291b1ea1106b9280fa5bced8aa0b6114ff84700052c3d03a4522803c0d443704c5d1fa01a4a00a1fd0fc4ac7900a034160018091a615c5a8745422780084d2f428c9a8fa05a3d8000f92143cc3480d0723f43a92d0c2000a585a3fc2807a0d90970482221a0183d000219,
0x8c70c03148c87b1706380f193192000209902966be0b27b3ca3707b9353440d0510013422344f8b5000690502190af054069fd0fc7ec5d00a0344a00a0091a64ac7907402a160018770e615c468d6008681390d91520341c92d0c2000c814b0b47f83c0d443b050000f70d43cc5003c00a2780083910628c659d602e798109d9,
0x86a3ac05c7b0003b23ac7a8a1098a846c0041ae1cc3b0150ea34c0401a0161f8fe00d3f62e8940142563c82c0030af0547991a4300310ec1443704c6abd80f23c50b4111422fce6080397040ff8470b61151400944a570e800f3aa378cc01b39ecb11393c32e1681d8a23a6198068391fa1d49686134a22ced8aa32a3dc61013,
0x9ad0590648290533041cf79822525e0679093b061d0097b3865106f88a13850cca0893800b86703182e615050873c6504fd80039a6b4161768307a8ba10430c4a4b89e4306660ac0d0208414ae9c4212704bd0cf2e6848839eb2f26e4a10df110270a2a08116734ada0b30a828439e32827ec001cd35a5d818c1700a0e44183d,
0x9873d45e0679742085dcdf9713c85606815d406424f811a1e05ccd51194306e89d9bd3f45ecea0481de45ced04539c0b20c9b932c11cf895b4166150500039a6b60d32830e804b8104114270b99aa286650449c03744ec170ce2ea840de9fa06274cae0d00903bcac9bf20a6e0229e12ed060239f12b682c439e3372658001cd,
0x91b3be5d4fc80010c570c31bd2f707051a1201c3b0052150f83c4240764fa3619284c01012c8c1d602e7646383a00a85c5783925a7500792e058744ae131226890049960368a4601992c83bc299d30cc3f43a93316876c551951ee308098c70c03148c83d0d413c2a00008252d0d0d41e48987b9b1836660821053044a4839ef,
0x83019c614dd02f3802204e10938222ce180010c500c302c2f7078dd0881386109488b65260d0a02d3b45c0821161e05cd0211937a5686815937e5d86797b8385d4fc91b3be6f09d9bb4425e4dd95d37c61ce280010c6e0e784783a858ac0d022c3c0ada042326b0b910420c414b8a1420a660c112930a6e84409c212704459c3,
0x84c453080821753b25ccd51441be6e994943328464d582e19c5c4f203139a5606808a13856ceb0893725e06797b83c5dcf082d39c1107784783a61ce295d37c124f01ce1007360d1b932c504fd8873c66b0059b183672c1d09e00228c9a8a10c689c8400008252cd721a1a83c82c8f783e7ac8310528437c8299828a820c1129,
0x9960360e0029992c80f47b1b00166b42b2240128a61004d1420ec3a0f40003de0f9fb1744a00a2272104ac791d30cc4b4309331686547b8c202631c300c52320002094b35c8686a0f20b3084398d60081d80a8d95421e4788751a6858070080348546900b0fc84c481fc01a740079ff08e7543680d0723f43a8003a452c6a1fa,
0x9d602e7646383a00a0f43504f4fc3d8001fd23a794358f51324a80a0a082a684469290c427c5a856006166108f3234860060d58183bc298fd0ea4b4309a511676c550398446547b8c202631c300c52324cc5a00008252c3d1ae4341690e423036664b21972266c0059300586b44392f25a0009919435c0e61102c26244c9792d,
0x9aa2e4410dd13b2e2790dc9ee2b0340220ef2ba710249d40006f02315a2e85ee129bc2343c0180ce22e8588c9ac05a738ac0d020c414220ef2ba710849c1092750bd0cf2f26e4179c01102708299810e85c0008a08c568bb1838484dd0b00e3fc035098a33f641c7600a010a010a87c1e21203c8ab0ec9f46c28109802025918,
0x9da22c3c0160ce2328608da0305e700189d33744ecae0d0110270240ef372c68ac9bf20a6e0439d508a784bb42630a828ada0b08e7c4e6080396c70dea071166a0001ce36309cde030516468781733544650c1174466e89d90420a6e5469073de5e06797b84a5d4f51093fc6189498384822cd41bd40e000d88462b4610bb426,
0x8f636002cd685644802514c2844e420508630b000c2b88d3409c87b91643908c3d8b831c078c98c9073088d7c1632a3dc6101318e180629192662d00004132052d0d05a8530506abd80f23c50b00e42a349098903f8034e800f3fe11cea86d3a6198fd8ba250050958f20b000c2b88d3409c896861000104c814b0b487514c28,
0x9ab05c338b89e4062734ac0d0114270ad9d61126e4bc0cf2f7078bb9e105a738220ef08f074c39c52ba6f8249e039c200e6c1a372658a09fb10e78cd600b3623d81e0050761d07a0003960e8798a013c0045086b3c8084f18b13409c8f38b71ee458001902966b81c0a243b0a8500f2000278008f50e828c5203a00a73a1383d,
0x83a394200e7c2b3fa1351300939b069128560003b8060fc3b40e051228438350791ad858410ba9d92e66a8a20df374ca4a19942326ac170ce2e2790189cd2b03404509c2b6758449b92f033cbdc1e2ee784169ce0883bc23c1d30e714ae9be092780439e32827ecdc9960006b4e7c2b2085d4ec9733545106f9ba65250cca119,
0x91a4300306ac0c43b0a9148451464242d4291de14c068391fa1d4ed8aa0f62e0c701e3263241cc2235f058ca8f718404c6386018a464998b4000104c814b4350b4069ff26e7ec83a1601c0200d2131468543e00b1d83b0050764fa3c42404c0103614084b2307580b9d918e0e80283d0d413d3f0f6000794358f51322800089f,
0x9d001e7fc9b9d515e7ec83a1601c0200d2150f802c760764fa1300404b2307580b9d918e0e802a291800f47b0003a40307e1da0703510904e3630b89b9fe01a858071fb20e84c518080343b0052150f802c760f10901d93e8d864a130041fd09a12c8c22683613c2a1d602e3d8001d918e3d43a03a00a0f47b1b00166b6160f3,
0x98e03c308099db15464c649331683f43a8c70c00341c8c52323bc299d30cc000209902970c0008a3196284319e6042160019e37a216c228570c48a00492802889c2692b23a7f0069ff26e7ec83a1601c0200d2150f802c760764fa1300400d0723f43a92d0c2000a59e44383510904e0f08904f04a85e0251384d44a570fe00d,
0x8741440041d00513e0e81e8c63942009927839f0ace6c1a32a29c1c887000310791471406b61880507631c1e86a3b005c7b0003ae460798690950bc4f83a394200e7c2b39b0691285635802cd8c2e0f22ac278cc1b0011098a31ab0307600a43a51c789060fc090f291b1ea1106b9280fa5bd0d42d073088d7c160f62e0ca8f7,
0x93d186498a30022921a07d02d1f24287986918a464e98662970c0000413208703d2121f812e1a8473fc035143223f672c2b8914490c8d700b3630cc001d228e660501a23587f21a00113e2d4518a40acc88e742745230000147140688fe1b186603cea86d3a25c91400932806d1393c32e168001d2330890d7c320003dc9a8f5,
0x80809e220ed0173b2260958773fb0d8001d21a88487e04a3ac8a02b14986e03ce895c3aa2bd1200942c0391384d42a348001d24248a0fec361806c005a280126be192252b8740079d515e8580722709a854691fc8686b6189a31b8284359e404278cc9a1801879d3ba1b2de494d107c0481fc5f1991fe6480f0c60266848e18f,
0xa1726e7f8069fb1747f61b1280288a42292d2ae168019e50d63d44c8590c6000e921c1a88487e04a25415850c3a326860061e204286d3e0004381e8921e43cd0e40621923486d3e0f200079c658f726a0010e07a2483d051c3800616cab8592104b00a2260124a45d2252b87e8069d001e7fc9b9d515e858072150f81d93e84c,
0xa1401c85e1d9fd86c02c3e9910b27ee1e12b0ee74c330d58183bc298002928703d05609c8a020a1287a00c2c9080b655d13009258051129cb2522e80012a0ac8a0fdc3c00616cab8592104b00a2260124a45d2252b87e8069d001e7fc9b9d515e00095056450748fe2178762807900013c9f87b85409c02026a7d0ee1f10a00e,
0x9030980202785407a1a8628762622f0c88591da28ce8890000525140404261e8250d41ef101e11b35ae834fa8693b818cfb0003dc0fe1f80809a40c25b231ac0106c8481e0028768a34250f46ac0c2970c077853322164d189a0005250e07a0ac1391404187c02026a7d0970d47e8dd0f00543a8d3010068069563fc0343b87c,
0x8a84323449191e076288508bf398200e7b2c3970402b8b53c62cc001af13e3b0921a229476d1407b884200e7c2b39b068001ca35b1040283b1440e4969ae0164b8161ad0ac6c4b21332c08900499803689c669970d86547b9d201e308099d51c831c7184200c0fe1f9ef1086380f19317c1f81207d1023b8050f1090360020d7,
0x8d60088480704d64a355e6217204364240f001486cb78ef1022845f9cc10073d961cb82015c5a8f314068c4d00035e27c76149294138202140fb1100404d64a12d918d90903c00521b2de3bc4087c0481ee2105716a3cc5004f110000d789f1d8490d114a0fc76d1444315236191a1c018129eca1b2363ddeb1e404279cd1926,
0x92323c1e81207d888854770410cc748079d50da8a22184f1107680b9d71060e00283d18c4c81612f2166500d87f17c6647f94b0c06480f0c60267644c1a31346442c931178494208c50ec0ec511970b42845f9cc10073d961cb8203cc501e316630c2a8ed13a7442318f1087ba1f80035e27c1f94988ac847c90a0ee1cc25008,
0x80d0ec054fd8b00ea1fd0900e42f118fe91d2540511484525a55c2d0030b2230d10343424709498c0122e4000563a01e10a1a428f11c04a2539689c669fa01a748079ff26e754578003a08a0fe21788c028789021de2090b00e1ac01109b201b22a46a83c09a2850e00c094f647a00043646c7bbd63c8084f39a324c2a10c8d1,
0x8041b22a46b8824380307700a432344769e50f40903f9e924c2a10d91b24a4d8001221e03503e1e589606cca9723323fce800f18c04ce986618a464001d418465820c4a79438c4b8b312623c391f003e6c9ca0a97027bdad8003e410e2481b32a29ccc96035802c9902c35e2889894e000658d812e0771200d00d2ac02c761fe,
0x9e507e2747600a1de2086b0041b22a43f947000638200f01a887627a7e09d1304f8b33c4084001d635e7986a1e44391380185911815c5a9a2068278009a52a628c658000b4680501e789a05cec8eb3b6f64260080961a4790001ea1107bbd64340310c9933c40841d8a21422fce6080397040e7b2c000758d79e409c870f344c,
0x8b931e4f420c4a32e168619263aa1b50bc500008a4a39af0fc86628c49084018f990c07e274c901e1d8028c89651de2043e44b3c91390ec4f1aaf68789020f23c4919a431e4f4eb8c4083128cb85a186498ea86d3cf134508bf398200e5c1039ecb0d091c0b61140022928e6bd0bc5003c64c861912ca7ca2487c0481080307b,
0xa151dc748079d108c0f8030770e610c5e8d60083c2279ff08e0245c98f27a106251970b430c931d50da85e280d91520011494735e8746a45203402c3f00d22e7f00687802a7ec580750fe1dc39a1201c358022151dc364241d201e3c0051d108c3b44e83e00c10e249f32186480f1912ca3bc4087c0483542607b1a27fc23809,
0x92615086c8d92526c7922721d8a4356299e789a2845f9cc100106251cb82073d961970b416c229d50da30c931233486848e1d71880011494735f1500303f08c10c5e9d001e3c0051d31dc3bc5721479c1e1ed0ed0f6754368a117e730401cb82073d960004526bc200d58a60680587e01a45cfe00d0f0054fd8b00ea1fd0900e,
0x99689010c7183a7b23193084b0d27680b8f2000764758fb2f43d45084c8aa7543692f2da75c621ac0166be2a1b118000114947438350200f68ac0007a8441e61a50d00c0940210ca7b09e9f8f2c4b0fa594c801e326430f94491e22f42100607ea70919a431e4f44f83a3951040014735a8706a0401ec1322ac510fe7a50c00c,
0x8903de058d98a88b2194f53e5134b04038f4444b084102500a35842acc1a0070e2bf61a61c0b13ea11a0cc87a4c000838f78161782a0672100e42022c04607c018e800f08638ce986c18c9fccb4482625381d00507a1a87b4563aa1b49796d07221cca8a735802cd7c543623000022928e8706a0408ae03ce88463a61b01f006,
0x94d0c824cb50bd07c1c4731f60607e4641f514c001070e414c580aa1b30ce2062d3e629e5d0d59590424c04a04212e314c0011240cdcbfa4d23a5689fa5404c9b8e28182fa088a686410116039b4a0ce540f033a422544ee94521e9302a332418ad06795b0a25f05203b41e1e05385e11c08c468331265a85e83e3ea29800041,
0x86f2687d8180c866a7e4640cd202198218630a47719d1e10968402890b2648342f8fe66c1419910328234c5b0551142a22c9f514c2f41f0932d41944486b1b683c3c0a70bc5841b88e0462341989122005c4b1671ae2c8090b109c2d48015528c3880c8e114a394998000827ccf79b38b623caf01619c9acb1ab238a060be822,
0x9f9190784a80cd20229c2f16106e2381188d066244881671ae2c8090b109c2d48015528c3880c8e114a394999f50ba1a01386d7d66ce2d86b1b6000209f33de19e2e0f3134ad910028446ad4028d61a00710f9f419e3b4014093d801cf5c0a3d2acc40c5a34ebd412963054214a787a0524345f0201820d83909204ea0c388e6,
0x933000104f81f33df178370940846d00809731024cbf9b71b45400e97c4e27e13414d07a09c4d8bc8b053c7a88204a2a4450546641442fa0c0a2844259e06747742920f0f0000209ef02c6c8e20630e4210670808baf7caf016216bd8b1be326ef80698b61d61705403b36c04052ab436a451069450c65acfb0303b8ce864335,
0x9b55b025c628bd136084981800220993897d044534320808ba33cad8a40762a44517f49a1519913f4a8215660510be43d8ba0c0a2844259e067477429073694188218678b87d42e8e74a61a01386d7d6716019b38b6554a301712c5841b8a70bc3880c8b2024238118e114a2c42708d0661944486b1b683c3c0912202d4800e5,
0xc6105e594da16967c0399f9eb052011612237ce05c4b1671ae0003910e19c2f0400831662c0b146067c5a0178b11f059c6b95e02c2c9651637ca594fb9eb0ca5a96489a0702742b8071e8264c5a220506982022134c6a4aa8220b00945915003a87c4714d0c85841b8003dc230478a80406a8a70818be1e8a73e617cd40d5ad1,
0x86b1b683c3c000082240f71c436419a31c60164b28588f82bc058b1be53d7184039a73903e4e39c910409440c5f29e1e85f020356b445e89b0424c0132683f23686090f19e56c5203b14e17842acc21ec5cb083742212cf033a3ba148001ee3886c83187211823c541b78c4b05112c2136194028290001c8870ce178200419eb,
0x8411202d0721ee3886ca3246017a0f4588f8298b70af016164b28410252c6f944082200e69cbe011390b0cc0b4c3d6fbc709270d009c369913f00c0fb91412a1b8da01036f188bfa4d27e95042acc19e56c87b171480ecb083714e1785488a11c08c2a33211a7882885f4181450884b0e6d28f033a3ea5ecee8520c410c32889,
0x8678cc515064063b8ce8389b13c25405f0200ccd2860836000104721ee1787d0aa0800e7195de02576453ddb88175e69ddd9377c009dd68eb0b825c3c8c106c6d8080721246d48a0711cc05c901f6060556028e20327d42e8e725e384938687842955a20d28a1bc9a0632d67719d0c866a7e4641e12a0334808668c61ac6d800,
0x8903dc710d98810e51a07c0b08c05780b0b259458df280734e7207c9eb8c271ce488204a215660cf2b643d8b8a40765841b8a70bc2a44508e0461519908d3c41442fa0c0a2844259e06747742906208619e330738ca19444a0f0f0000208901c87b8e20bc3e8550404671241c47306f2687d8180c866a7e4640cd202000fa072,
0x9ef8bc394998b52002448806b1b6000209f03e71a959162554000d997c1c819caa0813dc1c23487a17c944a745f12e314d5ad1300044109302fe9341326d27e9506795b21ec5c5203b2c20dc5385e152228470230a8cc8469e20a217d0605142212cf033a3ba148310430cf1983288941e1e05e83e3ea298a68642fa08800041,
0x9a75ea2d418897310094b196202c7b60495003a0a84295f11e00c7682715853c3d02921a3393599a6702f8100711cc67c568c106c7d8180728cc7d4530bd07c24cb514d0c85f4111c50307e46400041c2c04086714c580691b38d71a4389b117c0803334a1820d8394682fa088404672ab014fa8a61ce4545e83e365190e2c08,
0x9f60601ca331f50ba39c9786804e1b5f59b38d634c5b0a80765841b8a70bc2955a08e04624504a10632834a28632d67719d0c866a7e4641e12a03348086b1b683c3c08d0662c42717d0447140c0000827bc408678d8610b402f024c28b289f13a15cf4007444c14f58291a23580230027e124c00112ce35cbf9871640484a042,
0x9ab5a22f44d8212600992714f0f42f9a81b55b025c629800225fd2693f4a843d8b96129605c4b08d0665343217d0447140c0003de204fa0724202a0730b38daec0688d6048ee40230034cf849f8492ce35cc0011164048bfbaa16a0c49b9a12c4058f6c091d0098af88f0063b47585c12e1e46726f36c04013bad36a45060836,
0x94d0c81944486b1b683c3c08d0662c4270e114a000209ef1031bc2b89c592888141a6080884d31a92aa0882c1ab5a2094590bd1360849815003a0992714f0f42f9a81b55b025c629806b05ad6900f6a85a47d9630622d0090b38da39c9786804e234198b109c5343217d0447140c21f11c000351ef1027d0392101501b2373e6,
0x8000827c0331c58e2618720190d8d507192001cb480b3e8162138708a50007bcb416b8e0f98d5ad129e1e810a5617c9444b8c5300d60b5be82d23ecb1850168048484591671b40b9201ce4545e83e1c4064d93eb3f2644729860d91b85488a0a8cc82885f4181450884b0e6d28f033a3ea5ecee8520c410c33c6c38a060be822,
0x8b51cb1ce309ea6aa2081288559833cad90f62e2901d96106e29c2f08e5c2234199630625ae381691f6000f78803e81c9080a83882d4360bc8e4d2cb5c702d23ec5a0121662580b3ea17a0f8b1b4736500c4683316213840c6f3dc07cf9c6a0e6d28fa97b1522282a3320a217d0605142212cf033a3ba148310430ca22507878,
0xa5336e36836beb3f09a00799b3660f81389b0280a85e3ea2aa5180b9201c406472c732c60c40c9731c229440c6f1522282a3320a217d0605142212cf033a3ba14907878000104f78630e47105ac741b46d8081f84d06cc1f0271362f2391b568403daa1571861b4c31f52f6844259e0674774291691f6000f78800c61c8541c4,
0x8bc8b033e3a80734e7207c9c73922081288559843d8b96129605c4b0b20242d63a1c58e22a4450546641442fa0c0a2844258736947819d1f52f67742906208619444a0f0f0234198b109c206379ee03e7ce350000827c0334767ca7ac1496202c0114315f11e000460a83885808700619f1d4bc8ea04c559a10e92d26d0080e7,
0x8d61a007067c773d7028d3af504a58c1508504e2b0a787a052434cd33817c080cf8ad1820d8394663ea2985e83e3f2321069453b8ce8f09502c20dc000b010019c478d22146ce3c1702d00bcb72ab2ce35c4d2ac164048b289f1322785a8313d001cb10163db024af88f0063b4000b01005806914e048698f50cf8ee0f8d945d,
0x8300e5198fa85d1ce4bc340270dafacd9c78216bd8698b61500ecb083714e17852ab411c08c48a09420c65069450c65acee33a190cd4fc8c83c2540669010cd1d840c6f162138468333dc07cf9c6a0d636c000413e11e46b8b2816598178126145944f95f2425a4b809d1767a15716e556724e809a56c4382da2356a43438805,
0xc543623000022928e8706a47c00835c940d9090868060f0014864688ed3ca0010e0d41dc1ee3da773cd0e4929a20f8090001a04385283f1e40f51e95596f2e02695616805e5944f89913c59c6b9e800e2c8091eb7e67b4158b506269d7a96202c095d915f7be53ddb9373423a0130eb0b825c3c9b602009dd69b52283041b1f6,
0x8d58fe03ce986c3a2118cb01b07c018cc8ff08638c001d432810063c7e1ba3f1338787b03148c84b078000ea14735a35420c7d00228e1c0a10d6494d11e48f41f01207b8f61fc5f19203c644c01f08f23d43a03a00a0f46314b0c04c93c0c60263bc298c52321022b8c324c63c9e9a12380e44399514e27c1d1ca8826b0059af,
0xc7f13e0e8e544135802cd7c5431e4f4d88c03aa1b40022928f2045e84200c3c22780031c3510e83e0812005821201c7e806a1515c7f43f0ee0140280d0f117a85c7880d22e1080307802a0fd4e077254134bd0fa4c231e3f0418fa3b43d87519412c1e1d50da7fc238091726545389f07472a209ac0166be2a1b118000114947,
0x82d1f25b83a0153c664d0c00c4364a03b87309a40c0005a2943e8921d80f00e04f21c0f435e423260ea34d0a00e0100690b8f101a45c001fe4240283cc8301c85c78a1564c1e00a8770e61d4698d60080213a0d915202c3e8003fc3b9091491a80e10ec8212074007a124ea74c330409000fd4e04d206358020d91528723e0d5,
0x9ca8820e44385b08a3bc298fb0d0494209d91301e64180b0fa5200114b860644c01f08f251e40a13120740079d30cc754369ff08e001148411a86b643277342234f34390ac00cf286b0b218c0005a2944910e07a1432153b9a111a79810856006794358590c6280008a38703d43a03a00a0f4a79da02e75c8c04a01013ca20fc,
0x8412622f0ec8980f320c0587d290008a5c30322600f847928f205098903a003ce98663aa1b4ff8470008a4208d4910020278cc09a2846c0041e90e06bc841440040005a2943e8921d80f0350500384381e82509e90e05ceb9183b653c25008078014268a10761d07a43814400450c8509e3306c0041af2103dc7b43b2084f83a,
0x8022970c109890322600e800f3e11e4e98663aa1b4ff84728f204002290832240a8752dc1dc398f805a358020fd2883646604e010134508f40003cc5009e90e12c8c1d602e76ca78f70d41ee3d83c00a8764103925a4b8160a117e4ccb01cc100662191cb82073d9603b1446b8059ad90c16c229b11803bc29a252b83ec34125,
0x8412561dc0005a2928703d0a191600c2b88d0b218cd0034140004d295314632cf33c80f62e0c701e326430f94490840181f85518404c4f83a18f1f8e544132a29c3e88135802c7727335f14d0c84c0b6114d88c03aa1b420c8918a1d892841322164d189a0f320c0587d3fe11c002294245246ac8a7b03524407990602c3e948,
0x9901a83bc3dc8d03665c2d1992c06b8059320586b44392f25a0e00283d29e7680b9d72301280404d1420ec3a0f4870288008a19166547b8c202631c7184200c0fe1f9ef1086380f19317c1f81205b08a6c4600419123143b1250824c45e1910b27644c0004525243e04e4382783d48c0284a43112d0c21580194a90a16431925,
0x8820fa204d88c00832246287624a104988bc322164ec8980008a4a48d41df2384183800a75a2603d18c6b80583b8904c8161ad14e4bc859970d86523f1d201e318099d108c30c2a83e00c10e249f321879cd199203c7962592615063c5c12323c6c4601d50da1064487d10213c660f1090874548d800835c4100045231092130,
0x8c50ec4c45e0004525241e09f9200543a96e0ee1cc7c02d1ac0107e9441b2330000fa0f035027c8f01012c8c04d1427580b8f400076ca78f70d40f00283925a4b8161332c06600d9951ee308098c71c6108031970b40ec5103f87e6b8059ef1086b62098e03c72c1d0f314064c5f09e9181f81207b91a8745484f198360020d7,
0x87a4383d2498173ae460ed94f0940201e00509a2841d874000760270381eb248050f12043b44ea1601c0f8032151dc10c719d201e318099d12e430c7b9d50da106448c50ec3be470d591400114a122926564881b32a3dccc96018404c9902c18e38c9792d0840181c00507f114cb85a076288d700b35b104e583a36230020c89,
0x9e50f524c7ac9243b2081cc941d8028788bd0840181f85518404c63c7e32b24427c8f1df2386ac8a0f320cec8982622f07d86818a1d80587d362300ea86d3fe11c20c890008a50914992a06ccb85a332580d700b2640b0d688725e4b4001b02606501cc940d43d80003c9203cc5009e00228e1c1250822864585b08a00114949,
0x91d3f8034fd907010068058ec0ec0543c8f142c0390ac973ca4d8920a8246478769e50b6114ff84701a0e49395225a184d288b294008a4c9528f204002294242783a07b9300181f8460862f4e800f1e0028e98ee1de2b8ea86d083224002291d88564b8a2074014d700b07a1a8d6c411ec000e583a1e6280001b00703d04fc96,
0xc9a26c7901092487079c658a20022843185800615c311280284ac8e9e37a27f006a1d28e7ec8387e0480200d07d10202c760ee0141d80a8f12041e478a1601c8564b85b08a7fc2380d0724b43094a0045264a9479021ee4c0004528487a09e0941d07649904278c589e71966801a0a200268c460a10c6160018570c44a00a12b,
0x9b118076c5514a0045264a94790200114a120701387a49b26c7901092487079c658a20022843185800615c311280284ac8e9fc01a7ec839e37a20200d21d1521e45580b1d8360020764fa3543d8ec9321ee4c0752dc3e0168fb2f435c8184c01016c229ff08e0341c8fd0ea4b43094a0045264a94790200114a1209c3d04f04a,
0x92d0c26944594a0045264a94790200114a1207013a4f90242c0387844f42b25cc78b81da79420c890008a5090d443a1ee4f0d30e80540401a0f320c001fe4240303b00a93a0903f9470fa6890e00c2489d90cc15342234d288b00052c1c04c1408687909e0f415e4e00507631c1e86a3b005c7b0003ae460798690952684fc96,
0x9280ee1cc269031e80006b0041e61a46a83c0b6114ff84701a0e49686134a22ca5002293254a3c811b23307b85409d27c002294240e04f04b9412704f8b50f72790e00c4330542b0030b23c8950142522e8fd00d3fa1f80549d0ee4a87d02d1f2428798691aa0f0250084361105089909a2847a49b0b6114ff84701a0e47e875,
0x85800615e4e07b94279c658a200286c220a1132134508f400016c229ff08e1064480d07249ca912d0c264c649a51165280114992a51e408d91983dc2a04e93e00114a12070278794a293c3546521c0181d24c2191a200114a1213c8683dca193c8700607a9388660a8560061647912a0284a45d1fa01a7f43f00a93a2844ca1b,
0x8441ae4a0002294243604f04a437290069fb1747f43f12802802a4192b1e41e20a058006355e685711a78cf41a04e4488541912ca494d107c04879c5b87f28e16c229ff08e106449272a44b4309931925280114992a51e408004528483d21d9461cc3b49d1ac0100587e1aaf34fe00d3c62c4fd8ba3400d094014346230958f2,
0x80c1f83502600a94f2740587e0ee1ccfe00d1ac010fd8ba1ab14c9401435c02c958f235b1042c0033960e82b8b513d2946c8cc09d27c2d845362300ff8470832240683925a184a5002293254a3c810008a50903894d28d0e00c0f72850dca4432468794a20972806c8cc09d27c002294240e04f4a59323b43d875194350020f5,
0x9e789a6881a1a111a158018591e44a80a1291747e8069fd0fc02a538a117e7304004d1d6356299cb82073d961d802e6b8059d71066b44383894c76c551a51164b4308fd0ea0341c94a0045264a85b08a6c4601ff08e51e4084191200114a1295328c3dc9e000849148d443b2a0020d954235c398751a61da4e808034000ff212,
0xc810832243a87f1da28ccb86c3a403ce88904252a4ea86d0008a46a21d9580141c8833ac05cedbd90003d8ec04a0780ea558213ca4d8f18b12482a0d0034246478d188c0f40902c0030fa5942b8623200789401434a22cc98c925a184939520b61149591d3f8034fd8b04252a4ff8470008a43f1e631c52e554a8439138f28dc,
0xc931e00283dc7b1df238988bc1f61a0628763aa1b420c890ea1fc768a34252a50ecac0008a46a1d82932b62403a9560f4631320584bc8584b2146523f0f805a318099d91304c45e0fb0d03143b14800452e5518f1087ba1f8c30aa0f80304317a3f46e8f00141e00a8ef1041dc398d600879c5b8f722c3645487f28e6c460147,
0x9fb16084a549ff08e87656000452350ec4b023679010a1a01879c65a19234288008f200027e4b0003608701c0a03c43d87a4af92c278008f592428c9a84f0a8000d81d80702807bcae0a83da5584e0100f46304b2144c8160f805a4bc858fd1ba6523f07802a318098770e630c2a8d60080f80304d1420ec3a0d909010c5e8f4,
0x8750fe3b451a12952001148d4962078c7884322594f743f0f80901f0060fe418218bd1e0028778820f63446b0044300306caa1436110268a11e92bc7bcae3c62c4d0034346230508630b000c1c8830ae188eb017250050ed8aa34a22cc98c925a1847e875294008a4cad0b6114d88c028f20420c890ea1fc768a3256474fe00d,
0xcb30c62800085800628c658570c4799ea12802864c6492d0c216c2280b0fc4ac8e9fc01a7ec582129527fc2389f07472a209ac0166be298d4962106449b11800011494b964078c7884322594f743f0f80901f0060fe418218bd1e00283dc7b1de2086b0041b2a84c98c91fa1d4a5002292260268eb3b12c10ecac28f20420c89,
0x8903a003d14cb30004a8ea05642874a5ac96073250001301e86504f9b096922c5000143a2dc518cb3ccf203d8b831c0783e8813264307700a3e5124788bd0840181f85518404cc885924a10462876290008a5cb213e0e863c7e395104ca8a735802cd7c534321306a4b11da28d094a9083224a3c813aa1b4d88c00b611400229,
0x92e078798504b717e730400a000272e081cf65827e5a1ae0166b42b1b12c88900499803689c669970d874a5a9951ee854570f50883080985711a3ba0621a018754720c71c66813ba1d16e28c6584200c799e583f87e7bc4207b170864260c50ec4942092b0ee4c45e1910b28a6598001aa5242014a31f2da1d9fd86c85807213,
0xa251224a43100b0fa4ac3ba299660003a1493a015e5d0240fa5bc3d91e434030910a843a2dc939a30008609207e3cf2e41a1a1162694701e2042168019e50d6164318a096e68c4d1d91300f4631320584c45e0001aa524cb12e0ac79a5c0011462904f8a039d09c790003611207a8740752ac7bbd60960f10c84c000354ec196,
0x9ad0ac890048f77ac89c840a10c61600185b9788a659800430688f305635c0e25e8f6078014d800b0761d0d6c411e8000e583a1e62804f0011eef585086b3c8084f18b13400d0d28e014642400218344798d70380b72f08592e9706500d8001aa524cc1e60ac65a5d8b0424038fd00d42f1190ab263fa134ff91f44c02496014,
0xcbf068684589a51c07881085a006794358590c6281eb0f60003d45084c01013c441da02e75c418f31b20e25e9af0b465a5d85797479e5c9991fe318099d108c30c2a83e00c10e249f32181fc5f04b0781d4652190983143b12508268c4d1d91300006a94908064e5f0a01e40004f0011ea1d0518a4074014e742707a3d8d800b,
0x8001aa524cb056980200e68bf397040e7b2c140004d700b13f2d0d68563625911200933006d138cd32e1b0e94b542a2b87a8440ae188ca8f71dd0310d00c3aa3909401418404d0e8b714632c2100625a184638603ccf2c1fc3f2952d8f78840f62e0c701e3272f90c84c18a1d8928412561dc988bc32216514cb3000354a4840,
0x8d90901fc830f001452e180ef0a61025f9a31346442c92508212c1e0ed0f6864262299660006a9499849cc3cc833fe47d09890258050e84ba2521883a8ca0161f4958771de14c204bf000354a48579832f4d7c000724b49996025d2e0cc4bb0ea328d189a3a61990b9023cf2e43f9061e0028778530812fc7687b24a1050c84c,
0x8a07ac160018f600016c700f51426901a04c0106848e04f6485180114b1684c8161d71064bc968f31b20e25e84b0783b43da19098526611312266bc2d2299660006a9970ac360f31a2986380d20340b400cd08b10b218cf1021140f58f291b1ec0010d3251ea2842600809ec90eb8831e63641c4bd35e168cb4c00af304f3cb9,
0x87c1f80b43b28a1f65e82600809e220ed0173b231c1d00507a3189902c3ae3109796d1f23f42583c1da1ec000d52601590b1a407051e628903a111d0927342a1f03c8dd0eca287e02d1f23f47d97a28c008260082962d0278542640b07b00025e4b4798d90960f0a4cc242e4087800a1da1ec000d5260158771a41e80e662063,
0x87b432130a4cc218a3a898913000354cb8561dd31e3c9f1300100031907fc0fc2a924150308099272a431c3014a00451e628399883d44c8a000248cf409f166694700a32127881085a0067946e05911868a619499843147513122610c5e87f20c364242172043c0050ed0f60006a9970ac3b8f34c612074223a1201c1e46ea15,
0x8001aa65c2b038992068049070163b0fd00d0ec054ff9370f23c50b00e3fa475098902552d4e800f3aa3902100607e1546101318e1800683918a3a8e986c0001d0cb856080850a5cc800c0fc2a8418f2308099f130031c301907fc5280114798a0e6620f5088868061249728745b9a52a679a632172041fc8304317a3c0050ed,
0x9d30d80006a9970ad32c5084c0103d00004f63e3ddeb1a31182843185800679ca985b1c012c1e21909875c62146004526610001aa158a52131e46966508c3452f42c0033ce54c2d8e03493150c84c26244cd785a42e2bcea00f3a21181f00608638c63013186498a30022973210a8ae0ea328a4cc218a3a8208531dd31ce986c,
0x8001aa65d0b039998c810e00c13c0050d8441422647a0001ee1502700809a5e87d02d1fa3746c8ab0f111cd2cca146290e742736002cd68871e63641c4c94240390b8af3a803ce884607c0181e8c608638c9902c18c04c9796d1f23f46192628c008a5cc842a2b8208531dd31c2583c0ea3290c84c293308628ea26244cd785a,
0x84b0783b43d9312267f426a26012894488569960e6662299660006a99742c51e6680d3f62c0ff9564240380601a42a1f0058ec0eca282600809e1507b0001ea264500011f23f4048b9146290a300239d09ca58b436002c9902c35a21c9792d1e63642583c1da1eca4cc226244cd785a13e2d4fe84d44c025128910ad32d14cb3,
0xcc24532cc000d532f34007213120854571d001e3b8051d51c83c45e84200c1066703f0aa308098c70c05280114799a3b43d949984314751d30d80006a99742d33cc01908607c23c8002961066700d3f62c0ff9564240380601a42a1f0058ec0eca282600809e220ed0173b231c1d00507a3189902c3ae3109796d1f23f4048b9,
0x87c07a53cec8eb098020278883b4f407d92a0ec0543c8f10ea3282583c4532cc000d528e85ce84d20166bc9e1b12c889804998036894ae1952e48a65980032c6b0e8cd100452c1c9474fe0300d0c78fc0248380b1d8654b91fa01a105ec07602a742231ff26e754578791e285a679fd09a89804a2512215a659312261d465149,
0xc2707a3d80021828e7f07b03a363354050ef15c3c45ea1401c108032131200fc230001d81010b1d19a898463c7e359344ca9723a13487d92a0ec054ea8af0f23c42583c0ea328cbcd0000354a384042f34e5b8a10c679ca98580066922385b2ae15c4892c0288900492b23a89c669fc88c748079979a04a4c612f2da75457a15,
0xb221422fc2b89139820112432397040e7b2c35c02cd8cd507631cd68a73b005cca01b3b62207b854332378270083a803c26a8a3fa348e98ee0ee1f02583c432130cbcd01f23f4eb8c43a33510bcd31da1ed14cb3000354a384042b358109e716e78c599e51b88700609e00268a19a1b0882844c8f40003cc6c8a31480e0029ce,
0xa2401272e081cf65889c9e1ae0166c66a83b18e7600b9db1103dc2a04e010135450591e41dc7612a0280280d12d23e034ab1fe01a12c1e0ed0f6864260091723e47e92931875c621fb160848072159ac85e69a299660006a9470806b0fe4d70188745ba1b088798108f400078c598f3140278008a3212168019e51b8164461a2,
0x8a10c63ca651e72a63ec950580066922387602a15c4885b2ae1e48ba240124b00a00c03489c2692b23a02c3f04b0781d4652190980245c9293187466a0ed0f6848072159ac85e69946004526612299660006a94a0807f66c00c43a2dd0d8443cc0847a0003c62cc798a013c004519093ca3702d003344c88508bf0ae244e6080,
0x9ad14e6500d9991bc752250409b230c93146004526611979a08a6598001aa528fe4db01a7ec581ff2ac8480700c0348543e00b1d8000042163f81de6d00f3a6334ea8de44c024cc01b44a158ca8a735935cfecd83a33510bcd31da1eccbcd028c008a4cc24532cc000d52941026c8a2074f64d74bd1eef581c8d93b4f40d188c,
0x92931830c930091725180104b0781d46514998465e682299660006a94a9b80310e8b7436110f30211e8000f18b31e62804f0011464242d0033ca3702c88c344c88508bf0ae244e60804490c8e5c1039ecb0d700b3633541d8c73b005ced8881ee1502700809aa283bcda0960f07687b432130048b91f23f4eb8c43a61990b8af,
0x80f3a6334d793c32f340998b43b62a86c8ab3a33510b8f1083338a54dc1da1ec000d50f289e6e8eb3b12dc2600807a53c27b1f3b4f40f3953346230508631f64a8d24470b000c3b0150ae2442d9570f245d120092580500601a4250d91384d42a3489591d0161f8fe4db3a25c8ca01b332378ea44a3a6198204d93ae3109796d,
0x8f609b3800b9d91d675c4184c0100e00284f0a80f43504b07876c5514a9b80006a83a1ef37c1a1a116268c461e279a160019e719616c849272a464c649a51161066714a9b80006a856147378759d802e1318f1d710628c5203800a73a1383d1ec0eca71b00164c01618f1086b45392f2167ba1f9940360f8031991bc10c721d4,
0x80b35f388e68bf1400044f8a0072364cbcd02662d0a54dc35a15851cde0ae244000d544a3ce71880397040e7b2c000730d7ce279a79c5b9e31668700609e00286c220a1132864261272a464c6484199c52a6e0001aa2887ace110072e081cf6587345f9ae016280009b11ec27c5003c9563c8001d91d63d4508000946b05103a,
0x98f1086b45392f2167ba1f9940360f8031991bc10c7204b0781d4651979a03f43a9331681066714a9b86bc9e226012896722299660006a9d59ca06ccc96432a42cd800b25c0b0d78a22625381d4df1ec00079ce31eb38451cde35a1582b89132f340998b4295370000d544b3901612f2164c4a71940360e8029992c80f47b1b0,
0x84a292876741653209c8a50020f8090d08b128e4f43d8b83c4084c74803ce2dc3f9471ab398001e42900f82021d9cf3510b9373a003cff00d3fa134eace53f641c0401a0163b03b0150f3374e98cd44c02512ce4083338068392953707687b0ea32914cb3000356732a11b0c7826ce01462907bcdf39d09c1d94e36002c9802c,
0x9e79d4234d02770ad0f8f327c0f71ec27a7e4340310ece824a104a40022973387785313e0e8e54414532cc6ace60006b4f221809451820ce91607e806a129067fc8f87891e4b00a04e0104a43104d20615a5e8d600879c5b8d91520e4439af9c47360d1fd09a89804a250ac02c3e8fb0d04ac3b9a313435673229966000d6a18,
0xa1d9d068c4d1910b24ac3b92508202c3e9480040e4439af9c47360d09f07472a209fd09a89804a250ac10674a299663567300035a7910c04a28c52a7587c0ec0550a4b50ea34cea8e40100682100601a5581fc3f3fc034f78843f70f0c701e0ae234c98be3409dc3f4b93a6334fe84d4532cc00227430100a500a2484a8c8078,
0x8570c40fc2a8751a636140928028308098080348767412b0ee3143b00b0fa27c1d1ca88274c66a260128942b0419d20341c8c70c04b43094a9d635673229966000d69e4430128a31499d80390bc464262c0e88463f40341f0063fe47c21c4942a2b8960143e64307747b252188c93d20f50e42b4bd3cf3a83c8ab1b0a050d00c,
0x9ad09451c2004d9df0bd098900f22ace800f1b0a0427a7e3aa3910ece70840181fced2933b0638602953ac20ce913e0e8e54413a63351300944a1586ace64532cc001ad3c8860251469dc06ccc8de32e3a8ea00f18804ce8846186154ca8a73a63351300944a15914cb30006b46303f9db2d4ea8e442a1f0210060ec0543c8ab,
0xcf0342470c793d28d3b8258694329ec790003ca1ac7a89913e0e8e54411ab398001ad1ec28678c804391541fa9c09b3bcc793d28d3b8258691e40007a8994329ec4f83a395104f286b1ab398001ad1ec284204f05141de6d0ed13a85c5783e00c7523f0431c6319308fb2f4654539fd09a89804a250ac0245c8f91fa8a659800,
0xcb30006b4500414393cc8d9e48f48680607f17c8648d19203c3ca1898f27a6844685600616c848a200227c1d1ca882164842260128942b0c523252e671913007c23c87b8f63bc298d59cc8a65980035a28020a1c28f3ca3d07b8f6874548d800835c8187f17c1300419203c13ca21913003f13394b99c7c23c8ef0a63148c840,
0x8a00833d4582129047e8069ff23e4b00a12b0ee0e4439fd09a89804a250ac35673229966000d69281dc874a4cf41607e806a129061e2479ff23e13a4912c0283d21c1d91304ac3b9250823ec3400b0fa520011479e41ee3d83910e7f4269290c41580185b2122880089f07472a2085921089804a250ac3bc2994b99c35673229,
0xa260128942b0419ea35673229966000d68a043b3de4003f53863c9e89f07472a2084d206358020d91523567300035a1010e9479ec3743c0151f899c3a87f0961a5092751e50c4a30022933d03b8731ac0106c8a94393cca5cce1de14c629192521882b0030b64245100113e0e8e54410b24211300944a1586ace64532cc001ad,
0xce64532cc001ad14052421cf90003cc348f508812a7721a0187946e21982a6881a1a111a1580185b2122880089f07472a2085921089804a250ac8767b8a19e28a65980035a3d8a31a49f0370f24e73440d01fced34a22c63860294008a3cf62933d0778821ac0106c8a9252188d088d0ac00c2d9091440044f83a3951042c908,
0x9fd09a4a43105600616c848a200227c1d1ca882164842260128942b0419ea28678a29966000d68f628d3ea4904f91e3d21c0799061ec5c18e03c84c48193218740079f28927547203910e74c66a1d9ee02c3e8fb0d0494209910b27644c1ff23e4b00a12b0ee4a43105600616c848a200227c1d1ca882164842260128942b0d5,
0x8c64fe4c4a703a00a0f4350f69f80e44399514e8a65980035a51c204fd9f651a7d21d9ee1067a8a19e2000d68f69f81a4790000953bc7a8a10991546ace60006b47b04043851e7da8a0ef3687c96e42f1183a4ba098a80e88461da2741f0064262c021cf901241cfd00d3fe47c960142561dca400229622cd24f807221cca8a7,
0xc4128f3f914cb31ab398001ad0833fc5f19203c1fa3d1913001ee3d9f08f23bc298409fa52c300c64fe6848e18f27a65453a1d22c4c4a703a00a0f43503910e794358a000228c9a8f69f827c1d1ca8823567300035a51e7f28a0ef3682629c1da2750b8af07c018ea47e13e0e8e54413fa1351300944a158048b91f23f4218e3,
0x89f07472a208419fe02c3e9250824ac3b9910b21e6800fb0d0520011479fc35673229966000d694a0f5404850f805a129408fd1ba36455a1d22c794358a000228c9a8f69f827c1d1ca8823567300035a3e83cd004ee684469e687215a1f1250825200107b8f652e670ef0a613c2a21d22c794358a000228c9a8f69f827c1d1ca,
0xa250ac8748b0f69f851e7f0419fe8a6598d59cc000d694aa042f8c901e0fc090c78840fa204f743f1dc0281f0061da28c218e41e21210900e3a92d46c00442a1f06b8730ec0543a8d3010068069563fc0350bc3b3f62e82b88d250050d027725a55cf34390b522ce98cd3fa1351300944a1590e9163ca1ac500011464d47b4fc,
0x86b3b231c500010740150e9161464d42785407a1a87b4fc3a63344f83a44c024e544144a1581c8871ab39914cb30006b68180e4261fd0bc460e92e8e884607c01821c490ad2f4f990c42a2b8f3cea3240787747b432344c78b80f54043cd00346268c88592561dc928411f61a00587d2900081c88735f388e6c1a3fa13513009,
0xd03000870a484e32c10e8281e31e2e0c990c0f5214f9449140004210061462901f84639d09ce800f36002ce98cd35e4f02d95744c0249601444a2449486213e2d4928412561dcc885935b40d14cb3000870a494a0807502bd0485e84c48079156740078d85027547204b230108031d602e0fe769db15431c3014aa041067f9e5,
0x80e1b00110a8ae1ae2083e88108214c6287624a104958772622f0c88593462690987f2960e40601a01234c0587d09e5107e02d1f25b87d8681ab3980021c2921d477d0600228e1c0a117e27e4b0f5924732710399286b8059b12c81ec5c1980366380f1951ee64c860c20267ca248c71c63143b1250824c45e1910b27644c1ad,
0xc7b1df418d6d034532cc6ace6000870a487507f41c0283b8900e46c9b184e3c8001cf1483ddeb0a20022843185800616c701a40686845889f1663d4221e204279e5ca1a01879625a191a248c8f03d18c1e8121320581fc5f12f2166480f1948fc63c420c60267ba1f8c30aa0f803043a0a65c361d296a15e821d515e3c424216,
0x89f16a89804856878894e59ada068a659800254280fdd08148288009ce84e284359b00167923d1af8646844689f16a894e58566467e80684a0107f4691d31dc13481a1401c358022172043642407f20c6647f8f0014318098ed13a30c2a8c50ec68c4d2130fe52c1c9ff2ac0300d0091a602c3e84f2883f0168f92dc3ec3407b,
0x87d2561dc3ad0a1ab39914cb3000870a49fc424284ff50b2ae16a4292c028282841291747e8069fd86c74e8487b8f63be831ff2ac52c1c80c03484c3f8091a602c3e9250824ac3ba29966356730004385243ad0aa0a108031970d81043304f2883f0168f92dc3ec3403fa0e0010e1490ea74e84c2739e290d800b144004d793c,
0x80d3f742050d0c1f61a0958770eb428d6d034532cc6ace6000870a49fc3a484a8690a0950e87c02d1fa3743c0150ee1f02b8624280389401442e4dc9691f3fd42c7d8682561dc3ad0a1ab3980021c2927f0e92121434323d8ef0a61ea45840a0816cab94b0724b00a00c034754578568784a45d00920e858071fa01a8559300b,
0x8f32341380421801812c8521b2501353e8f805a358020fd1ba3645587802a3ec341d91301d6851ada0635673000438524e92160ed4387b03c00a6c00583b0e86be008f40000e4419db1103dc2a0f323475a1b84e0108600604b21486c9404d4fa3e0168d60083f46e8d91561e00a8770f815c3121401c4a00a21726e4b48f9fe,
0x83e00c1f4408410a63b8050f1090360020d70e61da870431c885e231d401e15e5d1d11203b451a12a1a494209910b268c4d075a14356732299660010e1493f874a883d93b50041d8a235d2f42586907236479000346268001490e87482b2164307987a0f6a1e3d81e00507220cd800b0761d0eb01735f0047a0003b62207b854,
0x81e3323fcc788418c04cf743f1861541f006087414278cc1b0010f291b1ae4a10d00c18a1d8928412622f0c8859346268208660af2e8e8cd132e1b03ad0a1ab398d6d03000870a49d31e8862888630b000c503d60b63807b50f3480d0d08b13c40847a8443cf2e50d00c3cb12d0c8d12464783d0240fe2f8c901e31e210f743f,
0xd05095100278541ec0007991a0f63450c5111f61a0c8859346268208660af2e83ad0a1da28d0900e42f118e8cd132e1b10a8ee3a544114cb31ab398d6d03000870a49fc1e944a2403a00a6c6138391b273c520f2000288008f77ac2843185800616c701a40686845889f1660f4631e20424c8161e79724bc8587f17c6500d992,
0x81e1b0c8cc78842961d4f743f1f80b41f0061f242821d05095100278541f61a0c8859346268208660af2e83ad0a1da28d0900e42f118e8cd132e1b10a8ee3a54403d8d14300310d8441e944914cb31ab398d6d03000870a49fc1ef44c4087c0483b80507f17c3c42419203c3619198f10852c3a9ee87e3f01683e00c3e485043,
0x8440761d07a5121da28d0900e42f1182bcba3a33450a8ee32e1b0208663a5440c88590eb4286ace64532ccd6d03000870a49fca2a0b0998c625e42c1e4ab32806c25b233323fca586018c04c6185507c0186c8480862f4628762622f0d189a3b226114cb3000524201960ac3b01d0f61e34504087c0483b80507f17c3c424192,
0x84e08745c57a16a1e7525a9d3a223d4221e7972868062191a21e81207f17c6480f07d10263c420ee0147ba1f8ed13a4942092b0ee6442c875a148546905712289004a2709a7f28aa299660010e1491ec3c01fd1687e0f8031ef10810e8298e03c13c6619317c3600207e04835c4107d1023b8050f1a283de8987b1a28600621b,
0x80e1e64690b8f14300303c0154364a0778820ee1cc6b0041b34603ad0a42a3482b8914480251384d3f94546ace64532cc0021c2923da8cc7b0f50f87785308001821d1707f4587884809e3302b8914480251384d3f94546ace64532cc0021c2923d86cd180d874807996a0a754721d12b889004a2709a7f28aa299660010e149,
0x843a2e13c2a0f6a3215c48a2401289c269fca2a1d6851a31346442c9250823ec340d59cc8a6598004385268e47b0f50f8778530ae2451200944e134fe51509e1507b5191ab39914cb3000870a4841a360b47e8dd1f24283c0150940203b87309a40c000fa0e81386bd1aa283c00503b0e865c360410cc3b4518f400074a87212,
0x9ada06356730002901587783f4303de8fc463fa1f90b00e0140690987f01234d14cb3000850e800c0eb478318a07ac160019e72a616c700000ac8607b9a5a3a3802d0033480d02c8633422c4503d63c4084f3cb93cb12d0c8d12464783d0240fe2f8c901e0fa204c78841dc028f743f1da2741f00608346c788481b00106bd1a,
0x8b435b40c000400ac850f20f60941343a14ba4206ccc96432a42cd800b25c0b0d78a2262538d6d030004c8cb03ba4006ccc96432a42cd800b25c0b0d78a22625381d00507220ceb0173b23ac262a10eb478cb8ea18804ced8aa2662d07e87518e18006839294008a3c4734b4741e86a42a2b83c8ab1b00106b882186154e8846,
0x8f5088868061e58968646892323c5268e07d1028545704f1983c4240d800835c411d108c356730004381002b0ef07e1ee91cbd346230d7c4e0b000cf39530b6380d24473ae3110a8ae0f22ac6c0041ae2086ace60008702b0ef3a0860f203828f4881a1a116268c461e2042160019e719616c848a29c00ee9019799069445933,
0x8004381002b0ef07f4961c12526c28a701e4a423dc3503c00a0e44184b2147580b8f805a0ee901d91d63d4508fb25465e6404c5421d80a875a3c76c551331683f43a80d07285457079156360020d71047442307ba466b6818d59cc0010e0400ac3bc1f94ba494783a52101a0e4a500228f488260080961a41c8d91e40007bd1f,
0x9af89c7881085800679ca985b1c0692239d19a265c751e5896310099d718848cd20c324c6b6818d59cc0010e0560f88503c0f018c51e930a439d09c5100136002c4f8b314218cd7c4e3c40842c0033ce54c2d8e03cb12cd24473ae310919a428c008a5d243a2118a4d1c0fa2050a8ae0f22ac788481b00106b88235b40c6ace6,
0x8004381002b0efa530b81cc2236002ce986c35e168cb4d1426240ca9721ab398d6d03000138060fc264768e8d280d40f0028f6a420e44184b2147580b8f805a764758fb2540ee9004c5421d80a9970d81d68f1d201e1e45580d0723f43a93316876c550000801590a0d93a852cf21d0a4e290e7427144004d800b13e2cc50863,
0x9921e34ac028391060f4351d602e3d8001d91d63d4508003b43c81d04da541a81e0051ec0001c8831e6468eb017430030ec8eb1ea2841dd2043646c262a132e1b0f25270eb478e900f3a34a0ed8aa2662d07e87501a0e4a500228f498ea8e418e38c2100607f494788480f22ac278cc1b00110a8ae1ae2083e8812934706ace6,
0x8004381002b2142974b8000f50e83dc2a03a00a13a9403d1ec0e4969d001e6c00592e05874c361af0b44c489996a586b6818000183f0991da42485cea0f2a5b29c0587e09b4a8fe446077480e8cd13fe4dc6ace64532ccd6d030000307e1323b48490b8f232d4b00f18f108644b29ee87e1f01203e00c1fc8304317a0002007a,
0x8004381002b214a60078c89653264303e5260f23c4f94491e22f4638e342c0382100642628c1f89d31e4f4a30022974b8a4d1c000870200564283b697d283a149c27a7e1b0010f291b1ae4a10d00c4324684f8a01e54b4ea8e442c0382100642628c1f89d1d802878d2b3b62a8c98c92662d07e87501a0e43dc7b1df4a46ace6,
0x8ec0143c6989d31dc852980efa525268e0d59cc6b6818004381002b5321b87923d1a26446848e14600452c64992a561fc83149a381ee3d8efa527f469214a608a6598d59cc0010e0400ac3c698b210ee1ccd18dc4240386b0043c91e90b9021b21203f9061e002876d2f3424707c8fd28c008a5d2e2934703dc7b1df4a46ace6,
0x80d072528011474fe4c4899969a2654b91d001e754720c71c6108032131460fc4e9b0016356731ada06000a404035c748270eda660310c91a4364a0790001ac0107a8741ee1506c8cc07401427528073088ed8aa2662d07e87501a0e41e8f6294008d800b28e9fcd785a26244ccb4d132a5c8e800f3aa390638e30840181f89d,
0x9b00166bc9e1d319a89804a2512215a990d59cc8a6599ada060010e0401dd4d457214a3c3b8050745423c4240d863c136950f31b20e00283ba4065c7518f108310099ee87e30c2a83e00c10c721d401e746941db1544cc5a0fd0ea31c3000d0720f47b0a314873a13800080748d884e1d852e9a4220710b8ed8aa2662d07e875,
0xa1515c35c410eea6a0245c94600452e9a0eda6613d3f1e50d6280008a314873a139b00167f4269d319a6bc9e2260128944889f16a15a99149a386b681a29966356730004381029b8150ea1fd0900e0ef368001fc0108503c216a6c4183f47a1e00283dc7b342234a5d341db4cca4d1c09e9f8f286b140004518a439d09c4f8b5,
0x8041b21206b8731e00283b0150f245c768a30ea1fc0601a4250d80587e3f90d0d18dc1421acf247a0fe2f8cc8ff32407863013342470c793d186498048b928c008c89800f71eca5cce3e11e4e98661de14c629190814dca4d1c1ab39914cb335b40c0021ca7044c9827f18f1f8cb4d132a5c8e84463aa2bd0b5360f22ac6c004,
0xcd509c020d800b0961a4d7ce21e4000e68bf1ea2645000143264c4f8b33c4084519093ca3702d003344c88eb8c41ef4e826d3d35b40cf3d3b4532cc001473f81602b54010435a9e0001df4fc398d6a780003bd3e20635a9e00009b4f4020d59cc3669c8001ad4f05ba1ca70000f3d3b22c8729c0001ef4e854a1ca700006cd39,
0xc271b34e426d3d0003c4d894ba8405ced8883b231c27008075354258694329ec790003ca1ac7a899140004518a439d09cd800b35e4f11300944a2444f8b50ad5002c8f22540509691f3fc034fe87e014068eb8c4252630048b93f62c0069170f00543a87f09b4f47bd3a35b40d14cb30ef4f80021328f5040b9d918e76c4403a,
0x9aea866845889f1661d43f8f00143b451947a823de9d0d9a728a6598efa7e000e821642678ea24bd0af2e8d189a290008a5d42072364790001ea26450001146290e742736002c3a87f1e0028768a328f5044f8b343264cf3d3b1ef4e8d6d031df4fc001d042678cd754363c63c5c03e00c1ea9584199c64c6484317a28c521ce,
0x91e0f54ac910a8083338c98c924e548000f124852ea34013a6198edbd908145025b232900087800a076288cb85a0ae2451200944e4f07bd3a1b34e514cb31df4fc002160e83b0a31a235e52aa2c013b6f64e986608145025b23290008a588b3480d0d188c0b000c2d9091440042b8911422fd120093993891393c32e1681d8a2,
0x8062960e4cb86c0821981f89d0194790987f01234ce900f1d80283a0153aa2bc789020f23c50b5470ef4f86ace61df4fd0e5380007410a54800228c5209f64073a1383d1ec6c0059afa8a52ea31a31b84949b0a10d6790109e3a8851ea08f00143b4518750fe848070d9a728729c04da7a6b6819e7a763be9f8003a08510b547,
0xc013b62202751a0af2e8e98ee42f118fe8d24295207d868346268ec8981ef4e8f3d3b35b40c6b53c4532cc001d02921d2a50991414207a0003f4034798d93fe5581c2740180680587d2561dc7bd3a4394e077d3f0007f0a4a12011524b01980364c8161951ee4bc968c20260e13a1311783143b14800451c9e8c71c663a40042,
0x85911816c849a2068288009a116227c598571222845f9e2042892191cc9c47949b1ae016492a31b1a843c0050ed13a0f80304199c694458431c86646f1d401e74c77214a9079e9d9ada063be9f8003a052ea65494261fc048d30e9528fe8d2429520001d029352c000f32343d43a21897a0e80283d1ec0e4419b00167580b9af,
0x8693b405c790003b231c7a8990753545000143264c4f8b53c40842b5403ca3702c88c3fa3490a5483ae310a3002297530a4d4b146290e742736002cd7d4d09b4f47bd3a3cf4ecd6d03000740d1d4e118162a01a286815c488a117e892191cc9c47f4691991bc750079d31dc852a414600452ea6149a966b6818003a06bea6803,
0x9d0a9e000cb5542b8742a780044b54c481d0a9e00109d522e4742a780032b544231d0a9e0001fd5002e76c441d918e1380403a9aa12c34a194f63c80009f16a794358f5132159910a086868ea71b00166bea69d71885180114ba98526a59991bc750079fd1a474c77214a901369e8f7a748a6599ada06000e854f01013c4404b,
0x8c709c0201d4d50961a50ca7b1e4000f286b1ea2645000113e2d42b5403ae31026d3d3fb5607bd3a36156451d5c0b355c00147aba290e755b00028eae427361564001ceab63d8d85590000f6ad00b35b40cd7d560006c2ac84d44d554001fdab042113555000166ab85a32d550001afaac02514cb344b54c00226aab344d6d03,
0x80507b5681cd5f0000eab051a09e2203a8d33b405c045493b22607d868290008a58b4265088eb8831ad4f109d523fb560a3d5d35f558cad510000e6af91f258050ff4822561dc1c8d92900087900029622c7a8993480d0500013422349486213e2d509d521ab39877d3f4394e0a3d5d1ef4e851d5c0006882bd5e02e76c441d9,
0x3338a55690815a80056b9ce8729c1e5acc0fea8149ad00002056a00451eae949ad0000a556913468ab38002935a25e857abc6beab1e7a76866b2039abe000d15670d6282b28003cb598008a3ab827eb18001415948d0f2ac40010cd641403cab100013f58c000f7a743d6b08001e55883a03aac00007ad61]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat CF :=
  checkW_sound CF c_K 11 c_P (by decide +kernel)

theorem no_col (col : ℕ → Fin 3) (hcol : ∀ e ∈ E0, col e.1 ≠ col e.2) : False := by
  have hab : col 15 ≠ col 45 := hcol (15, 45) (by decide)
  exact unsat (sat_of_col (fun v => sig (col 15) (col 45) (col v))
    (fun e he h => hcol e he (sig_inj _ _ _ _ hab h))
    (congrArg Fin.val (sig_p _ _)) (congrArg Fin.val (sig_q _ _ hab)))

end PEqualNP.Outside.L_lib_28012

theorem PEqualNP.Outside.L_lib_28012 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 34), (0, 75), (0, 81), (0, 90), (1, 19), (1, 54), (1, 84), (2, 3), (2, 8), (2, 28), (2, 59), (3, 29), (3, 36), (3, 37), (4, 15), (4, 51), (4, 56), (4, 86), (5, 6), (5, 55), (5, 70), (5, 90), (6, 31), (6, 47), (6, 68), (7, 11), (7, 22), (7, 46), (7, 53), (8, 45), (8, 60), (9, 40), (9, 50), (9, 71), (9, 78), (10, 16), (10, 17), (10, 32), (10, 39), (10, 77), (10, 87), (11, 62), (11, 73), (11, 76), (12, 35), (12, 40), (12, 41), (12, 78), (13, 27), (13, 45), (13, 87), (14, 26), (14, 49), (14, 69), (14, 91), (15, 30), (15, 45), (16, 33), (16, 79), (16, 83), (17, 37), (17, 38), (17, 83), (18, 31), (18, 33), (18, 68), (18, 83), (19, 35), (19, 41), (19, 88), (20, 39), (20, 48), (20, 66), (20, 89), (21, 55), (21, 63), (21, 75), (21, 90), (22, 62), (22, 64), (22, 71), (23, 27), (23, 58), (23, 82), (23, 87), (24, 51), (24, 55), (24, 63), (24, 72), (25, 60), (25, 70), (25, 81), (25, 90), (26, 40), (26, 76), (26, 80), (27, 34), (27, 42), (28, 36), (28, 45), (29, 58), (29, 59), (29, 82), (30, 51), (30, 63), (30, 65), (31, 55), (31, 72), (32, 54), (32, 67), (33, 45), (34, 44), (34, 58), (35, 39), (35, 89), (36, 56), (36, 86), (37, 56), (37, 82), (38, 51), (38, 56), (38, 72), (39, 88), (40, 89), (41, 54), (42, 44), (42, 45), (43, 46), (43, 53), (43, 62), (43, 64), (44, 74), (44, 75), (45, 47), (45, 65), (45, 68), (45, 74), (45, 79), (45, 85), (45, 86), (46, 57), (46, 73), (47, 70), (48, 54), (48, 80), (49, 54), (49, 84), (50, 54), (50, 67), (52, 63), (52, 65), (52, 74), (52, 75), (53, 61), (53, 71), (54, 66), (54, 69), (54, 78), (57, 61), (57, 62), (57, 76), (58, 81), (59, 60), (59, 81), (60, 85), (61, 64), (61, 73), (64, 76), (66, 82), (67, 71), (67, 77), (69, 80), (70, 85), (71, 73), (71, 91), (72, 83), (77, 88), (77, 91), (79, 87), (80, 89), (84, 88), (84, 91)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE hcol
  subst hE
  obtain ⟨col, hcol⟩ := hcol
  exact PEqualNP.Outside.L_lib_28012.no_col col hcol
