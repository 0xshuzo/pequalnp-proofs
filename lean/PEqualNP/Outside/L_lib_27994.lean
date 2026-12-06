import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27994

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

def E0 : List (ℕ × ℕ) := [(0, 16), (0, 23), (0, 81), (1, 13), (1, 36), (1, 57), (1, 74), (2, 64), (2, 69), (2, 77), (3, 11), (3, 25), (3, 45), (3, 74), (4, 35), (4, 50), (4, 79), (4, 80), (5, 16), (5, 20), (5, 76), (6, 13), (6, 27), (6, 78), (6, 87), (7, 16), (7, 43), (7, 81), (8, 22), (8, 49), (8, 57), (8, 58), (9, 24), (9, 43), (9, 44), (9, 67), (9, 75), (10, 60), (10, 62), (10, 83), (10, 88), (11, 17), (11, 21), (11, 83), (12, 50), (12, 64), (12, 71), (13, 28), (13, 82), (14, 44), (14, 47), (14, 63), (14, 64), (15, 49), (15, 63), (15, 64), (16, 42), (16, 48), (16, 56), (16, 59), (17, 19), (17, 31), (17, 85), (18, 64), (18, 69), (18, 84), (19, 21), (19, 57), (20, 33), (20, 51), (20, 59), (20, 80), (21, 25), (21, 31), (21, 42), (21, 53), (22, 55), (22, 79), (22, 86), (23, 24), (23, 26), (23, 48), (24, 33), (24, 36), (25, 29), (25, 82), (26, 33), (26, 66), (26, 81), (27, 29), (27, 34), (27, 82), (28, 57), (28, 78), (29, 41), (29, 44), (29, 53), (30, 52), (30, 62), (30, 78), (30, 87), (31, 52), (31, 57), (32, 40), (32, 46), (32, 69), (32, 84), (33, 41), (33, 67), (33, 69), (34, 41), (34, 68), (34, 87), (35, 39), (35, 40), (35, 65), (35, 87), (36, 48), (36, 56), (36, 75), (37, 45), (37, 57), (37, 74), (38, 62), (38, 68), (38, 87), (38, 88), (39, 47), (39, 64), (40, 47), (40, 80), (41, 57), (42, 43), (42, 67), (43, 72), (45, 60), (45, 83), (46, 47), (46, 51), (46, 63), (49, 61), (49, 86), (50, 57), (50, 65), (51, 61), (51, 84), (52, 73), (52, 85), (53, 57), (54, 64), (54, 66), (54, 71), (55, 64), (55, 77), (56, 76), (57, 60), (57, 73), (57, 79), (57, 88), (58, 61), (58, 66), (58, 71), (59, 67), (60, 77), (61, 63), (62, 85), (64, 65), (64, 68), (64, 70), (64, 86), (66, 70), (66, 72), (66, 76), (68, 71), (69, 80), (70, 84), (72, 75), (72, 81), (73, 78), (74, 82), (75, 76), (77, 79), (77, 80), (83, 85)]

def vcl (v : Nat) : List Nat := (List.range 3).map (fun c => 6 * v + 2 * c + 2)

def ecl (e : ℕ × ℕ) : List (List Nat) :=
  (List.range 3).map (fun c => [6 * e.1 + 2 * c + 3, 6 * e.2 + 2 * c + 3])

def CF : List (List Nat) := [[6 * 41 + 2 * 0 + 2], [6 * 57 + 2 * 1 + 2]] ++ ((List.range 89).map vcl ++ E0.flatMap ecl)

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

theorem sat_of_col (col : ℕ → Fin 3) (hcol : ∀ e ∈ E0, col e.1 ≠ col e.2) (hA : (col 41).val = 0) (hB : (col 57).val = 1) :
    FormulaSat CF := by
  refine ⟨asg col, ?_⟩
  intro cl hcl
  rcases List.mem_append.1 hcl with hu | hcl
  · rcases List.mem_cons.1 hu with rfl | hu
    · refine ⟨_, List.mem_singleton_self _, ?_⟩
      rw [lit_pos col 41 0 (by decide), hA]
      rfl
    · rcases List.mem_cons.1 hu with rfl | hu
      · refine ⟨_, List.mem_singleton_self _, ?_⟩
        rw [lit_pos col 57 1 (by decide), hB]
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
0x100085501831e47b699b56c0bf5ad4b1203605418098280401e0dc3b1080700c19148026942b0311f0d4131b0300143d0684c2383e0000f071a472c20034c30443f090170e80002834000251708b0a40e0b854010090e43c2083322006050080881d2a00b6644b188010b04e0840010c440482a08c160b47807c3209c401458c,
0x10008c198b66a57574875000000016925d212e8b54fdb900064001ea0008d0014d2f0005ecc15b47a510f03ad2016ce24d5d61c501360ff67d024cd371c998260b47458215da84f9b11a5d44455c6ac0045d760018a6c972551cd14d91658d05a061810f5719923f5234692b714c95e0b7000ca2a800354007a40061800798fb,
0x17944a76541418a58209c1a877000007ac00738007f160475aa5f55b635470005d2c16359530000d27ec0073d6a30206431051157431ce00c5085144d80ca38246f4e8a14e5bf519da49953441c170d5d2500000000654ae34484000d4000000000000000000000012f814a935d2d001f836593800005fd554e1146b4954114c,
0x14b06e57cc52e55029d8e001ee0016100060401803f9665919a671d82259e2b5fa728000000000000000007b4d300083001ec001974d93175cdb001f9370004584f2cd280015a2f84100086730ab40dc80011223c382645e0016c44d4e3189032dac5650a2810f79d1b000ee5f04974c00001c9775de000cf001943f1c763dbd,
0x11d11c310594ec926d1884c8b1640dd001af3a41b3854f4253c0bcde69c0000000334c2579bb525512780054a02299e35f800805ae3b5fd81c0055d1e740001c000358007c4002b00018cb2158961950b2f49d50ce6001dc6dde81ac004a800391c26cd273694a0015600000000007c1256e0002ece800000001ef205ba464ec,
0x13c40038c006150d7558477c8062c680007c2440029000561e4268004919b4548a1560a5c181001db6d96e509ff001e117da36f9e2141a0001f7000007d800001f5000007d00039c584f47e4397911c001b5e0001fe001a20009f000f3001f30012e2bd623e4003d948488a26845a1f58900177001f20017a1fd6f5c47370093,
0x4ce59cf8460cc61c9b00173394df41d9d21d343dc003e8ea1d9293bc4619cf22e1bc3d1c432000]

noncomputable def c_K : List Nat := unpack 10 c_Kw

def c_P : List Nat := [
0x16900b74ccb68dc3001d4041a0796197d95a14000856187d55a1400077e177d15a140006ee167cd5a140005b6157c95a1400050e147c55a140004c6137c15a1400038e127bcf862c0033e117b8f862c00326107b55a140002fe0f7b0f862c002c60e7ad5a140002b60d7a95a140001de0c7a55a140000d60b7a15a1400002e0a,
0x14e81f7e4cd4fd2d02e0a2b60d6ee162fe0f001f6149d84f1148161d7294572541720b42048029cb371c8371943850b1838002109b8704211d2c125c5208a70601e2058e054f400044210162661b020c54acc3635a202cf2091a53ccf7331e6075e5865a16306e128c72007357c003d1d4788101c1ff8683103d2a04dc474041,
0x126e1c4fd60214ce1b52f8161d02e0a2b60d6ee16001f6149d84f1143061f095f563df94b9100e4481091333c47644007d9141101787818704866fd907c0270501e7cc85064602701326e1c2661b70ca9030267bcd00248414020154832b8322ac827583a05ccf76cf6214ce448396f051300384458f114a86e4f52f45f7d025,
0x138e12001147c9be2662221ca54c0a97e1ee09cb4205f172cb371cb183800299f226e21052013de03589f40946a185f94b86d7dc007da041a04988018704866fd907c0270501e7cc8506460270132661b05e1e70ca9030267bcd00248414020154832b832115922ac821a0617583a1ad6276cf6808146f051805616e4f54e81f,
0x133c16078153f044108474b08229c853ec191809c04c998889b88449881bf35008099f36500d3e8540805134caa0c8af349da0e9d73e5b8145bd3e13e07d3b17c8164c69344bc0e0c187e05874e38480b828ad835bb858bf83c007d8a6149d84f11488c394446244ccf380280581e3946f065cc70818704867c0277bcaa054f4,
0x102e0a6ee16001f6149d84f1be11084898187048670ca97c027030267bcd00248414020154832b8322ac827583a76cf66f0516e4f54e81f4fe247cc85214fb02e0a2b60d6ee16001f6149d84f1be1109d8952c11842208a712620205931a4d12f0388152d305602fe0f001f6110844fe240a0e51bce1189c2061100e5c114913,
0x175cf97ca216e051268136f4f8264f44f81f0501e4ec5f05d912f03811842304ce124d62122627625114a86fcd57d025380287e531394ab065954522338e122fe0f6ee162b60d000a6149f67613c89c83150202b832144842ac82020267583a034a976cf6708186f051704526e4f505a1b4e81f260134fe2426e1c276252b60d,
0x144039455317045244ccf7e0250581e7d4a8054fc11224214fb064604f81f270134ecf56fd33264aa6e0517b82726e216f4f67cd967683a2a08775cfe29532098157c4ad0a47114a2738e126ee16001f60a8a64f1d88a6274f4ac764d714c712e03b0a0152dcfd09c70001f60a8ba29a0d8a0322acd32bcd2140207683a15594,
0x14f81f2a0874edf929532145972d83b098152e5630a4d77622938e1202e0a2fe0f001f60a8ba2993c8b0394553144ccf7e0250581e7d4a8054fc001f6061101162b0a0e51bce1189c2061100e5154c5c11491333df809416079f52a0153f044890853ec191809c04dbf4cc992a8e3848007d93f269ef8a8283946f3846270818,
0x17e88029c6c184834b06b36077830001a08411e2e0c8af348ab34dda0e850081d935c531c428054274c8a421ca965855650ad834000a8a6759f38b4f40501e2601305d91274fb11842212241162b44462380283946f065cc708186fcd402026034fa150207048614cad7c0277be2a126201a4d12f03826e218152d305607cd96,
0x1099ef4cc09351be8bc9b885f38b5154c5f809449881f53dc6959200052056697a0f1d766577220b60ee032b8b92b13c8b0a7368d014cd3364bb3fc2b4d0ad8340b828cf844005e1f6846301bdc2060e40a1c1148e118816079108ac153f044108478b8853ec191809c04c99888e3848007d868121147c89a6fa2f660757ec79,
0x12a89804c9b870853386d4bce3848007da007c09c306330520533603589f80946a185f52a069648007da001b0458c90129a280a0150ad007683a75cf96e0516f4f84f81f765634f4ac2e03b2ed9b5e83c5dc894ed612dcfd09c706ee16001787da0d806310e9db349d935cae0c828054ab34c2765c50080532b4553e9f009c0c,
0x1344bc0e0c18cc9d409db400b42042a055f14d4b336c29404bf83cb1838007d8262da0029e360e9d73e5d958db8144b80edbd3e0bb675bb858002d9da4fe350a0e1354e52adbe061c367114879c1149f209c1686def2a89804c9b870e3848007d9f027044212340a0e1354e52adbe06114879c11481686c458c9c3671f209def,
0x1180497141807817879152ace40a0e135415641be061c32a40c0980921050081c12189b72c532b5f08dc458c877830e38480b828007da00151ee1b2383606a184461086934449358bc0e0848d0c18cc9d215f209c458c8bf83c007da007b86c7c2371084935847360848d06a184458c86d2be04052032b93c07d3f8d53b17c69,
0x18363b341ee8e0500806d2bc5520e04050ae0ca032b8ab2093c8a5d60e9db595d935c531c4ba8a0280542b8e4a78da018c4b73f4271c0ad83400835787da3a07d3d2b93b17e02050bc0e2052bcc14bc6c8e1ef4c13f8d4a421ddb400a9678554d8bf83c007d8b6800a60ae396607573879734681848486c6b3609804c461089d,
0x1889bf350080980d3e89b88454081f38b45134ca7404531c4aa0c828055d73e4af3482b401b8145da8d5bd3e1c31bd3e07ce40a13b5853d2b0e11881559e00050b80ed100e605668bb66d153717a0f16e12d7740d6b22c3e10e03599132c0414ddf68e97973ce8228e77f0b73f4271c00b828ad835bb858e38496d85400108ea,
0x15a4254f4660006541154039534f02174157191ca018de035cd378dd154003687e73862599c78f80941cdd42568400330f0113fd3b0e474001020e9046563d059191cd174e97e0113403181151396817d4e5740645c0ad731c85f4e12a0412d230360a57167c3318c3582c00181284d91a57e3c07819180171489c04dc006099,
0x11f8225906790c110edd10f56865834420096553b415a6001980e1063fe4203de92c9ed4fc9e014060fca123c056948e084915ad260f92337c035a800289ea4908c18e41691b17f9ad7f5620f54668d6168949684006b94a57991900072548e24d3e3700d0e01137cb10f465000da2583a7263f0287b4147d15964234220b169,
0x1258a2710637a83b91809414e0425436c8010c0226d4750bd6c001b64182c7ae454248c9049201d2550895238dc034df1915603953110620006790d65505940d1974206541d000ccff9095515c232cdeb1d507069cc019b4005cb419b3198396a000369021f896289986d9ce716440287d5007b69d66234200b1695a4254f400,
0x1019cb4f1cd2cd520382290d5742c660006392155428dc034df2c5c8009c72d43a91d073746541d000cd65504ff4ec00369021f896289b6739c465649915ea9182d3840036896289b6711060ec63920016d4456cce0718024123d7263f000da408966d9c46543a91d423700d4924137cb123509720022480771cb5254b4000da,
0x147d484d80c308085301b3d21a4e54731c8053d0d7f817748417f4b77eda97452a6a02a1b84a0383182c676ac90544461cd461844c16d4504cb6001d4229e204070311a64d1879324a73ce26dd0c000da4087e258a26619392e3e18d44718023f8337263f59d6d405080edd1658346564971644001021f89628998369b673a4a,
0x174ccb745727901d7703679dd3785aa77e17001e27501f93c243dccc3cce37981d3502d7951035d71001e23d0d80764e0412d5c12b4e1740645e0ad715bc5d4e4005c9281817d934104b5704ad385d0191782b5c56f175395f0045fd0f1604d15c934a56e470238183560492484918250e468162201c5cc594645845cb821dd2,
0x19455542925449c72d4dc0348e0843a044df444916ac3d2e496940391d0005918e2888c6d87e6619540864418da94e457aa410b4e1000a2231b64192418e52005b3199b5751c400990049c93919338800639b6719cf944b5718020ea3d71466414e06c8016d5d4724e46401273a4a64e4b0018e289b61f998655023689694041,
0x128996091025588c3698e2507e95c0672d3c73e515480e71c555550a001b65598e730dd95a545954165034001b6289964088c638941f99895573198004983e18e524951223821245ab2580748ce524c3736a5341cdd19507400333fd3b001642518e2888c6d87e6619540a54019cb4f1cd2cd520382290d5742c6600063949cf,
0x1860003a97610e5a145bd3d9b93d5da0e93a07dd958d3d2b1bb858004f9d62e659080532b4554d9f009c2a055ef4c0274c8a421ca9758d214cd152429754cf84400141f229a0f96106728067100273e5171cb50e8110e53e24807724b125d113780d37656734b30882c085a71e80a1f47632803334ba0f5746625532610001b6,
0x15b6150002a2e8ea29843974201548314c712b8320a0152ac8209cfe75a592e03b2dc885da5a108431065b3adad2ecff0ad348404783e5829cdb2c8814fd607cc852d50230038270132f5932658e200a726e1c2b60d2c60e2fe0f000502083e83084972307dd375e494002111065b228e7800e973e12529780f2177fd7b6b215,
0x10600045014709f2269be9781327485264f47c8270501e7c48605c527001870ca9030267bcd0024841402026e1c1548314c71214ce2b8320a015300382ac8209cfe2f45f6fcd575a594e81f380284fd2d394ab06595810144503980d6644cb07da2c4f4ac2e03b445ae804892dc885a84b5da5a5bd4b02e0a2b60d2fe0f38e12,
0x12acd309d972b60d001d60a8519802014cad154fa7c027030267bd33024d46fa5e26e21144d37ce2d2a83275cf92bcd26e05176a356f4f870c6f4f81f390284ed61384620556780014440398159a80d6644cb05e83c7da2c5e5d74f4ac2e03b02e0a2b60d6ee1638e120002a2e8a65d9142da5f180180789c04c1714899889c0,
0x10020a2192998c770751007e4f7901d001d4069e678a6259200050688be05334494ba03451f8095788c1f72c1120e5153711159d6e12c14079f544d6b22c17148191803e10c43975c00609c04c4196ceb6b4bb3fdbf4cc992aa1011dee09e0f9609b885f38b4519816d85400759c20a9f0830a69843a76cd2764d72b8320a015,
0x128e66034db254dd429c400954039c939157399ce019cd2cc220b153110211a06200067990031e1e803deb1d5c711400090de728907b0646d665019cf391cd15dc800954039c5255532f0da034dd509240f9235348c0848f694040fd5742d275cc076bc00379ca241c6008679901c2250e22cbb820350d82981d6e0cd4c0d60b,
0x123ca0014a39987b69c200b1672fd0141c2f168236c0052f864000396a063111c400952039c9391573982525cc9840001989e6c894551c673e6703deb1d5e91e5b40042c089b73a03150d080250569907258fe0cc3a045035383d5d1980d19550564235697607e0299739c7d1d8ca00ded454cd2f4c9840006c8380b9005987a,
0x16d0010b0226dce90c4c07b00f7a4780083f0bc5a014be1900001c7a18e41240212350924807664ba25c981fc69330037ac4e32c4023c8f280053261000066279b236894491ce28a680cd030b8ff9090802507069053a9b40042c089b73a431301ec03de91e0020fc071e8900848d4249201d992e897260cc00deb138cb1008f,
0x12201c7549a22d1a780367766974d190403103d776800b694eb3dd4f3180830d187e8177f4b76a02a6ac90634995444604cb677e17001a6689e27f886311879a86b62c6a625763582d4b8c2354e34cd75365b13c824078773d4c1075107901d79d17750417457206d164c613001e2630f6749dd9a4094242e41c1a414ea40a4a,
0x1435dc0d94e06de1469515ec8a0708943a080d6071ed4d1b0ed5446f171820bd879a91f6ccc5310875e918058320a5ff51d1b30e0b5e437231380312c04185809371652b1c85e0ad729351746c5d4e5df85c3582c00699a24d1e24a0605f66c16cf1804ef6c92008cd60b51d540d538c00478ec360f39ac1b5357853c4874041,
0x1709d60aa6e0bd8724183171aa0a86e12985765a92dc71470735f058135fc05da402c5b549ff51c5724dfb461a11b580011380311c08cc20217f1cd371611f6ccc531000699a24d17c319204666d12871470735f1fc05da402dfb461a11b4c2020c753cf6090f39acd96c41e1dcf53041d441e4075e745dd4105d15c81b459d3,
0x1454dc10d4b3582d5b84b355535adda06a627404138e1202e0a33e115b615000d8799e2749d49c886700187c2610020c0a8a6759be70a719b9c32a4553e8008382a7580d9c23a7dd375e494100430fd7e8494a85d7d3aa3b85618000428366f14cd1368d3364a69861011e0d1c026055f12b4291c45208051980cf8440083854,
0x18304783e587ce2d14660001d60aa105e8a69d25d29cda10843340531065b3adad34cd92ecff33e110003e0aa119cd641a22f80014814cd1252e80d147e0255e2307dcb04483944462380283946f70a716fcd4020260367026e217ce2d75d992da5f7d5135dd0329cda0f843340531065b34cd92ecff0ad34840478366f83ddb,
0x1404a69d1f95517b6b0bf83cb183800441d60aa1010e77061c3671c1149f209c16079ef2a8153d09804c9b9d5bf354e00a0e52ac19655140e5132c047810e384800441f0271f79d842114fc124d60501e2121c05e03000460609b9d414804898152d5d83c4fa595e5d780d662e03b7da282ed657683a764d70a0152dcfd09c70,
0x18384710e778347075cfe098150003e44028840e64ea040aa790117d9357f43d2998c581360b19c611305b51400159805c88661e780ecb7220bb675760f13e07d794513d2ba02052052bc6c1846b3613b17c6934446108bc0e049358c18cc848d2013dc452a1f4095f79d8b95fe0e11c9d40a0d1c0b420426055f14d4b336c29,
0x12ccdb0a5012fe0f1de0c50e1433e112c60e0003e4419c7d86a208a79f04310d54104947e0255e03c7d4f75ed9b800142e83b80cae2e4ac4f01f4fe355de7a0003e7d93a811da2da7b2b93c07e020513f8d601224b7220004ea04769779e81f4f4ae4fd9d808142e83b804892dc885d83c5ed1d3a88a5e4943a4ec2e57f10043,
0x10003e671f62982b9f8af1b23881014804f77d0257e5541084380d14104940003e7d8547b9799f4257d4f77e554800141084380d14104945e03c5ed1d3a88a3a4ec83847834fd2da7b5de7a76d000aa79814af1b0614ec5f1a5ce2f0381d198304ce1e5cd210a739d56205c86691e501ca844d967d55515c9348532d081344da,
0x1a04d07ba7d14020154832b8322ac8214c7175a770a0155e23a10a6f09c708304783e7f846730ae7e2b60d0003e4419c7d8a6a00872a5d6295323485309815345490a5d533e11000a60aa0f9fe39804892dc885d83c5ed1d3a88a39d566691e67d55348533a4ec34549838478363a5e67d7bd3029087845342a59e1553633e11,
0x110e0533443551f8095f52a044a0a0358847360000f9f67c09c5e86ba0cd61204221234001f67c09c11844a0842124d611cd8212341a861116321b4af8127a4ec5f1a4d12f03876d65306332e83b804892dc885d83c5ed1d3a88a5e4943a4ec2e57f100438384710e778347075cfe098152fe0f0003e441f60a1f0272103982a,
0x19bceb474436b17aa11db400554d82aa04e75599a47a113659f5549d408d214cb4205f14d4d1368b336c29404a6a00b1838cf844004419c0f9f6a145f4ea7a2f0385d83c814af3052f5e67d1b0617bcaa1a592260131128226dc611d2c20a7c1ae837c53529a802fe0f0003e4419c7d89c151da5ea840f177225792520005040,
0x19d9f12b4291c45208051a2055a1ca7a19bf354e00a0e52ad140e44210d132c0414ddf6a14e384800671100fa89215f209c9c9d9f1219c0061c32a40c099ef340092100b82800441f76f851a20822a83275a77846732bc830ad362b60d0003e44043156874089c9d8b4205f14d4b336cb183800441f729e863b20e11ce822a0d,
0x136ca6960b2205f3214b5408b18380083c502768c105d5269d3435e00d94e06ddd3b54d749df85c00541d021e8ba259d55d840bd879e0873b5116b83f22ddc0d96a12de12696f601d49c9d332d73165e407536031e31253526ddf85d6d85400361e615938601821ee8a3f826055d69de119cc2b678a821ca54c1ee09df32149c,
0x11f4760007a279b2729020e0de32e9103deb5b1e91e02e088029903147c66a3d55428dc034db255c400800279b2728de25024241ec191c80b1c6a402c08cb308468730061880073e670009e6c9ca25024191c655066a3c110f5740ec9666034418096553b415a600038659083fe8e999672fd0141c2f168001e9b20e0a31968d,
0x150895238dc03400279b2378a2199ce36a9303ded3a5e91e5b60042c089b50682f3bd06908fe0cd01421960d1955056490c3147c006c9020e07e660227a867a480724c3725cb93680d0f011374550ecb571a900b4ea4100941cdd400333fe8e724ee424e86d8016d6651968d7b515244c509581288051f80a65ce7284402545d,
0x1014be001b24083849998239ea1969699dc715495238dc034db2f1520395541064000631a0200b1573982525dcea5067a49eb13823158a00147c029992e8a32f4972607f1a4cc00ccba44c984000279b2729021e83837a950443d1943b2d1c80089401dc5254930dcdaa4dc7379cc01800279b272838378962886673a949a125,
0x1174ca00ccd1a47ea5d571912727097444dea54c9840006c9ca2787a40838a60067345773c975500e0902c54c4408468188001969619e927ac4e23c8f28005664ba28cbd3300332c7608c561f00a326100007a279b2729020e1265587ea5c787a00f0083f7b4e901c7a6d801240216d41a2354d41a424883e3f833494c640507,
0x12f491315b6004a2015b51d4a11382f5b0c9840001e89e6c9ca0e066401eba682123d12235094903e2480749c9c25d11000902512237e990cd01374ffa3906025093a1053a9b60042c089b51d42f5b1ea03de91e0020fc3147c076bc660006337d220f925448056948e08465a35ed454913148d424a20149201d9739ca110095,
0x13680d0f011374550ecb571a90724ee6d8016d665095811f80a2545d1f476328031968d7b515334bd244c5326100007a279b2728383782c28e9b2e49601c3c044930dc3b2d4da035c6a40dfa64dd4295403957399ce019cd2cc220b0256047e029531112337c2d384211a0951747d50062000ca00dc93b96699865a35ed454cd,
0x128e8d494c60bc5a014be0007a279b20e1087a9261969e99dc715495238dc034db2f15203957399cea5097260cc00ccb100a0014a3a35554106400063a70c984000279b2728381e86637a9d0b02525c23159cea507c028972607f1a4cc00ccb100a0014a3a6c2d384211a0c9840001e89e6c9ca0e06637863a700724c3725cb9,
0x137ea0314a201490a64a110095174ca00ccd1a47e0287d158220b02525dce019cd15d54039531112337c211a06200065a795719127270dea75eba690177482971090b885770670c102a60c9840001e83e8309e6c9ca14038a7c0941c1a414ea6d0010b0226dce90c4c07b00f7a4780083f01c7a2402123c8f2354d280054883e,
0x1494c60bc5a014be001b2729047108e7a92254865a84212354d2447a4883e0183f494c6014be1900019d1f0c0220b47900c7818c687a00f0802c0bcef7ac4e08c5641809280051f00a094977b4e9424e828cbd1fc69738066d80133003734de6d44532c5d23d587180225007724b149c9c25d11326100007a279b272892411c4,
0x13bde803d06025ed3a5093a1b6005b5115c6009c9391ce019cd15d540395742c3147c6600065a85532f123394da034dd2389401c97260cc00deb138cb1008f23cc9840006c9ca24904710de188a1a8943420090c02241c1a0b4796d0017a00f6dcee7b53f720020183f71cde00db4730062302173ce62456b5580e4983e55504,
0x124904710de18aa603957399532f1ce018da035cd378dd15400728de551c7a94787a00f00a647ac7571c456d0016dea349d730c51f01daf001b272904710de241ec19ea46d08c084020fc8f44805609240f9ea03d23395e91e4da0342c088dd1542f3bdc600906025c93b9093a000411c4378907b0060c1266dea30882d1e42f,
0x137ea0715a8654744152024d3e0007a279b272839aa1b55a08d6603459d4065d081f00a400331fd8140c2e0902c4200908cb341c1a730066d00173ce46dcee0007a6c9ca41194080fe591c9a9c220b4790c5437a00f420097ac7541c1a6d0016dcee7200271ea5555040bc5a1900019ea47b515244c528805286a20009e6c9ca,
0x1798563b1806087a0f99daae627549a78d86780367428b774ed77e17001e65401a21eaa6140c098dea7409210670c050a7d02a6039aa1cb611b360c9f5640b828001e83e8318faa56d5988d658345a5d86654e1f80a408331f456404dd0882c4180909497424e8738066d801734de6d44571802726a7596053fd440846818aa6,
0x110e0d9bc4352d152ad6e12ce40a1f563d6b6b8e11881559d10a24e38496d854cf844bf83c000f99cab05e648125883d6464057c630c8290dc8c4b0105844f4a6635ca7821eaa63ea94ad381782b835b606d53175393502d5f00435db25fd0f3b85b1604d82c675444652c9e3c49d1844c16d456182f6bcf0615570d60b000d8,
0x17d1148320eabd1e66d5667d553988a348533a4ec3454933e11000ea6720fabaac676ab001e6158ec601823607a0faad04c9d1809986c18078178789b870458c8853386d4bcc00e0bd17d3a9e9db594ba0ee01224b7221760f17b474ea228e75599a4799f554d214ce93b0d1524b95fe053360e11df80961196df74dd7925040,
0x18366f3ad7d454dc10d4b8594a5b84b84d7e7d5135dd035ac8b0faad5b615856180d60b02e0a32610000563b180798d86087aac164800141a22f80d14814cd1252e5e2307e0257dcb04483944462380283946f70a716fcd40202626e21036707ce2d75d992da5f29cda3405334cd92ecff0ad348404738e1202e0a33e1100176,
0x15500e54c4448cdf08468188001969e7ae9a405dd208a72058e260132768c144840202655c6449c9c0358526e1c37a9d4242e215dc19c3040a980e6a872d846cd8327d596381264c5e5883d6464057c630c8290dc8c4b0105844f4ac724a6635ca7821eaa82c675444652c9e6182f06d536bcf0615573502d672ae35ddb83aaf,
0x182cc984000319e64e00e1b946531a68187a6b81a752b3019cd15dcf25d54038240b153110211a06200065a795719127270dea75eb139090b8670c0a001502a6039aa1cb611b360c9f564001e8a20898facab01ee8a000d8798563b13860182ac4c52880524299284402545d32803334691f80a1f4560882c094977380673457,
0x10d60b5e6094392c040880712b1c929530875e972064320a575784376e1620f55f781ac691b177d4a68d6168949685900498fac993779711f1aa0a93403023159a92dd374847c029fc05ca32f47f1a5fb461ff57ccc00cc202072128cb6dcc54ac71569a202c8b5eda57115006c120c54f43411465d2105d1619a131de298835,
0x1315b91c51c7f0177fcf16a82a6a47f6401264c5e7eca15883d4d00c5844f4dc595ca4d5f0045fc6e1782b184a04b0104ac7e57c634a663820350c82982c9f0dcbb63ea92281c0fc8b2244868cc85a84b5381b21eaa040315bd805447d04d22752b3835b606d530d60b5b615000c6799386000e1706e5194c69a061e9ae356b4,
0x1819f544d7740d6b22d9e4783eab16d854006699cae05608ab21f00a28cbd1fc693300332eb637a9d19c3040a980e6a872d846cd8327d59326100007a63eb737c6200122a6465a3491314a2014a110095174001e89e6c838198df32eb602da11b5a55f0c202072128c56e471470003186e689fdad40b6846d6957c308081c84a,
0x10d60b27c8a070891214e06d511f573165d498936031e31253526c00799386005c53206068861eeba0117f1b97d9345e0ac612812c0412b1f92998e080d60b27c8a070891214e06c87aa9511f573165d498936031e31253526c7aad01b54c00319e64e1800385c1b946531a6819ae356b9abe0d9bd153720fab8439696e12ceb,
0x106c100c5511f413489d4acd8fadc7bae8873b5dc0d9e16a81e1dc1b6252e309336218c1ad8b1a81d5c4d60b4d5ae5af3c19cae2071eda728d9b78d8948d4d1b1473c86f1705d2880f32582ac5812493930d1a0591761ced7885724c3582ddf85d3184c00318d879918476bb0117f1b97d9345e0ac612812c0412b1f92998e08,
0x1aa8100c5511f413489d4acc1b6252e309336218c1ad8b1a8d60b4d5ae58fadc3582d3184c00318d87980e1706e5194c621a6819806b87a4e2bc0a9a91fdab3c590049fe05d93179fb285620f5340316113d37165729357c0117f1b85e0ac612812c0412b1f95f18d2998e080d4320a60b27c372ec8a071fdad489121a33214e,
0x131da5490c4021e2074cc00cc32e1e5790cb1d9160587c0291b30c7f29138af0c984000318d8799180385c1b9465318869a06601ae1eabd0a9a91fdab3c590049fe05d93179fb285620f5340316113d37165729357c0117f1b85e0ac612812c0412b1f95f18d2998e080d4320a60b27c372ec8a071fdad489121a33214e06c87,
0x1136071eda728d9b78d8948d4d1b1473c86f1705d288574940f32400318d87991816183afc2b17c6e184a05f8044b0105f51b4ac7e458164a6638203546cc382c9f4e2ba2281c21ced06d1622448770365381b7849a5447d7527274ccb7901d78c491eabd77e17000d8799180385c1b9465318869a06319806babe02da34ada1,
0x16a82a1bab56a4b77f2c169ec264c5e5883d5844f5ca4d000c6789a2611ae4a15e1817db0e4052c9e640126182f63d8a60ca3001846b95e649a7b082a6a47f6acf1640127f81763eb77eca11ec9b4d26c001e2689281817d649fc69ac19c9d332dd5269e4075e00d9e356ddd459df85c00361e606ec0af9af3c1815499cae05a,
0x128857495820bd87b15fdb1000318d8481e668988611ae578605d17c69ac60f5631796113d92049720658fadd711f07b26d349b518aed1c08d1f294ee16ced498d40b4d71a98a1ad919018d2654b278f127400318d8481e6689886b95e5d17c69987b142f61c9060c5c6a82a1bab56a4b7000c668984699fdb102f61c9060c5c,
0x14f466000652fd66235696d59895400638a26d87e590946588c4906240ac9375000cd06948ff51000289b62310249063b200724c3725dab3680d240213754223d1200094230de496c7049911fd93179a80a9620f5ab3c56113dfe05d720658faddfb285711f07b26d349b518aed1c08d1f570581345b549800117f1b85e0ac5d,
0x15a9c92c557190006d9ce251e8420df18ecc15dcc01954039cb41953111c49206200107258674f43a0442495c394f8db7949201c0809957190974440d614deb1d24b28652fd66235696d43d5d1989540b82800638a26d9ce1f9642519623102b2ec918ec80018e289b61f9642519623102492ca394da95d220f95742d275cc25,
0x10c0220b4ea41009001b67a1080b906b38220c4c00b4ea7b00f410097ac7541c1a6d0016cc667100271e3e59cbf0bc5a1900018ecc36de502026724b10358502e0a001b67387e251e81990837ecd02505381073bdb20042e089b511431301c6009ec03dc5419eb609ca018040fdcd15c071e95403890a65531112337c2d38403,
0x13502d5c01935c6a5cc4f6286b5803d634993c49d73ce26dd0c58c5e28d276182f64ac263d8a60ca369ac65f6c35d570184a032610000c636120799e21f1a2621846b9285792db423e36c377180224807714667246525cb96c8010f0116d41a0ec9641ace59cbf0bc5a19000001b67387e251e8199080e062b3c0f7b4c07ae45,
0x1318d8481e67887c68886621846b88bb440d3745536c377180224807714667246525cb96c8010f0116d41a0ec9641a5218acf496c737ecd0e474650346654e4242e19c3040acb7a4b2234ca2780565ce7284402545d3280359505335241e80a6900b1fca46846d4e00c308084dc58314c4462bb4702347ca53b85b3b5264d47c,
0x14159739ca1100951747a028ca00c7f290cd491cf389b7430a349d38031a402d92b098f629351f1a11b5a6b1970064c20217515137160c5311809e118aec5724d1c08d1f294ee16ced498d40b4d71a98a1ad7db0d8d264f127461131860bd831ee060d6091f9731c92a0412db415f18d2998c320a60b27c372ecc98403582c00,
0x173903b4d04190005500e54d3c18ecc55c64728063780d734de3745536c377180224807714667246525cb96c8010f0116d41a0ec96000946d9e8738664203841ed2034dd154db0ddc60089201dc5199c9194972e5b20043c045b50683b2590694862b3c391d125b1d940d0dfb3599539090b8670c102b2de92c88d3289e01565,
0x1000d8799823b05646ed641564b2c7a0287f29138b5103b4dcf38963178a349c00361e61f182181283b0564d894659b62318e7a193b544f5803d5c81957e3c5d45446c925c47c602b14d00c000d879982181283b0564d9624e2d4b1d24948dfb3062000651682eb3907b48391d1940d199539090b8670c000251966d88c7a0a2,
0x1308085fc734dc58314c4462bb15c934702347ca53b85b3b5263502d35c6a4a6636286b82c67634993c49d1844c6182f60c6c5301b53c482201c22ed16bcf06155762576672ac4b8c20fc8b4cd755a84b21eaa078775bd805447d68dc31f5e407510752627901d06ec0326104c6135b615000c636120799e2b5eb1604924e4c3,
0x1025073bc2e08831301ec03deb608040fd531102d384035a8006d9ce7a03a3700642063b66c74925241ed237ecd18acf4242e19c3040a4a36c370e53e24807000a26d9ce1f8966608c7a094b62d57a4b2234ca278056dd0c28d2764ac263d8a69ac65d454600045f6c357e3c46ed665ce7284402545d32803335246900b6846d,
0x1234ca000a26d9ce1f822598966609fb70067345772dd05500e0802c55d0b0953d001ce0895219edb009c5199c78f9c98fdb2004db395b5069220f906b39253182f1686400063b65090b8670c0006d9ce1f966259e80e8dc0192640eda0395515d57191cc018de035cb418db255c4009c7115c9195b40043c045b33803948104,
0x13748e0ecb4250077149524c373fd44001b673896661ea18cdbb7d3f01ad97b00f001b6739ea18c3a371087a2de0d197421951d1000cc38045030b83d5a000660fe0e909b7474650340e01165d080f56840033422d93fd441880019edb194c64903e54cbc48ce536a4a40eda49d6b01c7a240213748e23d580ecb4252d87a4b2,
0x192800289b67387e59896660627a0dab88220c4c00bcef7b00f418097a528414e06cae04242e40a4a36edf19edb54c440b4e1000a26d9ce1f82225998279ea18ee1019cb419cd15dc400954039c92c557191c7114dea4db400400289b67389e54866369b2b80110f4650e520720024100971c4541c1a6d0016cd287a2de426dd,
0x150d0548030088380442f1683d194640003b2d1c800867b6c9401dc5255532f0930dc0073822258620b106718dbb90212456b235b44983e0083f494c6014be1900019edb54cbc48ce536ae201d3f7b00f000a26d9ce1f822598966608e7a8627a2e3199c4009b2005c98fdb50683b25906b382f16864001090b8670c1c78f902,
0x17885724d8fade158616d85400318d87987a609281811db9a9e0e52049c9c4100937a93190004242e19c3040a4a36ee471c4541c1a6d0016cd280b4797a2e318ee17ac4e23c8f2800527edc664ba25c983300359d4032c7608c561f00a1fca44e2d473ce26dd0c58c5e28d2732610000d87987a60928180563b13664ee502509,
0x1b9c006bee955d9cb9c00616e8aba0eabe0d9bceb5f5153704352e165296e12e135f9f544d7740d6b22c3eab2158616d85400672e7aba0eabceb5f515372165296e12e135f9f544d7740d6b22c3eab19d3c1ae9019004993b960d6d8d40b4d76c8ee16d4b278f1275860bd85764581345b5495f8f13716180ac11bb5918aeced,
0x106ec06ac90634995444652c9e3c49d1844c0d60b6bee90019261cf64a1e6362ec3092f5d9335d5881ac1e1dd8b1a81d5c53184c006301a35eeb3092f5d9335d5881ac1e1dd8b1a81d5c4d60b4d5498ec16cef2951e08d1db992998c7b12487aa9e2b5c1bb01e7331216e8d94a4c753d3184c00608603c1506320a3deea3c19c,
0x121eaa6ac905444652c9e1844c0d60b6bee90019261cf64a1e60781abb480318087f81730cb87f521458164da3c46c9148023474934647315a785f804604545d0195f64d5cc724a8104b48c0d8297edbb5c59f0cc636982a57a406a47f6401263eb71ec497881d794c1314a647ca53d0243b85b3cce33b5263502d35eeb21eaa,
0x1bb1df85c00649873d928741e6bbc104ac7e4b48c820350d82981de60cd7a0d60b0020a4a087bb880318087f81730cb87f521458164da3c46c9148023474934647315a785f804604545d0195f64d5cc724a8104b48c0d8297edbb5c59f0cc636982a57a406a47f47d48314a6640123d02463eb73cd5d1ec497881d7951007077,
0x130cb845816466f11844c6bee9616e80019261d2822972750101c0c47e9e246af21f1700653493175151a7b09800115f8f17f1cd371617d93461131afba585ba000649874a08a5c9d404070311e246919bc4243d5483cd8d47823308084849131d5e000f63111c46ef0105d332dd5269e4075e00d9e356ddd4581abb41f6c4d8,
0x11f00a63eb71ec4978af246ef37eda91b84a3152b1c55a6880b6857703831045197484175517694f31fdbc79aef745785301b5cc7253c484a8102201c4b48c22cbb5444652c9e1cd461844c04cb66bee90019261cf64a0860def424c569e11cbc1812480061cf6219723111bbcd214da3c7f01757ac27fc8069a4c318084d53a,
0x122d1a78036776f707e4f5444604cb677e170019261cf64a086789a2752f85dda002c0e0c5a53cc11465e6bb5d29a41b4598d264132d800649873d928789a2079ddbdc4a1bda91c55a7e81768a6a7fef51cd4600187219a67f1347891a312f605919161172e136030c20213951cc7200004d11a311ffbd63c57a404de0764012,
0x13d9e2688c446efb1653603172bcd3930d1abd8c54ada2be1d5be5e31253526c7aaddfd2dd8e049a80a991901a7b095f18c320a437bd087bba0b19dab2414b279afba585ba03582c00649873d928be9da742ef5a84b79d175bd805b6150019261cf64a1d5be577038316800b04519694f37484179aef745785301b53c482201c,
0x11b46f631a002da5bf5fbbf11bbec00648726a8f65c1625f9e2688c4bf8243d4c13cd8d7901d3080879cf331ceb000f6788c4696fd0591746d191617c011360318115139681740657313d600f55f6f58e049911fda80a9a76ed3528400649aa5c1625f91a7eefc075e73cde5305a402cf4091a11b4f3540c20211cbc0c757800,
0x1298c4bf9a3320100c5e36180f4a97f1b9636e1d0a2c5e0ac360a48698d716fc5d6f83353128be8f7baa0b19dab2418d26551118f127473518611305b514132d9860bc3582d85ba00064982c00195cc595d4544d80c600044e5475f51b4d53a7f817458167eefc001926a9705897e461fc46aff05dff201fd470c602070128c3,
0x147550354e33c8243df024c613000ec620f43192078b03b5de7330d94a40031920788f7c0a7279ccc365293d8247549a3cd5078d8678036470237428b774ed47d5c74d1921a631604d0403182c675444616d4504cb677e170000e158f44812961f0113457700595717c0111e08d81249212451abfd1d540f2091fd6e519310f5,
0x11684d3bca51655c77e174c61300056170ec53188818f45f0d47891fc195c162bf4782379ccc485ba3652931d4f001834611c3df05af9e7330d94a4f6090f3575e2c0d8124921244c7579afba4000385c1b8ec5194c621a6818f44611bc11884c8c26306b4bd8962c6a0687707dd33582d0764e79ad7365c13c05b3bca547823,
0x182000171724b181c25a352ddf525a16c1a4640126b5e063dbd6bee9001925195fc226974d0d770365381b7851a5457b77e170014c3d9e26308bc1c104ac7e4a6638203582c9f2281c224485381b21ced5447d770367524f785aa0787706d894b8c24cd884b4a06306b1802b62c6a17c6e3582d0764e5f804365c1605523c05b,
0x11706e3b14c622065c934788d9c355f7f8171c84a7ed181c55a3080868afb7f521314a64d80c3d3034e4c34849131d5e0006e3b1884d1e23d91bc301c2250e21eee820354a5bf82d795c0194b3095d4540005c8197222981c2c0c4e5a04dc585d019460165c56f45d1b001724d11a5f70a041296fd2b4e1700645e0ad7515061,
0x17981d794c13d0243ce6b47f0e46f0c3670d000561706e3b14c622065c9347897c3db10105d15c9d3435dc0d94e06de1469515eddf85c00531d422f0f38cf2090d4c18f5520001585c3b14c622067897c3d91fc382347587485c2458161684d464731650f5f8045f70a46f0c6070b47ca522f073b85b635e73dd293c5c100056,
0x122b0b1fca4600044e00c5fc734dc58326100000e1714c819724d17c1e9a046714c40f7c44001585c1b8ec53188819724d17c78b13c297cc411bc30f7c45e31253526c7aadd8e049916897313c00648561706e3b14c6220658712c09216e8c753c00788f7c442347587485c2458161684d464731650f5f8046070b22f0f75517,
0x15c01981c7b69ca3625235346c51cf23b5511bc5c174a215d2503cc960b00001925d172c5b0f22b0b7552260004048315fd0f044c81604d6880b16dc2694eb480233180847d48314a63d0243df054758730cb881c7b5346c174a215d2503cc9001835c97c3c9a046117c540b68cc869524040313300304d2232c767530f1f00a,
0x1288574940f32582c003582c0064b180313528539291fa05c7e029ff3c47d1d9aa0a8ca00dfdad5a91fccd490c73ad90049a402d8fadda131c7b124c9840006486e69936689e3c5d187e817308087f521314a64d80c3d3044e4c331d5e4681645f15467147fcf16a82a6a47f6401263eb7684c73cd5d1ec4978b135f56f4d47c,
0x177992c60006af1b17992c600058f1a49d92c600028f190591746d1bc117cc19196cd1e9acd538cf2090f5304d979de40758cc1cf7c45e3c5da3320100c5e745c13489d4c3c8a0708943a080d60b5e52c041371652b1c972c5929530875e8320a575784376e1620f561c495fc22071eda728d8948d4d1b1473c8ed5446f1705d,
0x101056c0581249212451a05919310f5298005f92945987038c5c806d6800b30808696fd3171e68d5a1c04a31c801cd5f7f8177f4b76a02a69ca3625235346c51cf23b5511bc5c03cc93df116af1b0005c819e2459fa60f1f0591bc1119310f529800172064580e1b8ec5194c621a63171e38992c600073f1d43192c60006df1c,
0x14a02d1e5e8b8c63b85eb1388f23ca00149fb71992e897260cc00d67500cb1d8231587c028c9841b7c70a3c65cfc74001f87ac88177fc807f51c318081c04a30c6d1bd8c6800b696fd3172068cc80403103d2a7428b21a6382c67544461cd4604cb66182f60f1f7eca145d3a3df1181d6e175be616e80017e4a5e24d7217017c,
0x124c3736b2371c4541c1a23c8f6d001280056cd2827cb20b47900c7873f1d6df1c28f190007e59096660627a7240848d534911e9220f8060fd2727125318052f8dea4c64000670c102929cfc74a3c65b7c70001f896660620089e6c88e36b23a78394812727104024dea4c64001090b8670c102928dbb91c711507069b4005b3,
0x1138a0015eab8c9fb71672fc236c06400067c948f5603b2d09401dc5254930dde9c90a3c65cfc75b7c70001f96425998188dbc9845718026d001724656cce00f0114123d0e4746503465d6d5988d5a56940c306df1c00164661c40e867c956d658345988d654745a5690e011198000f4650ecb4195b0720022500708ae471495,
0x1ca553111cfc75b7c70a3c64001f8966606336866421e8caa4841c960eb2828f196df1c0006336908259e8713293288c0849e0148f560911e8a113894b3006b65eab78de034dd155c6009c98fca3c65cfc75b7c700025863369087a1c40eb28000652fc670c166b8902928dbc99e9c90a3c65b7c71cfc7400590961f99818b27,
0x16387ecbb2c664ba25c980007e590cdcb421234ca2447a278050183f23d582844e01582250077aadf24c3736b2b00d6a18b276df1c73f1d28f19001641f8966632cb81b34a09f2c9e8ca9090b8670c10292953111cfc75b7c70a3c64001f8966606336b2bb64dd2383b2d0074fc94b61ec03c8d329eb1d49eb81b4005b3199c4,
0x106d5b78b211ec9b68db74d00c3280379dbc4e4a4334691fb2e81d6e4a0104b48c22cbb0d82963dbd0cc635783d5fe095844f4dc594ac726bee9616e8326100d60b58f1a00173cc26321eaa82c6754446001297981a61f2fb4d02b2de92c88d3289e0159739ca110095174ca00ccdcb5654147ac88a3c65cfc75b7c70c984000,
0x1c46071ed8948d4d1b0ed5446f1705d2885749573cc00060de2ccf1f7eca145d3a81c7b174a20018378935cc8482201c5381b21eaa5447d752b331ceb6900b684c71ec4906d5b6bee900138799a20386e5194c69a06229e3cc4482201c5381b21eaa5447d752b369ca35346c51cf21bc5c03cc96082f61f2f31ceb6900b684c7,
0x1aa929cbda131cf35741b56d511186113173cc0004e1e6689873d9e3cd41645f1546c9246714600044d47c5fc6e5c0195f64d1782b5d570184a04b0104ac7e4a54c820350c82982c9f0dcbb22b31684c73cd5d1ec4978b3381c7b69ca35346c51cf21bc5c174a203cc95cf300d60b00138799a260f34c291bc317cc4d35cc8f7,
0x1c857c0117f1b981c2c5e0ac5d6f928bba0779886070891214e06d4d5e00f4a9d0105d52688b469e00d9dd9a5d332cf5305e4075e3cd4f7baa0b19d8d26551118f127461131860bd83cd185ba1df85d73cc0007993868b3606575151711f180011340317f1cd3716118059172e11bbccc2020c73acc52997d935a402cf409087,
0x44032b3e2833d0033f00cc9840cdcf00032b3e014a3c649fcec002833dcb47fcdd65ce8003373c5658ece40027f3b4147ace0005973acb87fcdc0063b39c887fcdc001eb38cd9a36dcca00de76f139290cd1a4c9840001ff3724520c051ac285770135]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat CF :=
  checkW_sound CF c_K 10 c_P (by decide +kernel)

theorem no_col (col : ℕ → Fin 3) (hcol : ∀ e ∈ E0, col e.1 ≠ col e.2) : False := by
  have hab : col 41 ≠ col 57 := hcol (41, 57) (by decide)
  exact unsat (sat_of_col (fun v => sig (col 41) (col 57) (col v))
    (fun e he h => hcol e he (sig_inj _ _ _ _ hab h))
    (congrArg Fin.val (sig_p _ _)) (congrArg Fin.val (sig_q _ _ hab)))

end PEqualNP.Outside.L_lib_27994

theorem PEqualNP.Outside.L_lib_27994 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 16), (0, 23), (0, 81), (1, 13), (1, 36), (1, 57), (1, 74), (2, 64), (2, 69), (2, 77), (3, 11), (3, 25), (3, 45), (3, 74), (4, 35), (4, 50), (4, 79), (4, 80), (5, 16), (5, 20), (5, 76), (6, 13), (6, 27), (6, 78), (6, 87), (7, 16), (7, 43), (7, 81), (8, 22), (8, 49), (8, 57), (8, 58), (9, 24), (9, 43), (9, 44), (9, 67), (9, 75), (10, 60), (10, 62), (10, 83), (10, 88), (11, 17), (11, 21), (11, 83), (12, 50), (12, 64), (12, 71), (13, 28), (13, 82), (14, 44), (14, 47), (14, 63), (14, 64), (15, 49), (15, 63), (15, 64), (16, 42), (16, 48), (16, 56), (16, 59), (17, 19), (17, 31), (17, 85), (18, 64), (18, 69), (18, 84), (19, 21), (19, 57), (20, 33), (20, 51), (20, 59), (20, 80), (21, 25), (21, 31), (21, 42), (21, 53), (22, 55), (22, 79), (22, 86), (23, 24), (23, 26), (23, 48), (24, 33), (24, 36), (25, 29), (25, 82), (26, 33), (26, 66), (26, 81), (27, 29), (27, 34), (27, 82), (28, 57), (28, 78), (29, 41), (29, 44), (29, 53), (30, 52), (30, 62), (30, 78), (30, 87), (31, 52), (31, 57), (32, 40), (32, 46), (32, 69), (32, 84), (33, 41), (33, 67), (33, 69), (34, 41), (34, 68), (34, 87), (35, 39), (35, 40), (35, 65), (35, 87), (36, 48), (36, 56), (36, 75), (37, 45), (37, 57), (37, 74), (38, 62), (38, 68), (38, 87), (38, 88), (39, 47), (39, 64), (40, 47), (40, 80), (41, 57), (42, 43), (42, 67), (43, 72), (45, 60), (45, 83), (46, 47), (46, 51), (46, 63), (49, 61), (49, 86), (50, 57), (50, 65), (51, 61), (51, 84), (52, 73), (52, 85), (53, 57), (54, 64), (54, 66), (54, 71), (55, 64), (55, 77), (56, 76), (57, 60), (57, 73), (57, 79), (57, 88), (58, 61), (58, 66), (58, 71), (59, 67), (60, 77), (61, 63), (62, 85), (64, 65), (64, 68), (64, 70), (64, 86), (66, 70), (66, 72), (66, 76), (68, 71), (69, 80), (70, 84), (72, 75), (72, 81), (73, 78), (74, 82), (75, 76), (77, 79), (77, 80), (83, 85)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE hcol
  subst hE
  obtain ⟨col, hcol⟩ := hcol
  exact PEqualNP.Outside.L_lib_27994.no_col col hcol
