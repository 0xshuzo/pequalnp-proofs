import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27655_aux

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

end PEqualNP.Outside.L_lib_27655_aux

namespace PEqualNP.Outside.L_lib_27655_aux

def Ed : List (ℕ × ℕ) := [(0, 6), (0, 13), (0, 35), (0, 53), (1, 6), (1, 20), (1, 53), (2, 3), (2, 20), (2, 42), (3, 16), (3, 25), (3, 28), (4, 9), (4, 13), (4, 16), (4, 29), (5, 24), (5, 30), (5, 45), (5, 48), (6, 10), (6, 32), (7, 21), (7, 26), (8, 14), (8, 31), (8, 41), (8, 43), (8, 50), (9, 23), (9, 32), (9, 49), (10, 20), (10, 37), (11, 22), (11, 42), (11, 43), (11, 50), (12, 41), (12, 43), (12, 45), (12, 51), (13, 15), (13, 32), (14, 20), (14, 22), (14, 42), (15, 16), (15, 25), (15, 35), (16, 34), (17, 38), (17, 44), (18, 22), (18, 43), (18, 51), (18, 54), (19, 21), (19, 31), (19, 40), (19, 41), (20, 21), (20, 24), (20, 27), (20, 28), (20, 30), (20, 38), (20, 40), (20, 46), (20, 52), (21, 53), (22, 52), (23, 29), (23, 36), (23, 48), (24, 26), (25, 42), (25, 50), (26, 40), (26, 41), (26, 45), (27, 33), (27, 37), (28, 34), (29, 34), (29, 44), (30, 44), (31, 35), (31, 53), (32, 37), (33, 46), (33, 47), (33, 49), (34, 38), (35, 50), (36, 39), (36, 47), (36, 49), (37, 49), (38, 44), (39, 45), (39, 48), (39, 51), (44, 48), (45, 46), (46, 54), (47, 51), (47, 54), (52, 54)]

def xv (v c : ℕ) : ℕ := 3 * v + c + 1

def vc (v : ℕ) : List ℕ := [2 * xv v 0, 2 * xv v 1, 2 * xv v 2]

def ec (e : ℕ × ℕ) : List (List ℕ) :=
  [[2 * xv e.1 0 + 1, 2 * xv e.2 0 + 1], [2 * xv e.1 1 + 1, 2 * xv e.2 1 + 1],
   [2 * xv e.1 2 + 1, 2 * xv e.2 2 + 1]]

def Fm : List (List ℕ) := (List.range 55).map vc ++ Ed.flatMap ec ++ [[2 * xv 20 0], [2 * xv 46 1]]

set_option maxRecDepth 200000 in
def fk : List ℕ := [2, 3, 4, 5, 6, 7, 8, 0, 9, 10, 11, 12, 13, 14, 15, 16, 17, 0, 18, 19, 0, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38,
  39, 40, 41, 42, 43, 44, 0, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 0, 65, 66, 67, 0, 0, 0, 68, 69, 0, 70, 71, 72,
  0, 0, 0, 73, 74, 75, 76, 77, 78, 79, 80, 0, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 0, 95, 96, 0, 97, 98, 99, 0, 100, 101, 102, 103, 0, 104,
  105, 106, 107, 108, 0, 0, 0, 0, 0, 0, 0, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 0, 0, 0, 133, 134,
  135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 0, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 0, 0, 0, 165, 166, 0, 167, 168, 169,
  170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 0, 0, 0, 0, 0, 0, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 0, 191, 0, 192, 193, 194, 195, 196, 0, 197, 198, 199, 200,
  201, 202, 0, 0, 203, 0, 0, 204, 0, 0, 205, 0, 0, 206, 0, 0, 207, 0, 0, 208, 0, 0, 0, 0, 0, 209, 0, 0, 0, 210, 211, 0, 212, 0, 213, 214, 215, 216, 217, 218,
  219, 220, 221, 0, 222, 223, 224, 225, 226, 227, 228, 229, 0, 230, 231, 232, 233, 234, 235, 0, 236, 0, 0, 237, 0, 238, 0, 0, 239, 240, 241, 242, 243, 244, 245, 246, 0, 247, 248, 249,
  250, 251, 252, 253, 254, 255, 256, 257, 0, 258, 0, 259, 0, 260, 261, 0, 262, 0, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 0, 280, 281, 282, 0,
  283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 0, 293, 0, 0, 294, 0, 295, 296, 297, 298, 0, 299, 0, 0, 300, 301, 302]

set_option maxRecDepth 200000 in
def toks : List ℕ := [302, 9, 0, 300, 122, 66, 303, 15, 0, 300, 122, 71, 304, 63, 0, 300, 122, 131, 305, 87, 0, 300, 122, 163, 306, 129, 0, 300, 122, 201, 307, 147, 0, 300, 122, 202, 308, 165, 0, 300,
  122, 203, 309, 171, 0, 300, 122, 204, 310, 183, 0, 300, 122, 205, 311, 231, 0, 300, 122, 206, 312, 243, 0, 300, 122, 207, 313, 315, 0, 300, 122, 208, 314, 203, 0, 301, 280, 257, 315, 275,
  0, 301, 280, 292, 316, 329, 0, 301, 280, 293, 317, 207, 178, 26, 102, 0, 177, 99, 240, 177, 16, 100, 27, 180, 89, 29, 93, 31, 5, 318, 295, 26, 140, 25, 0, 309, 171, 311, 231, 81,
  175, 26, 172, 238, 209, 76, 103, 220, 145, 291, 271, 21, 142, 213, 179, 317, 207, 32, 210, 242, 181, 263, 235, 27, 176, 36, 232, 243, 267, 279, 269, 42, 319, 37, 162, 0, 307, 147, 315, 275,
  95, 151, 99, 277, 22, 148, 43, 272, 221, 161, 234, 159, 24, 320, 26, 140, 25, 36, 292, 0, 309, 171, 310, 183, 311, 231, 81, 175, 26, 172, 238, 209, 76, 103, 318, 295, 45, 290, 100, 33,
  289, 267, 6, 34, 96, 185, 28, 186, 247, 271, 42, 268, 244, 179, 279, 233, 317, 207, 36, 234, 32, 210, 263, 321, 27, 102, 92, 82, 0, 85, 81, 88, 99, 13, 84, 16, 100, 159, 97, 169,
  95, 15, 322, 31, 300, 56, 82, 0, 314, 203, 308, 165, 84, 61, 87, 85, 9, 58, 13, 80, 126, 197, 129, 299, 160, 195, 46, 296, 30, 198, 260, 201, 276, 225, 256, 229, 31, 204, 35, 226,
  236, 169, 237, 167, 25, 323, 25, 36, 92, 292, 82, 220, 0, 309, 171, 76, 103, 81, 175, 26, 172, 238, 209, 321, 27, 320, 140, 122, 57, 212, 177, 215, 219, 34, 222, 275, 301, 322, 31, 5,
  28, 92, 179, 317, 207, 27, 180, 32, 210, 242, 324, 257, 72, 136, 0, 305, 87, 138, 71, 166, 89, 11, 68, 14, 90, 134, 135, 165, 139, 20, 325, 155, 100, 24, 92, 0, 78, 23, 172, 95,
  4, 20, 15, 96, 74, 99, 170, 103, 16, 326, 153, 256, 24, 0, 303, 15, 77, 21, 223, 255, 4, 22, 40, 258, 69, 17, 73, 19, 3, 327, 141, 31, 82, 220, 0, 122, 57, 215, 219, 322,
  300, 34, 222, 275, 328, 269, 26, 102, 208, 0, 311, 231, 244, 179, 279, 233, 317, 207, 36, 234, 32, 210, 263, 329, 271, 36, 292, 0, 310, 183, 247, 187, 291, 295, 28, 184, 45, 290, 96, 35,
  100, 33, 6, 330, 26, 270, 102, 208, 28, 292, 82, 220, 0, 5, 30, 93, 181, 327, 141, 328, 269, 42, 266, 243, 177, 289, 291, 27, 178, 45, 294, 213, 143, 220, 145, 21, 331, 307, 292, 250,
  52, 214, 82, 220, 136, 0, 121, 55, 145, 73, 228, 157, 266, 217, 8, 50, 33, 212, 113, 249, 174, 93, 39, 252, 233, 163, 319, 37, 323, 25, 324, 257, 326, 153, 23, 154, 172, 95, 325, 100,
  15, 96, 89, 29, 178, 209, 170, 103, 329, 271, 330, 26, 321, 332, 249, 162, 118, 0, 312, 243, 198, 117, 231, 159, 18, 120, 24, 160, 197, 247, 229, 245, 38, 333, 51, 152, 306, 262, 136, 0,
  116, 261, 119, 303, 41, 264, 47, 304, 142, 73, 144, 71, 227, 155, 324, 257, 11, 68, 23, 156, 137, 255, 225, 259, 40, 334, 163, 36, 0, 307, 147, 315, 275, 222, 151, 235, 277, 22, 148, 43,
  272, 94, 35, 98, 33, 6, 335, 36, 306, 292, 250, 52, 82, 118, 220, 262, 136, 0, 334, 163, 332, 249, 39, 252, 115, 55, 8, 50, 116, 261, 333, 152, 41, 264, 171, 93, 142, 73, 323, 25,
  324, 257, 326, 336, 153, 68, 256, 306, 0, 223, 255, 226, 303, 40, 258, 47, 304, 139, 73, 144, 71, 11, 337, 99, 24, 208, 0, 309, 171, 74, 21, 177, 207, 4, 22, 32, 210, 80, 173, 239,
  175, 26, 338, 103, 208, 180, 140, 82, 40, 220, 0, 304, 63, 90, 31, 179, 211, 32, 206, 240, 177, 27, 178, 92, 29, 213, 143, 5, 26, 21, 144, 82, 57, 85, 81, 124, 61, 217, 223, 13,
  84, 9, 58, 34, 218, 162, 199, 126, 197, 129, 299, 273, 297, 30, 194, 46, 300, 105, 39, 254, 225, 278, 229, 7, 42, 35, 226, 104, 67, 132, 65, 10, 339, 155, 92, 306, 214, 0, 172, 95,
  227, 305, 15, 96, 47, 302, 176, 217, 264, 213, 33, 340, 92, 102, 152, 208, 306, 214, 0, 339, 155, 23, 156, 79, 25, 173, 97, 337, 99, 15, 94, 16, 100, 169, 341, 152, 51, 30, 176, 5,
  262, 136, 0, 309, 171, 59, 215, 56, 83, 333, 306, 228, 157, 266, 217, 23, 154, 33, 212, 172, 95, 174, 93, 15, 96, 170, 103, 321, 27, 5, 28, 89, 101, 92, 179, 325, 24, 27, 180, 317,
  207, 81, 175, 242, 211, 26, 172, 32, 208, 238, 342, 153, 256, 36, 240, 82, 220, 0, 309, 171, 171, 93, 326, 24, 76, 103, 81, 175, 323, 292, 321, 27, 26, 172, 219, 143, 284, 239, 238, 209,
  37, 236, 267, 219, 34, 222, 217, 145, 21, 140, 212, 177, 327, 31, 5, 28, 92, 179, 27, 180, 317, 207, 242, 211, 32, 343, 141, 152, 51, 5, 220, 262, 136, 0, 56, 83, 212, 177, 327, 31,
  341, 344, 293, 140, 240, 220, 0, 219, 143, 284, 239, 21, 144, 37, 236, 217, 223, 267, 219, 34, 345, 261, 153, 52, 0, 305, 87, 116, 51, 140, 69, 8, 54, 109, 91, 121, 307, 14, 88, 336,
  256, 166, 346, 83, 214, 92, 6, 0, 56, 5, 158, 95, 1, 2, 15, 96, 58, 213, 176, 217, 33, 347, 52, 74, 153, 325, 220, 262, 136, 0, 315, 275, 171, 93, 253, 193, 63, 7, 345, 261,
  41, 264, 118, 55, 142, 73, 151, 79, 8, 50, 324, 257, 12, 76, 110, 189, 113, 249, 326, 24, 147, 251, 29, 190, 39, 252, 249, 215, 233, 163, 319, 37, 346, 83, 342, 240, 323, 292, 282, 277,
  101, 35, 43, 272, 6, 32, 98, 348, 53, 153, 136, 0, 305, 87, 226, 303, 223, 255, 108, 89, 120, 305, 14, 90, 47, 306, 167, 259, 145, 73, 40, 256, 324, 349, 153, 325, 220, 262, 136, 0,
  315, 275, 253, 193, 63, 7, 171, 93, 348, 53, 345, 261, 347, 74, 41, 264, 152, 273, 118, 55, 142, 73, 43, 276, 8, 50, 324, 257, 99, 37, 282, 241, 110, 189, 342, 82, 29, 190, 346, 214,
  249, 350, 51, 277, 325, 220, 262, 136, 0, 282, 241, 99, 37, 349, 153, 253, 193, 63, 7, 110, 189, 333, 306, 29, 190, 228, 157, 266, 217, 249, 215, 23, 154, 33, 212, 172, 95, 58, 3, 174,
  93, 15, 96, 1, 4, 346, 83, 170, 103, 343, 141, 321, 27, 344, 293, 323, 25, 329, 271, 325, 100, 89, 29, 178, 209, 330, 351, 75, 325, 220, 262, 136, 0, 306, 129, 315, 275, 210, 133, 19,
  130, 191, 119, 253, 193, 146, 249, 149, 261, 152, 273, 41, 264, 43, 276, 118, 55, 350, 51, 8, 52, 111, 191, 114, 251, 29, 188, 39, 252, 193, 117, 200, 121, 18, 352, 291, 306, 214, 92, 82,
  268, 152, 40, 220, 0, 311, 231, 218, 141, 289, 267, 42, 270, 245, 181, 280, 235, 36, 232, 262, 209, 338, 103, 340, 353, 208, 180, 140, 306, 214, 92, 82, 152, 40, 220, 0, 338, 103, 340, 354,
  214, 92, 82, 268, 236, 294, 212, 152, 40, 220, 0, 311, 231, 33, 216, 266, 307, 352, 291, 45, 292, 219, 143, 284, 239, 37, 240, 269, 223, 34, 218, 215, 141, 21, 144, 214, 181, 353, 208, 241,
  179, 262, 233, 27, 176, 36, 234, 243, 267, 280, 271, 42, 355, 92, 82, 268, 236, 294, 212, 152, 40, 6, 220, 0, 354, 214, 59, 5, 175, 95, 1, 2, 15, 96, 55, 81, 159, 85, 13, 356,
  209, 140, 37, 0, 310, 183, 311, 231, 97, 187, 28, 184, 246, 269, 102, 295, 241, 179, 262, 233, 36, 234, 280, 271, 42, 266, 243, 177, 289, 291, 27, 180, 45, 292, 214, 145, 219, 143, 21, 357,
  181, 140, 37, 0, 310, 183, 97, 187, 28, 184, 246, 269, 102, 295, 214, 145, 245, 271, 21, 142, 42, 266, 219, 293, 289, 291, 45, 358, 140, 226, 198, 30, 98, 82, 37, 40, 220, 0, 356, 209,
  357, 181, 338, 103, 16, 100, 89, 29, 5, 26, 82, 57, 91, 177, 27, 178, 213, 143, 21, 144, 124, 61, 217, 223, 9, 58, 34, 218, 126, 197, 129, 299, 273, 297, 30, 194, 46, 300, 254, 225,
  278, 229, 35, 359, 141, 163, 220, 0, 315, 275, 235, 277, 43, 272, 281, 237, 334, 36, 102, 295, 215, 219, 218, 291, 34, 222, 45, 292, 269, 241, 284, 239, 37, 360, 140, 198, 220, 30, 98, 82,
  37, 40, 0, 304, 63, 358, 226, 132, 65, 255, 197, 10, 66, 30, 194, 104, 43, 105, 39, 7, 361, 82, 140, 236, 37, 212, 152, 40, 6, 220, 0, 310, 183, 97, 187, 28, 184, 246, 269, 102,
  295, 355, 92, 157, 81, 168, 99, 13, 84, 87, 31, 162, 199, 360, 362, 145, 300, 56, 220, 0, 124, 61, 217, 223, 9, 58, 34, 218, 129, 299, 273, 297, 46, 363, 53, 152, 118, 40, 192, 6,
  220, 0, 315, 275, 304, 63, 111, 191, 114, 251, 29, 188, 193, 117, 248, 213, 18, 120, 200, 253, 39, 248, 332, 162, 235, 277, 334, 36, 43, 272, 281, 237, 359, 141, 357, 181, 361, 82, 56, 5,
  86, 29, 161, 197, 1, 2, 52, 39, 7, 42, 104, 67, 107, 199, 10, 64, 30, 194, 132, 227, 125, 57, 254, 225, 35, 228, 278, 301, 362, 145, 21, 142, 123, 59, 213, 179, 9, 60, 27, 176,
  84, 31, 91, 27, 5, 364, 37, 195, 140, 152, 40, 6, 220, 0, 304, 63, 315, 275, 125, 57, 254, 225, 105, 39, 7, 42, 104, 67, 10, 64, 132, 227, 35, 228, 278, 301, 362, 145, 21, 142,
  123, 59, 9, 60, 84, 31, 213, 179, 107, 199, 160, 81, 99, 277, 356, 209, 357, 181, 43, 272, 27, 176, 281, 237, 91, 27, 5, 28, 86, 83, 361, 212, 13, 84, 360, 98, 174, 93, 159, 97,
  337, 24, 15, 94, 79, 157, 172, 155, 23, 365, 161, 82, 36, 292, 325, 220, 262, 136, 0, 306, 129, 302, 9, 312, 243, 63, 7, 253, 193, 68, 13, 2, 10, 64, 41, 210, 133, 19, 130, 191,
  119, 349, 153, 363, 53, 229, 245, 232, 251, 38, 246, 335, 306, 197, 121, 331, 214, 18, 116, 249, 191, 193, 189, 29, 366, 277, 248, 325, 220, 262, 136, 0, 306, 129, 302, 9, 63, 7, 253, 193,
  68, 13, 2, 10, 64, 41, 210, 133, 19, 130, 191, 119, 349, 153, 363, 53, 351, 75, 153, 79, 350, 51, 12, 76, 8, 54, 147, 251, 115, 253, 39, 367, 195, 140, 325, 220, 262, 136, 0, 306,
  129, 302, 9, 304, 63, 315, 275, 312, 243, 63, 7, 253, 193, 68, 13, 2, 10, 64, 41, 210, 133, 19, 130, 191, 119, 349, 153, 363, 53, 105, 39, 125, 57, 254, 225, 7, 42, 104, 67, 10,
  64, 132, 227, 35, 228, 278, 301, 362, 145, 21, 142, 219, 293, 364, 37, 334, 163, 332, 249, 366, 277, 43, 272, 234, 159, 24, 160, 229, 245, 232, 251, 365, 82, 38, 246, 39, 252, 56, 5, 197,
  121, 115, 55, 1, 2, 18, 116, 8, 50, 58, 213, 193, 189, 333, 306, 29, 190, 266, 217, 249, 215, 33, 368, 83, 194, 325, 0, 302, 9, 68, 13, 2, 10, 64, 41, 63, 7, 56, 5, 161,
  197, 1, 2, 30, 198, 52, 39, 107, 43, 7, 369, 36, 82, 325, 220, 262, 136, 0, 306, 129, 315, 275, 210, 133, 19, 130, 191, 119, 334, 163, 332, 249, 366, 277, 43, 272, 98, 33, 234, 159,
  6, 34, 24, 160, 101, 293, 365, 370, 140, 325, 220, 262, 136, 0, 306, 129, 302, 9, 315, 275, 63, 7, 253, 193, 68, 13, 2, 10, 64, 41, 210, 133, 19, 130, 191, 119, 349, 153, 363, 53,
  351, 75, 367, 195, 368, 83, 369, 36, 99, 277, 319, 162, 356, 209, 357, 181, 43, 272, 233, 253, 338, 103, 281, 237, 361, 212, 58, 3, 174, 93, 1, 4, 59, 215, 340, 306, 121, 55, 8, 50,
  113, 249, 116, 261, 39, 250, 41, 264, 147, 77, 151, 79, 12, 371, 325, 220, 262, 136, 0, 302, 9, 306, 129, 315, 275, 312, 243, 63, 7, 68, 13, 210, 133, 253, 193, 2, 10, 19, 130, 64,
  41, 191, 119, 349, 153, 363, 53, 370, 140, 359, 163, 319, 37, 332, 249, 369, 82, 366, 277, 56, 5, 43, 272, 1, 2, 234, 159, 58, 213, 24, 160, 229, 245, 232, 251, 38, 246, 39, 252, 197,
  121, 115, 55, 18, 116, 8, 50, 193, 189, 333, 306, 29, 190, 266, 217, 249, 215, 33, 372, 3, 40, 324, 0, 302, 9, 52, 39, 61, 321, 7, 42, 50, 322, 65, 13, 67, 11, 2, 373, 199,
  300, 56, 0, 314, 203, 308, 165, 127, 61, 256, 229, 9, 58, 129, 299, 46, 296, 260, 201, 276, 225, 31, 204, 35, 226, 236, 169, 237, 167, 25, 374, 227, 300, 0, 308, 165, 314, 203, 237, 167,
  277, 299, 25, 168, 46, 296, 236, 205, 260, 201, 31, 375, 141, 83, 324, 220, 0, 304, 63, 161, 197, 56, 5, 122, 57, 215, 219, 34, 222, 275, 301, 373, 199, 30, 194, 105, 39, 254, 225, 374,
  227, 35, 228, 133, 67, 10, 64, 103, 41, 372, 3, 7, 42, 1, 6, 54, 376, 229, 83, 324, 0, 304, 63, 161, 197, 56, 5, 133, 67, 256, 199, 10, 64, 30, 194, 103, 41, 105, 39, 372,
  3, 7, 42, 1, 6, 54, 377, 153, 24, 262, 136, 0, 348, 53, 326, 256, 345, 261, 324, 72, 41, 264, 142, 378, 267, 180, 292, 140, 0, 243, 177, 289, 291, 27, 178, 45, 294, 213, 143, 220,
  145, 21, 379, 26, 292, 140, 94, 28, 36, 262, 136, 0, 329, 271, 320, 25, 5, 30, 90, 103, 93, 181, 377, 153, 378, 267, 42, 268, 328, 208, 178, 101, 16, 98, 168, 93, 15, 96, 325, 155,
  173, 157, 23, 380, 180, 176, 270, 292, 140, 0, 378, 267, 27, 178, 42, 268, 244, 381, 61, 228, 196, 0, 127, 199, 130, 301, 30, 194, 374, 227, 254, 225, 35, 382, 292, 180, 140, 94, 28, 36,
  262, 136, 0, 329, 271, 379, 26, 380, 176, 91, 383, 293, 140, 36, 220, 0, 315, 275, 101, 35, 344, 240, 6, 32, 282, 277, 98, 273, 43, 384, 83, 36, 220, 262, 136, 0, 371, 325, 86, 29,
  158, 95, 161, 197, 375, 141, 376, 229, 381, 61, 383, 293, 379, 26, 382, 180, 82, 57, 214, 145, 9, 58, 21, 142, 123, 385, 5, 93, 176, 30, 292, 36, 220, 262, 136, 0, 315, 275, 174, 213,
  171, 153, 384, 83, 334, 163, 371, 325, 59, 215, 62, 323, 341, 51, 33, 216, 50, 320, 250, 193, 266, 307, 251, 189, 29, 190, 111, 53, 194, 119, 8, 54, 335, 250, 118, 265, 147, 77, 232, 161,
  41, 260, 24, 158, 149, 75, 234, 273, 12, 78, 43, 276, 153, 386, 41, 61, 0, 304, 63, 103, 65, 106, 197, 10, 66, 381, 228, 133, 387, 52, 78, 306, 50, 188, 292, 36, 220, 262, 136, 0,
  384, 83, 8, 54, 112, 193, 118, 265, 29, 190, 41, 260, 194, 119, 149, 75, 335, 250, 12, 76, 147, 388, 53, 306, 188, 214, 0, 111, 191, 120, 305, 29, 192, 47, 302, 250, 217, 264, 213, 33,
  389, 27, 58, 30, 292, 36, 220, 262, 136, 0, 315, 275, 384, 83, 334, 163, 371, 325, 82, 57, 85, 81, 91, 177, 9, 60, 13, 84, 57, 7, 159, 97, 386, 41, 372, 3, 1, 4, 59, 215,
  62, 323, 385, 93, 50, 320, 323, 25, 15, 94, 251, 189, 377, 153, 172, 155, 341, 51, 23, 156, 228, 307, 388, 53, 8, 54, 387, 78, 112, 193, 153, 277, 29, 190, 43, 272, 194, 119, 234, 159,
  335, 250, 24, 160, 232, 390, 50, 188, 52, 292, 36, 220, 262, 136, 0, 315, 275, 384, 83, 334, 163, 8, 54, 112, 193, 121, 307, 29, 190, 387, 78, 194, 119, 153, 277, 335, 250, 43, 272, 232,
  161, 234, 159, 24, 391, 5, 52, 100, 24, 292, 36, 220, 262, 136, 0, 377, 153, 371, 325, 59, 215, 62, 323, 50, 320, 251, 189, 390, 50, 333, 306, 228, 157, 266, 217, 23, 154, 33, 212, 325,
  92, 174, 392, 321, 52, 100, 24, 292, 36, 220, 262, 136, 0, 391, 5, 377, 153, 384, 83, 61, 3, 251, 189, 1, 6, 390, 50, 57, 85, 333, 306, 13, 80, 228, 157, 157, 93, 23, 154, 325,
  393, 85, 4, 58, 324, 0, 57, 7, 162, 199, 1, 2, 372, 40, 106, 197, 386, 61, 30, 194, 9, 56, 125, 394, 52, 100, 24, 58, 292, 36, 220, 262, 136, 0, 377, 153, 384, 83, 371, 325,
  391, 5, 393, 85, 13, 80, 55, 3, 157, 93, 1, 6, 325, 155, 60, 217, 23, 156, 173, 97, 228, 307, 15, 94, 333, 51, 175, 215, 390, 188, 33, 212, 248, 395, 4, 304, 100, 152, 24, 58,
  82, 324, 0, 393, 85, 13, 80, 55, 3, 157, 93, 1, 6, 325, 155, 60, 217, 23, 156, 173, 97, 228, 307, 15, 94, 47, 302, 175, 215, 264, 213, 33, 396, 181, 140, 36, 220, 262, 136, 0,
  383, 293, 384, 83, 371, 325, 93, 31, 214, 145, 21, 142, 123, 59, 389, 27, 320, 25, 5, 28, 377, 153, 89, 101, 394, 52, 111, 191, 120, 305, 395, 4, 59, 215, 62, 323, 50, 320, 251, 189,
  29, 192, 388, 306, 250, 217, 228, 157, 33, 212, 23, 154, 174, 93, 325, 397, 5, 53, 100, 152, 24, 324, 0, 111, 191, 59, 215, 62, 323, 50, 320, 251, 189, 29, 192, 388, 306, 250, 217, 228,
  157, 33, 212, 23, 154, 174, 93, 325, 398, 53, 180, 292, 140, 82, 36, 324, 262, 136, 0, 311, 231, 329, 271, 380, 176, 240, 207, 378, 267, 42, 268, 279, 233, 36, 234, 263, 211, 32, 208, 178,
  101, 91, 27, 320, 25, 377, 153, 120, 305, 397, 5, 395, 58, 83, 29, 5, 30, 382, 94, 87, 85, 172, 155, 175, 215, 13, 80, 23, 156, 55, 3, 228, 307, 1, 6, 47, 302, 60, 217, 264,
  213, 33, 399, 140, 36, 220, 262, 136, 0, 311, 231, 384, 83, 371, 325, 383, 293, 329, 271, 396, 181, 378, 267, 380, 176, 42, 268, 91, 27, 240, 207, 279, 233, 320, 25, 36, 234, 377, 153, 263,
  211, 32, 208, 178, 101, 398, 53, 391, 5, 394, 58, 83, 29, 5, 30, 382, 94, 87, 85, 172, 155, 175, 215, 13, 80, 23, 156, 55, 3, 228, 307, 1, 6, 333, 51, 60, 217, 390, 188, 33,
  212, 248, 400, 100, 24, 52, 292, 36, 220, 262, 136, 0, 302, 9, 304, 63, 399, 140, 122, 57, 215, 219, 34, 222, 275, 301, 373, 199, 374, 227, 371, 325, 392, 321, 394, 58, 50, 322, 126, 197,
  67, 11, 30, 194, 2, 12, 105, 39, 254, 225, 65, 43, 7, 40, 35, 228, 103, 65, 133, 67, 10, 401, 27, 4, 292, 36, 220, 262, 136, 0, 304, 63, 399, 140, 122, 57, 215, 219, 34, 222,
  275, 301, 373, 199, 374, 227, 384, 83, 327, 31, 371, 325, 85, 81, 389, 58, 13, 84, 126, 197, 57, 7, 30, 194, 1, 2, 254, 225, 372, 40, 35, 228, 103, 65, 133, 67, 10, 402, 4, 52,
  292, 36, 220, 262, 136, 0, 384, 83, 399, 140, 327, 31, 371, 325, 401, 27, 5, 28, 83, 59, 89, 101, 393, 85, 400, 24, 13, 80, 323, 92, 157, 403, 52, 292, 36, 220, 262, 136, 0, 384,
  83, 399, 140, 327, 31, 212, 177, 371, 325, 402, 4, 62, 323, 385, 93, 50, 320, 323, 25, 251, 189, 377, 153, 390, 50, 343, 404, 5, 292, 36, 220, 262, 136, 0, 403, 52, 348, 153, 384, 83,
  399, 140, 327, 31, 212, 177, 371, 325, 385, 93, 323, 25, 397, 100, 89, 29, 169, 95, 5, 26, 15, 96, 321, 102, 170, 405, 292, 36, 220, 262, 136, 0, 384, 83, 399, 140, 327, 31, 371, 325,
  403, 52, 120, 305, 348, 153, 404, 5, 401, 27, 5, 28, 83, 59, 89, 101, 393, 85, 395, 24, 13, 80, 323, 92, 157, 406, 85, 4, 198, 226, 324, 0, 304, 63, 57, 7, 393, 58, 1, 2,
  126, 197, 372, 40, 30, 194, 103, 65, 254, 225, 10, 66, 35, 228, 133, 407, 25, 210, 178, 26, 0, 309, 171, 76, 103, 81, 175, 26, 172, 238, 209, 317, 207, 32, 408, 53, 24, 100, 58, 4,
  82, 324, 136, 0, 120, 305, 348, 153, 395, 409, 4, 78, 198, 226, 30, 176, 82, 162, 324, 262, 136, 0, 406, 85, 13, 80, 55, 3, 85, 27, 157, 93, 1, 6, 5, 28, 60, 217, 83, 59,
  89, 101, 92, 179, 27, 180, 242, 211, 407, 25, 408, 53, 325, 155, 377, 153, 23, 156, 395, 304, 228, 307, 265, 215, 333, 51, 33, 212, 8, 54, 248, 189, 112, 193, 115, 253, 118, 265, 29, 190,
  41, 260, 194, 119, 149, 75, 332, 249, 12, 76, 39, 250, 147, 410, 55, 188, 78, 162, 262, 0, 112, 193, 115, 253, 118, 265, 29, 190, 41, 260, 194, 119, 149, 75, 332, 249, 12, 76, 39, 250,
  147, 411, 24, 36, 220, 262, 136, 0, 315, 275, 334, 163, 405, 292, 101, 35, 6, 32, 98, 273, 43, 276, 153, 79, 371, 325, 384, 83, 399, 140, 212, 177, 327, 31, 215, 219, 34, 222, 275, 301,
  374, 227, 122, 57, 373, 199, 409, 4, 62, 323, 50, 320, 251, 189, 410, 55, 59, 215, 377, 153, 343, 51, 8, 52, 388, 306, 397, 100, 266, 217, 89, 29, 169, 95, 33, 212, 5, 26, 174, 93,
  321, 102, 15, 96, 170, 412, 36, 220, 262, 136, 0, 315, 275, 303, 15, 371, 325, 334, 163, 384, 83, 399, 140, 122, 57, 212, 177, 215, 219, 327, 31, 34, 222, 269, 241, 275, 301, 374, 227, 373,
  199, 405, 292, 101, 35, 6, 32, 98, 273, 43, 276, 153, 79, 409, 4, 59, 215, 62, 323, 50, 320, 251, 189, 410, 55, 411, 24, 70, 19, 76, 103, 3, 16, 72, 257, 342, 153, 343, 51, 8,
  52, 388, 306, 266, 217, 33, 212, 174, 93, 321, 27, 5, 28, 92, 179, 27, 180, 407, 210, 242, 413, 53, 118, 252, 324, 0, 306, 129, 111, 191, 114, 251, 39, 248, 198, 117, 18, 120, 192, 133,
  195, 193, 19, 130, 29, 188, 209, 323, 251, 321, 50, 414, 189, 118, 324, 0, 306, 129, 193, 117, 251, 321, 18, 120, 50, 322, 192, 133, 209, 131, 19, 415, 323, 188, 52, 118, 74, 252, 262, 0,
  306, 129, 209, 131, 252, 191, 19, 132, 29, 192, 192, 121, 112, 55, 18, 116, 8, 50, 198, 249, 116, 261, 39, 250, 41, 264, 147, 77, 151, 79, 12, 416, 212, 214, 152, 2, 37, 220, 0, 315,
  275, 99, 277, 43, 272, 281, 237, 319, 162, 359, 141, 33, 216, 60, 7, 1, 4, 53, 41, 56, 83, 361, 417, 261, 2, 188, 52, 37, 220, 0, 319, 162, 359, 141, 357, 181, 356, 209, 116, 51,
  345, 153, 8, 54, 112, 193, 121, 307, 29, 190, 249, 215, 416, 212, 174, 93, 340, 102, 90, 31, 170, 97, 179, 211, 15, 94, 32, 206, 158, 83, 240, 177, 338, 40, 27, 178, 53, 5, 92, 29,
  1, 6, 5, 26, 57, 85, 85, 81, 13, 418, 220, 262, 136, 0, 312, 243, 315, 275, 371, 325, 412, 36, 99, 277, 319, 162, 43, 272, 230, 247, 233, 253, 152, 75, 38, 244, 196, 119, 413, 53,
  414, 189, 415, 323, 50, 320, 61, 3, 417, 261, 41, 264, 118, 55, 151, 79, 8, 50, 12, 76, 113, 249, 147, 251, 39, 419, 177, 30, 56, 142, 0, 91, 27, 212, 141, 5, 28, 21, 144, 83,
  59, 124, 61, 9, 420, 324, 51, 313, 300, 262, 136, 0, 315, 275, 116, 261, 41, 264, 142, 73, 324, 257, 418, 220, 268, 239, 288, 241, 37, 236, 281, 273, 43, 276, 235, 163, 156, 79, 374, 227,
  274, 299, 46, 296, 276, 225, 35, 228, 128, 57, 373, 199, 216, 143, 376, 83, 322, 31, 419, 177, 409, 4, 341, 152, 171, 93, 326, 24, 76, 103, 321, 27, 5, 28, 92, 179, 27, 180, 407, 210,
  242, 421, 51, 2, 313, 300, 262, 136, 0, 418, 220, 274, 299, 46, 296, 128, 57, 216, 143, 116, 261, 41, 264, 142, 73, 324, 257, 420, 324, 63, 7, 1, 4, 56, 83, 322, 31, 419, 177, 341,
  152, 171, 93, 326, 24, 76, 103, 321, 27, 5, 28, 92, 179, 27, 180, 407, 210, 242, 422, 321, 313, 300, 262, 136, 0, 315, 275, 418, 220, 268, 239, 288, 241, 37, 236, 281, 273, 43, 276, 235,
  163, 156, 79, 374, 227, 274, 299, 46, 296, 276, 225, 35, 228, 128, 57, 373, 199, 216, 143, 61, 3, 251, 189, 410, 55, 421, 51, 8, 52, 111, 191, 348, 153, 29, 192, 250, 217, 253, 325, 376,
  83, 322, 31, 419, 177, 409, 4, 59, 215, 388, 306, 33, 212, 228, 157, 174, 93, 23, 154, 172, 95, 15, 96, 170, 103, 321, 27, 5, 28, 89, 101, 92, 179, 397, 24, 27, 180, 407, 210, 242,
  423, 324, 313, 300, 262, 136, 0, 315, 275, 422, 321, 418, 220, 268, 239, 288, 241, 37, 236, 281, 273, 43, 276, 235, 163, 156, 79, 374, 227, 274, 299, 46, 296, 276, 225, 35, 228, 128, 57, 373,
  199, 216, 143, 376, 83, 50, 322, 322, 31, 62, 5, 419, 177, 409, 424, 53, 248, 118, 192, 0, 111, 191, 114, 251, 29, 188, 39, 252, 193, 117, 200, 121, 18, 425, 55, 248, 78, 262, 0, 115,
  253, 118, 265, 39, 250, 41, 260, 147, 77, 149, 75, 12, 426, 313, 300, 262, 136, 0, 315, 275, 306, 129, 309, 171, 418, 220, 274, 299, 46, 296, 128, 57, 268, 239, 216, 143, 156, 79, 288, 241,
  37, 236, 281, 273, 43, 276, 235, 163, 423, 324, 63, 7, 210, 133, 253, 193, 19, 130, 191, 119, 332, 249, 424, 53, 425, 55, 8, 50, 110, 189, 116, 261, 421, 2, 29, 190, 41, 264, 58, 213,
  249, 215, 142, 73, 33, 216, 324, 257, 176, 97, 266, 307, 333, 152, 171, 93, 326, 24, 346, 83, 15, 94, 76, 103, 81, 175, 322, 31, 169, 101, 321, 27, 16, 98, 26, 172, 419, 177, 5, 28,
  177, 207, 238, 209, 92, 179, 32, 210, 27, 180, 242, 427, 152, 176, 30, 325, 51, 262, 136, 0, 110, 189, 253, 193, 29, 190, 249, 215, 63, 7, 341, 5, 333, 306, 1, 2, 266, 217, 58, 213,
  33, 428, 82, 325, 51, 256, 300, 262, 136, 0, 418, 220, 274, 299, 46, 296, 128, 57, 216, 143, 322, 31, 419, 177, 427, 152, 171, 93, 326, 24, 76, 103, 321, 27, 5, 28, 92, 179, 27, 180,
  407, 210, 242, 429, 325, 51, 256, 300, 262, 136, 0, 110, 189, 63, 7, 253, 193, 29, 190, 249, 215, 428, 82, 346, 92, 171, 153, 174, 213, 333, 306, 33, 216, 266, 430, 262, 331, 0, 313, 315,
  314, 203, 305, 87, 315, 275, 299, 319, 49, 316, 211, 137, 298, 289, 190, 115, 418, 220, 216, 143, 271, 287, 274, 299, 44, 284, 258, 201, 294, 309, 31, 204, 261, 301, 374, 227, 46, 296, 128, 57,
  276, 225, 373, 199, 35, 228, 426, 313, 48, 310, 155, 77, 187, 113, 17, 110, 180, 135, 183, 261, 20, 138, 41, 264, 136, 73, 165, 91, 118, 55, 151, 79, 324, 257, 14, 88, 12, 74, 108, 53,
  152, 273, 8, 50, 43, 276, 235, 163, 429, 325, 376, 83, 322, 31, 419, 177, 409, 4, 341, 152, 171, 93, 326, 24, 76, 103, 321, 27, 5, 28, 92, 179, 27, 180, 407, 210, 242, 431, 143, 271,
  294, 331, 0, 315, 275, 190, 115, 430, 262, 184, 113, 17, 110, 186, 309, 150, 77, 298, 289, 216, 221, 219, 293, 329, 36, 45, 290, 99, 277, 283, 237, 43, 272, 152, 75, 12, 78, 156, 313, 48,
  310, 287, 239, 295, 287, 37, 240, 44, 284, 269, 223, 270, 219, 34, 432, 30, 153, 300, 82, 331, 0, 309, 171, 313, 315, 315, 275, 171, 93, 299, 319, 49, 316, 211, 137, 190, 115, 430, 262, 184,
  113, 17, 110, 180, 135, 20, 138, 136, 73, 324, 257, 326, 24, 76, 103, 321, 27, 81, 175, 26, 172, 238, 209, 328, 269, 186, 309, 150, 77, 298, 289, 5, 28, 92, 179, 407, 210, 242, 181, 27,
  176, 212, 141, 243, 267, 318, 295, 42, 270, 431, 143, 419, 56, 21, 144, 128, 297, 217, 223, 46, 298, 274, 221, 34, 218, 270, 285, 44, 286, 295, 311, 48, 312, 156, 79, 288, 241, 12, 74, 342,
  36, 152, 273, 99, 277, 43, 433, 313, 220, 153, 82, 331, 0, 313, 315, 315, 275, 299, 319, 49, 316, 211, 137, 190, 115, 430, 262, 184, 113, 17, 110, 180, 135, 20, 138, 136, 73, 324, 257, 150,
  77, 156, 79, 288, 241, 12, 74, 342, 36, 152, 273, 99, 277, 43, 434, 153, 300, 82, 331, 0, 313, 315, 299, 319, 49, 316, 211, 137, 190, 115, 430, 262, 184, 113, 17, 110, 180, 135, 20, 138,
  136, 73, 324, 257, 186, 309, 298, 289, 171, 93, 326, 24, 76, 103, 321, 27, 432, 30, 322, 56, 122, 141, 128, 297, 318, 295, 46, 298, 274, 221, 433, 313, 48, 310, 287, 239, 295, 287, 44, 284,
  270, 219, 34, 222, 269, 241, 37, 236, 344, 293, 283, 291, 45, 435, 31, 36, 240, 220, 155, 300, 82, 0, 87, 85, 90, 103, 93, 181, 322, 56, 327, 141, 13, 80, 82, 27, 344, 293, 157, 93,
  329, 271, 378, 267, 323, 25, 42, 268, 325, 100, 328, 208, 178, 436, 100, 24, 58, 216, 155, 152, 82, 324, 0, 227, 305, 325, 92, 395, 4, 174, 213, 59, 215, 33, 437, 27, 216, 94, 300, 82,
  324, 0, 374, 227, 82, 57, 85, 81, 373, 199, 13, 84, 159, 97, 406, 4, 15, 92, 59, 215, 174, 213, 33, 438, 93, 216, 226, 82, 324, 0, 157, 81, 174, 213, 13, 84, 33, 214, 162, 199,
  406, 4, 59, 439, 31, 218, 238, 155, 300, 82, 0, 322, 56, 122, 141, 128, 297, 46, 298, 274, 221, 34, 222, 269, 241, 37, 236, 435, 36, 344, 293, 283, 291, 102, 295, 45, 440, 311, 92, 26,
  300, 82, 331, 0, 313, 315, 311, 231, 299, 319, 49, 316, 211, 137, 190, 115, 430, 262, 184, 113, 17, 110, 180, 135, 20, 138, 136, 73, 324, 257, 141, 71, 11, 68, 137, 255, 40, 258, 225, 157,
  434, 153, 23, 154, 298, 289, 287, 239, 295, 287, 44, 284, 270, 219, 439, 31, 5, 28, 89, 101, 92, 179, 325, 24, 407, 210, 242, 181, 263, 235, 27, 176, 36, 232, 212, 141, 243, 267, 279, 269,
  318, 295, 42, 270, 431, 143, 21, 144, 419, 56, 217, 223, 128, 297, 34, 220, 46, 298, 274, 441, 29, 36, 240, 92, 26, 155, 300, 0, 83, 59, 89, 101, 92, 179, 325, 24, 407, 210, 242, 181,
  27, 176, 212, 141, 320, 292, 219, 143, 344, 220, 21, 144, 274, 299, 124, 61, 46, 296, 9, 56, 128, 442, 300, 82, 324, 331, 0, 313, 315, 315, 275, 299, 319, 49, 316, 211, 137, 190, 115, 430,
  262, 184, 113, 17, 110, 180, 135, 20, 138, 136, 73, 324, 257, 141, 71, 11, 68, 137, 255, 40, 258, 225, 157, 143, 303, 186, 309, 150, 77, 374, 227, 434, 153, 23, 154, 172, 95, 227, 305, 47,
  306, 266, 217, 437, 27, 438, 93, 440, 311, 48, 312, 156, 79, 288, 241, 12, 74, 152, 273, 43, 276, 99, 37, 441, 29, 5, 30, 322, 56, 435, 220, 128, 297, 274, 299, 46, 443, 26, 28, 36,
  292, 140, 220, 82, 22, 0, 329, 271, 320, 25, 5, 30, 4, 20, 90, 103, 74, 99, 330, 208, 16, 100, 178, 444, 27, 270, 292, 140, 60, 0, 82, 57, 91, 177, 9, 58, 380, 180, 123, 143,
  214, 145, 21, 445, 82, 324, 331, 0, 313, 315, 303, 15, 314, 203, 315, 275, 299, 319, 49, 316, 211, 137, 190, 115, 430, 262, 184, 113, 17, 110, 180, 135, 20, 138, 136, 73, 324, 257, 141, 71,
  11, 68, 137, 255, 40, 258, 73, 19, 3, 16, 69, 23, 225, 157, 143, 303, 186, 309, 150, 77, 298, 289, 442, 300, 130, 61, 261, 205, 275, 223, 31, 200, 258, 285, 44, 286, 271, 221, 295, 311,
  34, 218, 48, 312, 215, 141, 156, 79, 288, 241, 433, 153, 344, 293, 12, 74, 23, 154, 152, 273, 227, 305, 43, 276, 47, 306, 99, 37, 266, 217, 329, 271, 444, 27, 320, 25, 443, 28, 83, 59,
  89, 101, 436, 446, 36, 266, 292, 140, 102, 26, 22, 0, 329, 271, 320, 25, 42, 268, 4, 20, 328, 208, 74, 99, 178, 101, 16, 447, 240, 140, 220, 180, 102, 26, 331, 0, 313, 315, 303, 15,
  315, 275, 299, 319, 49, 316, 211, 137, 190, 115, 430, 262, 184, 113, 17, 110, 180, 135, 20, 138, 136, 73, 324, 257, 141, 71, 11, 68, 137, 255, 40, 258, 73, 19, 3, 16, 69, 23, 186, 309,
  150, 77, 344, 293, 378, 267, 446, 36, 99, 277, 43, 272, 152, 75, 281, 237, 12, 78, 37, 238, 156, 313, 287, 311, 48, 448, 220, 26, 324, 331, 0, 445, 82, 86, 29, 5, 30, 93, 181, 90,
  103, 190, 115, 430, 262, 184, 113, 17, 110, 186, 309, 298, 289, 375, 141, 447, 240, 269, 223, 288, 313, 34, 218, 48, 310, 270, 285, 295, 287, 44, 449, 221, 228, 288, 0, 314, 203, 271, 287, 274,
  299, 44, 284, 258, 201, 31, 204, 261, 301, 374, 227, 46, 296, 35, 224, 276, 450, 324, 331, 0, 315, 275, 190, 115, 430, 262, 184, 113, 17, 110, 186, 309, 150, 77, 298, 289, 445, 82, 161, 197,
  376, 229, 381, 61, 449, 221, 375, 141, 448, 26, 82, 57, 9, 58, 123, 143, 21, 144, 217, 223, 34, 218, 270, 285, 44, 286, 295, 311, 48, 312, 156, 79, 288, 241, 12, 74, 344, 293, 152, 273,
  444, 270, 43, 276, 329, 36, 99, 451, 93, 214, 331, 0, 313, 315, 299, 319, 49, 316, 211, 137, 190, 115, 430, 262, 184, 113, 17, 110, 180, 135, 20, 138, 136, 73, 324, 257, 141, 71, 11, 68,
  137, 255, 40, 258, 225, 157, 143, 303, 171, 153, 174, 213, 23, 154, 33, 216, 227, 305, 266, 307, 47, 452, 140, 36, 240, 220, 155, 82, 92, 22, 0, 172, 95, 15, 96, 170, 103, 321, 27, 344,
  293, 443, 28, 320, 25, 89, 101, 325, 453, 313, 220, 155, 214, 331, 0, 313, 315, 303, 15, 315, 275, 450, 324, 63, 7, 451, 93, 346, 83, 172, 95, 15, 96, 170, 103, 321, 27, 299, 319, 49,
  316, 211, 137, 190, 115, 430, 262, 184, 113, 17, 110, 180, 135, 20, 138, 136, 73, 324, 257, 141, 71, 11, 68, 137, 255, 40, 258, 73, 19, 3, 16, 69, 23, 150, 77, 156, 79, 288, 241, 12,
  74, 152, 273, 43, 276, 99, 37, 452, 140, 215, 219, 327, 31, 34, 222, 5, 28, 275, 301, 441, 454, 311, 26, 214, 331, 0, 314, 203, 450, 324, 63, 7, 451, 93, 346, 83, 298, 289, 295, 287,
  440, 300, 44, 284, 261, 205, 258, 201, 31, 455, 155, 214, 331, 0, 315, 275, 450, 324, 63, 7, 451, 93, 346, 83, 190, 115, 430, 262, 184, 113, 17, 110, 186, 309, 150, 77, 298, 289, 172, 95,
  15, 96, 170, 103, 321, 27, 454, 311, 48, 312, 156, 79, 288, 241, 453, 220, 12, 74, 268, 239, 449, 228, 152, 273, 37, 236, 278, 301, 43, 276, 267, 219, 439, 31, 99, 37, 5, 28, 441, 456,
  214, 331, 0, 313, 315, 450, 324, 63, 7, 299, 319, 49, 316, 211, 137, 190, 115, 430, 262, 184, 113, 17, 110, 180, 135, 20, 138, 136, 73, 324, 257, 141, 71, 11, 68, 137, 255, 40, 258, 225,
  157, 186, 309, 298, 289, 451, 93, 346, 83, 455, 155, 23, 152, 326, 24, 434, 300, 76, 103, 278, 229, 321, 27, 449, 221, 454, 311, 433, 313, 48, 457, 331, 0, 313, 315, 190, 115, 299, 319, 49,
  316, 211, 137, 430, 262, 117, 53, 141, 71, 184, 113, 17, 110, 180, 135, 20, 138, 136, 73, 11, 68, 143, 303, 450, 324, 253, 193, 456, 214, 249, 191, 265, 305, 29, 188, 47, 306, 110, 51, 121,
  55, 8, 458, 326, 0, 457, 331, 316, 329, 51, 459, 111, 0, 458, 326, 189, 460, 285, 0, 458, 326, 297, 461, 136, 72, 220, 0, 459, 111, 418, 262, 141, 71, 184, 113, 11, 68, 17, 114, 134,
  135, 182, 139, 20, 462, 153, 140, 220, 74, 102, 304, 0, 305, 87, 459, 111, 303, 15, 315, 275, 77, 21, 223, 255, 226, 303, 47, 306, 121, 55, 145, 73, 461, 136, 135, 71, 164, 89, 181, 113,
  11, 68, 14, 90, 17, 114, 140, 261, 167, 259, 185, 265, 40, 256, 41, 262, 72, 17, 117, 53, 150, 77, 3, 18, 8, 50, 12, 78, 70, 25, 113, 249, 148, 253, 153, 277, 4, 22, 39, 250,
  43, 272, 75, 101, 232, 161, 234, 159, 16, 98, 24, 162, 337, 208, 334, 36, 356, 463, 72, 256, 220, 0, 305, 87, 461, 136, 135, 71, 164, 89, 11, 68, 14, 90, 137, 255, 167, 259, 40, 464,
  163, 53, 324, 0, 312, 243, 230, 247, 233, 253, 38, 244, 413, 118, 196, 465, 36, 155, 140, 220, 26, 92, 82, 0, 78, 23, 383, 293, 443, 28, 320, 25, 89, 101, 325, 466, 220, 222, 74, 215,
  92, 82, 0, 312, 243, 59, 5, 175, 95, 15, 96, 159, 85, 13, 80, 55, 3, 1, 6, 63, 325, 170, 103, 321, 27, 173, 157, 265, 305, 249, 191, 34, 218, 215, 141, 462, 153, 23, 154, 224,
  257, 463, 72, 145, 307, 47, 302, 119, 51, 465, 36, 319, 162, 230, 247, 464, 53, 38, 244, 8, 54, 196, 119, 112, 193, 414, 189, 29, 467, 37, 60, 74, 324, 26, 156, 102, 304, 190, 0, 312,
  243, 459, 111, 305, 87, 303, 15, 319, 162, 230, 247, 233, 253, 464, 53, 38, 244, 196, 119, 414, 189, 29, 192, 112, 55, 8, 50, 113, 249, 116, 261, 119, 303, 39, 250, 47, 306, 147, 77, 145,
  73, 12, 78, 151, 265, 41, 262, 141, 71, 184, 113, 11, 68, 17, 114, 134, 135, 137, 255, 182, 139, 20, 136, 164, 89, 14, 90, 167, 259, 40, 256, 72, 17, 224, 155, 3, 18, 23, 152, 70,
  25, 77, 21, 4, 22, 75, 101, 16, 98, 337, 208, 241, 179, 356, 140, 122, 57, 212, 177, 9, 58, 27, 180, 83, 29, 93, 31, 5, 468, 301, 309, 215, 92, 82, 0, 315, 275, 459, 111, 286,
  237, 154, 75, 59, 5, 175, 95, 15, 96, 159, 85, 13, 80, 55, 3, 1, 6, 63, 325, 170, 103, 321, 27, 173, 157, 265, 305, 249, 191, 130, 61, 275, 223, 466, 220, 268, 239, 37, 240, 282,
  277, 285, 295, 43, 272, 98, 33, 234, 159, 467, 37, 334, 163, 6, 34, 24, 160, 101, 293, 232, 251, 45, 290, 218, 141, 289, 267, 320, 25, 446, 22, 78, 155, 23, 152, 226, 303, 326, 256, 47,
  306, 138, 71, 121, 55, 145, 73, 11, 68, 324, 136, 140, 261, 181, 113, 17, 114, 185, 265, 41, 262, 117, 53, 150, 77, 8, 50, 12, 78, 113, 249, 148, 253, 39, 469, 221, 300, 0, 460, 285,
  314, 203, 271, 287, 274, 299, 44, 288, 46, 296, 259, 205, 260, 201, 31, 470, 307, 162, 220, 74, 0, 459, 111, 315, 275, 121, 55, 145, 73, 461, 136, 135, 71, 181, 113, 11, 68, 17, 114, 140,
  261, 185, 265, 41, 262, 117, 53, 150, 77, 8, 50, 12, 78, 113, 249, 148, 253, 153, 277, 39, 250, 43, 272, 232, 161, 234, 159, 24, 471, 36, 309, 215, 92, 82, 0, 154, 75, 468, 301, 469,
  221, 466, 222, 269, 241, 175, 95, 15, 96, 170, 103, 321, 27, 173, 157, 265, 305, 334, 163, 470, 307, 47, 302, 226, 153, 23, 154, 441, 29, 435, 31, 5, 472, 309, 215, 92, 82, 0, 312, 243,
  59, 5, 175, 95, 15, 96, 159, 85, 13, 80, 55, 3, 1, 6, 63, 325, 173, 157, 170, 103, 265, 305, 249, 191, 154, 75, 468, 301, 469, 221, 471, 36, 319, 162, 230, 247, 359, 141, 464, 53,
  38, 244, 462, 153, 196, 119, 23, 154, 414, 189, 224, 257, 29, 192, 463, 72, 112, 55, 145, 307, 8, 50, 47, 302, 119, 473, 74, 311, 215, 92, 82, 0, 459, 111, 460, 285, 315, 275, 295, 287,
  44, 288, 272, 223, 187, 113, 17, 114, 185, 265, 287, 239, 155, 77, 59, 5, 175, 95, 15, 96, 159, 85, 13, 80, 55, 3, 1, 6, 63, 325, 170, 103, 321, 27, 173, 157, 265, 305, 249, 191,
  12, 78, 466, 220, 148, 253, 153, 277, 469, 300, 43, 272, 130, 61, 98, 33, 234, 159, 281, 237, 467, 37, 6, 34, 37, 240, 334, 163, 101, 293, 285, 295, 24, 160, 45, 290, 232, 251, 218, 141,
  289, 267, 39, 248, 320, 25, 446, 22, 113, 51, 78, 155, 23, 152, 226, 303, 326, 256, 47, 306, 138, 71, 121, 55, 145, 73, 8, 52, 11, 68, 117, 263, 140, 261, 41, 474, 145, 209, 290, 0,
  311, 231, 262, 233, 36, 234, 280, 271, 241, 179, 214, 181, 220, 295, 27, 176, 45, 292, 243, 267, 290, 269, 42, 475, 209, 60, 142, 290, 26, 0, 241, 179, 474, 145, 21, 140, 122, 57, 212, 177,
  9, 58, 27, 180, 83, 29, 93, 31, 5, 476, 69, 256, 138, 0, 305, 87, 134, 135, 137, 255, 20, 136, 40, 258, 164, 89, 167, 91, 14, 477, 55, 248, 324, 190, 0, 112, 193, 115, 253, 29,
  188, 39, 250, 414, 118, 199, 478, 311, 215, 92, 82, 0, 459, 111, 460, 285, 315, 275, 303, 15, 59, 5, 175, 95, 15, 96, 159, 85, 13, 80, 55, 3, 1, 6, 63, 325, 170, 103, 321, 27,
  173, 157, 265, 305, 249, 191, 187, 113, 287, 239, 295, 287, 17, 114, 44, 288, 182, 139, 185, 265, 272, 223, 473, 74, 146, 249, 149, 261, 152, 273, 41, 262, 43, 276, 117, 53, 141, 71, 282, 241,
  37, 236, 267, 219, 283, 291, 34, 220, 216, 143, 469, 300, 130, 61, 475, 209, 477, 55, 8, 50, 119, 303, 47, 306, 145, 73, 11, 68, 476, 256, 72, 17, 224, 155, 3, 18, 23, 152, 70, 25,
  77, 21, 337, 99, 4, 22, 16, 100, 75, 479, 313, 0, 459, 111, 460, 285, 188, 115, 296, 289, 17, 112, 44, 286, 181, 137, 184, 263, 271, 221, 418, 480, 101, 24, 154, 92, 0, 75, 23, 169,
  95, 4, 20, 15, 96, 77, 153, 173, 157, 23, 481, 29, 176, 221, 0, 469, 300, 130, 61, 216, 143, 83, 59, 92, 179, 9, 56, 27, 180, 122, 141, 214, 145, 21, 482, 27, 2, 301, 82, 0,
  304, 63, 278, 229, 130, 61, 82, 57, 85, 81, 9, 58, 13, 84, 126, 197, 57, 7, 162, 199, 1, 4, 30, 194, 53, 41, 105, 39, 254, 225, 7, 42, 35, 226, 104, 67, 132, 65, 10, 483,
  103, 208, 26, 221, 0, 90, 31, 179, 211, 5, 28, 32, 206, 481, 176, 240, 484, 25, 154, 75, 0, 479, 313, 459, 111, 303, 15, 149, 261, 154, 309, 48, 310, 187, 113, 17, 114, 185, 265, 41,
  262, 141, 71, 182, 139, 70, 19, 79, 157, 3, 16, 23, 152, 72, 257, 223, 255, 476, 69, 40, 258, 11, 72, 139, 485, 154, 26, 75, 92, 0, 315, 275, 479, 313, 460, 285, 154, 309, 48, 310,
  295, 287, 44, 288, 272, 223, 152, 273, 43, 276, 282, 241, 287, 239, 37, 236, 267, 219, 34, 220, 469, 300, 130, 61, 283, 291, 216, 143, 475, 209, 483, 103, 484, 25, 480, 101, 337, 99, 16, 486,
  155, 70, 138, 214, 92, 0, 224, 257, 339, 306, 476, 69, 145, 73, 11, 487, 75, 92, 82, 0, 315, 275, 479, 313, 459, 111, 460, 285, 304, 63, 302, 9, 146, 249, 149, 261, 152, 273, 154, 309,
  43, 276, 48, 310, 282, 241, 187, 113, 287, 239, 295, 287, 478, 215, 17, 114, 37, 236, 44, 288, 182, 139, 185, 265, 267, 219, 272, 223, 41, 262, 34, 220, 117, 53, 141, 71, 469, 300, 130, 61,
  278, 229, 486, 155, 485, 26, 82, 57, 85, 81, 482, 2, 9, 58, 13, 84, 52, 39, 58, 213, 61, 321, 126, 197, 162, 199, 33, 216, 30, 194, 250, 193, 254, 225, 35, 226, 132, 65, 10, 66,
  104, 43, 7, 40, 64, 11, 2, 12, 68, 325, 50, 322, 252, 191, 29, 188, 477, 55, 110, 51, 8, 488, 301, 294, 32, 214, 27, 82, 0, 304, 63, 302, 9, 312, 243, 85, 81, 13, 84, 162,
  199, 82, 57, 130, 61, 278, 229, 482, 2, 9, 58, 52, 39, 58, 213, 61, 321, 126, 197, 33, 216, 30, 194, 250, 193, 254, 225, 35, 226, 132, 65, 10, 66, 104, 43, 7, 40, 64, 11, 2,
  12, 68, 325, 50, 322, 252, 191, 29, 188, 414, 118, 196, 245, 38, 246, 230, 163, 319, 37, 6, 34, 101, 293, 329, 271, 45, 290, 444, 140, 218, 489, 311, 214, 30, 27, 74, 82, 0, 460, 285,
  315, 275, 314, 203, 306, 129, 85, 81, 13, 84, 162, 199, 88, 99, 82, 57, 155, 77, 287, 239, 295, 287, 12, 78, 44, 288, 148, 253, 153, 277, 259, 205, 272, 223, 43, 272, 31, 200, 98, 33,
  234, 159, 281, 237, 260, 297, 37, 240, 285, 295, 488, 301, 374, 227, 469, 221, 46, 298, 34, 218, 129, 59, 215, 141, 9, 60, 386, 41, 360, 37, 334, 163, 24, 160, 470, 307, 232, 251, 39, 248,
  113, 51, 332, 118, 191, 131, 194, 191, 19, 132, 210, 325, 406, 4, 62, 323, 50, 320, 251, 189, 29, 192, 388, 53, 112, 55, 8, 490, 162, 158, 54, 188, 220, 264, 214, 74, 0, 24, 160, 470,
  307, 232, 251, 388, 53, 8, 50, 113, 249, 116, 261, 39, 252, 41, 262, 148, 79, 150, 77, 12, 491, 163, 40, 220, 198, 30, 98, 82, 0, 334, 36, 359, 141, 360, 492, 54, 188, 162, 220, 264,
  214, 74, 0, 315, 275, 470, 307, 388, 53, 490, 158, 8, 50, 234, 273, 116, 261, 43, 276, 41, 262, 153, 79, 150, 77, 12, 493, 188, 162, 74, 220, 264, 214, 0, 315, 275, 305, 87, 492, 54,
  109, 91, 112, 193, 115, 253, 14, 88, 29, 190, 164, 137, 194, 119, 418, 262, 332, 249, 150, 77, 39, 250, 12, 78, 232, 161, 153, 277, 24, 158, 43, 272, 234, 494, 324, 320, 226, 85, 0, 162,
  199, 406, 4, 50, 322, 62, 495, 162, 300, 264, 214, 85, 74, 0, 306, 129, 312, 243, 315, 275, 469, 221, 374, 227, 493, 188, 193, 117, 251, 321, 494, 324, 210, 133, 19, 130, 191, 119, 332, 249,
  18, 120, 197, 247, 200, 253, 38, 244, 39, 250, 229, 161, 147, 77, 24, 158, 12, 78, 234, 273, 153, 277, 43, 496, 300, 264, 214, 85, 176, 56, 74, 0, 469, 221, 362, 145, 495, 162, 334, 36,
  359, 141, 357, 181, 21, 142, 27, 178, 213, 497, 220, 36, 222, 60, 27, 0, 34, 218, 215, 141, 383, 293, 444, 270, 329, 498, 301, 236, 214, 27, 82, 0, 304, 63, 302, 9, 312, 243, 315, 275,
  85, 81, 13, 84, 162, 199, 82, 57, 130, 61, 275, 223, 278, 229, 482, 2, 9, 58, 52, 39, 58, 213, 61, 321, 126, 197, 33, 216, 30, 194, 250, 193, 254, 225, 35, 226, 132, 65, 10, 66,
  104, 43, 7, 40, 64, 11, 2, 12, 68, 325, 50, 322, 252, 191, 29, 188, 414, 118, 196, 245, 38, 246, 230, 163, 319, 37, 497, 220, 268, 239, 37, 240, 282, 277, 285, 295, 43, 272, 488, 32,
  98, 499, 27, 92, 82, 0, 479, 313, 459, 111, 487, 75, 82, 57, 85, 81, 91, 177, 321, 102, 13, 84, 90, 31, 170, 97, 15, 94, 175, 215, 489, 311, 48, 308, 286, 237, 498, 301, 469, 221,
  496, 264, 142, 73, 185, 115, 461, 136, 17, 112, 181, 500, 265, 220, 0, 459, 111, 142, 73, 185, 115, 461, 136, 17, 112, 181, 501, 25, 220, 154, 0, 303, 15, 70, 19, 79, 157, 3, 16, 23,
  152, 72, 257, 223, 255, 463, 72, 40, 258, 139, 502, 163, 209, 220, 0, 334, 36, 359, 141, 356, 503, 214, 162, 300, 74, 82, 0, 306, 129, 312, 243, 315, 275, 469, 221, 500, 265, 493, 188, 495,
  85, 193, 117, 248, 213, 251, 321, 13, 80, 33, 216, 55, 3, 60, 7, 1, 4, 62, 323, 50, 324, 210, 133, 19, 130, 191, 119, 332, 249, 18, 120, 197, 247, 200, 253, 38, 244, 39, 250, 229,
  161, 147, 77, 24, 158, 12, 78, 234, 273, 153, 277, 43, 504, 215, 92, 82, 0, 479, 313, 472, 309, 478, 311, 48, 505, 300, 154, 92, 82, 0, 504, 215, 499, 27, 487, 75, 469, 221, 501, 25,
  480, 101, 503, 162, 334, 36, 359, 141, 502, 209, 357, 181, 337, 99, 16, 102, 90, 31, 179, 211, 5, 28, 32, 206, 92, 179, 240, 177, 27, 506, 324, 6, 320, 58, 82, 0, 50, 322, 62, 5,
  1, 2, 393, 85, 55, 81, 13, 507, 208, 140, 100, 24, 220, 92, 82, 0, 306, 129, 312, 243, 315, 275, 500, 265, 504, 215, 499, 27, 487, 75, 337, 99, 16, 102, 90, 31, 179, 211, 5, 28,
  32, 206, 83, 59, 92, 179, 240, 177, 27, 180, 357, 37, 334, 163, 493, 188, 193, 117, 248, 213, 251, 321, 33, 216, 60, 7, 506, 324, 210, 133, 19, 130, 191, 119, 332, 249, 18, 120, 197, 247,
  200, 253, 38, 244, 39, 250, 229, 161, 147, 77, 24, 158, 12, 78, 234, 273, 153, 277, 43, 508, 118, 116, 162, 74, 0, 312, 243, 315, 275, 332, 249, 18, 120, 197, 247, 200, 253, 38, 244, 39,
  250, 229, 161, 147, 77, 24, 158, 12, 78, 234, 273, 153, 277, 43, 509, 220, 154, 92, 82, 0, 306, 129, 505, 300, 275, 223, 504, 215, 499, 27, 487, 75, 500, 265, 501, 25, 34, 218, 480, 101,
  215, 141, 507, 208, 502, 163, 493, 188, 193, 117, 248, 213, 251, 321, 33, 216, 60, 7, 508, 118, 191, 131, 19, 132, 210, 325, 50, 322, 506, 58, 62, 5, 83, 29, 1, 2, 5, 30, 55, 81,
  87, 85, 13, 510, 324, 6, 320, 26, 82, 0, 50, 322, 506, 58, 62, 5, 83, 29, 1, 2, 5, 30, 55, 81, 87, 85, 13, 511, 209, 37, 142, 60, 26, 0, 475, 290, 356, 140, 218, 512,
  102, 208, 100, 306, 50, 214, 92, 0, 303, 15, 459, 111, 16, 98, 337, 24, 340, 152, 70, 19, 226, 303, 3, 16, 47, 304, 72, 257, 120, 53, 336, 68, 8, 54, 345, 261, 476, 138, 118, 265,
  41, 262, 182, 115, 184, 113, 17, 513, 189, 154, 92, 82, 0, 306, 129, 509, 220, 216, 143, 505, 300, 130, 61, 504, 215, 499, 27, 487, 75, 110, 51, 193, 117, 248, 213, 251, 321, 33, 216, 60,
  7, 176, 97, 266, 307, 15, 94, 169, 101, 510, 324, 210, 133, 19, 130, 191, 119, 508, 162, 334, 36, 511, 209, 512, 102, 483, 514, 263, 72, 256, 0, 459, 111, 141, 71, 184, 113, 11, 68, 17,
  114, 476, 138, 182, 515, 25, 252, 154, 74, 0, 303, 15, 305, 87, 70, 19, 79, 157, 3, 16, 23, 152, 72, 257, 223, 255, 40, 258, 139, 73, 167, 91, 14, 88, 108, 53, 345, 261, 514, 263,
  41, 264, 118, 55, 151, 79, 8, 50, 12, 76, 113, 249, 147, 251, 39, 516, 24, 102, 208, 154, 92, 0, 480, 101, 337, 99, 16, 517, 25, 238, 154, 26, 74, 0, 479, 313, 315, 275, 515, 252,
  148, 79, 233, 163, 12, 76, 319, 37, 155, 311, 48, 308, 286, 237, 37, 240, 282, 277, 285, 295, 43, 272, 98, 33, 6, 34, 101, 293, 320, 140, 45, 290, 218, 518, 208, 24, 221, 154, 26, 92,
  0, 483, 103, 516, 519, 136, 262, 54, 24, 188, 154, 214, 0, 377, 153, 23, 156, 228, 307, 388, 53, 333, 51, 8, 520, 262, 54, 214, 24, 188, 154, 0, 459, 111, 519, 136, 135, 71, 181, 113,
  17, 114, 185, 265, 41, 260, 116, 51, 140, 69, 8, 52, 11, 72, 388, 306, 145, 521, 253, 24, 188, 154, 214, 74, 0, 115, 55, 148, 79, 12, 76, 150, 263, 520, 522, 154, 92, 82, 0, 315,
  275, 504, 215, 499, 27, 487, 75, 505, 300, 130, 61, 509, 220, 216, 143, 268, 239, 513, 189, 517, 25, 518, 208, 475, 290, 511, 37, 283, 237, 334, 163, 37, 240, 282, 277, 43, 272, 234, 159, 24,
  160, 232, 251, 521, 253, 39, 248, 113, 51, 332, 118, 194, 191, 29, 192, 112, 55, 520, 262, 8, 52, 117, 523, 291, 136, 36, 180, 28, 262, 94, 0, 100, 33, 218, 141, 6, 34, 382, 292, 101,
  524, 277, 238, 74, 0, 479, 313, 153, 79, 282, 241, 12, 76, 37, 236, 155, 311, 286, 309, 48, 525, 53, 28, 155, 214, 26, 74, 92, 0, 315, 275, 305, 87, 5, 30, 93, 181, 224, 257, 339,
  306, 145, 73, 463, 220, 268, 239, 524, 277, 43, 272, 281, 237, 37, 240, 285, 295, 98, 33, 469, 300, 130, 61, 266, 217, 33, 212, 248, 189, 514, 263, 172, 95, 15, 96, 170, 103, 228, 157, 227,
  305, 108, 89, 111, 191, 14, 90, 29, 192, 165, 139, 253, 325, 486, 70, 467, 37, 135, 137, 523, 291, 6, 34, 101, 293, 45, 526, 28, 155, 214, 26, 74, 92, 0, 315, 275, 459, 111, 224, 257,
  339, 306, 145, 73, 463, 220, 268, 239, 524, 277, 43, 272, 281, 237, 37, 240, 285, 295, 98, 33, 514, 263, 121, 55, 172, 95, 5, 30, 93, 181, 525, 53, 8, 50, 113, 249, 116, 261, 41, 264,
  151, 79, 185, 115, 12, 76, 17, 112, 147, 251, 181, 137, 39, 252, 233, 163, 319, 37, 6, 34, 523, 291, 101, 293, 45, 527, 51, 252, 262, 74, 0, 113, 249, 116, 261, 39, 250, 41, 264, 147,
  77, 151, 79, 12, 528, 92, 82, 0, 310, 183, 311, 231, 315, 275, 487, 75, 499, 27, 504, 215, 522, 154, 224, 257, 339, 306, 121, 55, 145, 73, 266, 217, 463, 220, 514, 263, 33, 212, 268, 239,
  248, 189, 524, 277, 43, 272, 98, 33, 526, 28, 89, 101, 92, 179, 481, 176, 325, 24, 407, 210, 243, 267, 263, 235, 36, 232, 279, 269, 42, 270, 247, 187, 28, 184, 96, 35, 6, 36, 319, 162,
  233, 253, 527, 51, 8, 52, 111, 191, 464, 324, 29, 192, 253, 529, 26, 221, 37, 82, 0, 469, 300, 130, 61, 216, 143, 528, 92, 157, 81, 13, 84, 87, 31, 168, 99, 5, 28, 511, 209, 89,
  101, 483, 103, 16, 530, 221, 163, 252, 262, 74, 82, 0, 312, 243, 304, 63, 302, 9, 230, 247, 38, 244, 196, 119, 334, 36, 528, 92, 157, 81, 13, 84, 162, 199, 469, 300, 130, 61, 278, 229,
  529, 26, 82, 57, 482, 2, 9, 58, 52, 39, 61, 321, 126, 197, 30, 194, 254, 225, 35, 226, 132, 65, 10, 66, 104, 43, 7, 40, 64, 11, 2, 12, 68, 325, 464, 53, 414, 189, 50, 322,
  415, 531, 163, 252, 50, 262, 74, 82, 0, 302, 9, 305, 87, 528, 92, 157, 81, 13, 84, 162, 199, 87, 31, 168, 99, 530, 221, 491, 40, 64, 11, 418, 136, 2, 12, 164, 89, 68, 325, 14,
  90, 464, 53, 109, 55, 8, 532, 41, 324, 220, 36, 82, 0, 528, 92, 157, 81, 13, 84, 162, 199, 57, 7, 53, 5, 386, 61, 1, 2, 406, 226, 61, 321, 374, 300, 510, 26, 275, 223, 497,
  533, 220, 252, 50, 262, 74, 82, 0, 305, 87, 306, 129, 531, 163, 319, 37, 528, 92, 157, 81, 13, 84, 57, 7, 500, 265, 418, 136, 164, 89, 14, 90, 109, 55, 8, 52, 114, 251, 39, 248,
  332, 118, 191, 131, 19, 132, 210, 325, 532, 41, 372, 3, 1, 4, 59, 215, 62, 323, 493, 188, 50, 320, 251, 534, 252, 50, 262, 74, 82, 0, 315, 275, 306, 129, 528, 92, 157, 81, 13, 84,
  87, 31, 57, 7, 174, 213, 531, 163, 319, 37, 533, 220, 268, 239, 469, 300, 524, 277, 130, 61, 43, 272, 98, 33, 234, 159, 281, 237, 6, 34, 24, 160, 37, 240, 101, 293, 232, 251, 285, 295,
  329, 271, 45, 290, 39, 248, 218, 141, 332, 118, 444, 27, 191, 131, 194, 191, 5, 28, 19, 132, 83, 59, 210, 325, 393, 4, 506, 320, 59, 215, 251, 189, 33, 216, 29, 192, 250, 535, 325, 190,
  162, 74, 0, 306, 129, 210, 133, 253, 193, 19, 130, 29, 188, 191, 119, 193, 117, 508, 536, 58, 324, 53, 82, 0, 528, 92, 157, 81, 13, 84, 57, 7, 174, 213, 393, 4, 506, 320, 59, 215,
  251, 189, 33, 216, 388, 306, 266, 537, 301, 27, 236, 36, 74, 0, 315, 275, 130, 61, 275, 223, 497, 220, 268, 239, 524, 277, 37, 240, 43, 272, 285, 295, 98, 33, 6, 34, 101, 293, 329, 271,
  45, 290, 444, 140, 218, 538, 50, 262, 74, 82, 0, 479, 313, 528, 92, 157, 81, 13, 84, 162, 199, 87, 31, 534, 252, 115, 55, 148, 79, 233, 163, 8, 52, 12, 76, 319, 37, 111, 191, 155,
  311, 48, 308, 286, 237, 535, 325, 536, 58, 83, 29, 5, 26, 537, 301, 374, 227, 503, 214, 406, 4, 59, 539, 262, 74, 82, 0, 459, 111, 479, 313, 528, 92, 157, 81, 13, 84, 87, 31, 174,
  213, 171, 153, 538, 50, 116, 261, 527, 252, 41, 264, 148, 79, 233, 163, 185, 115, 500, 220, 12, 76, 319, 37, 17, 112, 469, 300, 155, 311, 181, 137, 48, 308, 333, 306, 286, 237, 266, 217, 537,
  27, 33, 214, 5, 28, 59, 5, 249, 191, 83, 59, 535, 325, 393, 540, 162, 74, 82, 0, 315, 275, 539, 262, 150, 77, 12, 78, 153, 277, 43, 272, 281, 237, 234, 159, 148, 253, 117, 53, 528,
  92, 157, 81, 13, 84, 57, 7, 319, 37, 24, 160, 232, 251, 39, 248, 113, 51, 332, 118, 8, 54, 194, 191, 112, 193, 535, 325, 29, 188, 251, 321, 494, 226, 510, 26, 374, 300, 537, 541, 307,
  263, 152, 0, 145, 73, 228, 157, 514, 256, 23, 154, 224, 542, 214, 27, 74, 82, 0, 315, 275, 91, 177, 82, 57, 539, 262, 150, 77, 12, 78, 153, 277, 43, 272, 281, 237, 151, 265, 528, 92,
  157, 81, 13, 84, 498, 301, 496, 543, 27, 74, 82, 0, 312, 243, 302, 9, 304, 63, 528, 92, 171, 153, 539, 262, 541, 307, 540, 162, 230, 247, 38, 244, 196, 119, 117, 53, 157, 81, 13, 84,
  162, 199, 87, 31, 57, 7, 168, 99, 82, 57, 542, 214, 59, 5, 249, 191, 265, 305, 1, 2, 47, 302, 52, 39, 119, 51, 8, 54, 112, 193, 29, 188, 414, 324, 68, 13, 2, 10, 64, 41,
  491, 220, 7, 42, 469, 300, 104, 67, 130, 61, 278, 229, 10, 64, 9, 58, 132, 227, 126, 197, 35, 224, 30, 194, 254, 544, 74, 82, 0, 528, 92, 157, 81, 13, 84, 87, 31, 168, 99, 540,
  162, 334, 36, 543, 27, 5, 28, 529, 221, 89, 101, 92, 179, 359, 141, 502, 209, 16, 102, 357, 181, 179, 211, 27, 176, 32, 206, 240, 545, 26, 82, 0, 460, 285, 479, 313, 315, 275, 544, 74,
  152, 273, 43, 276, 282, 241, 154, 309, 48, 310, 287, 239, 37, 236, 267, 219, 295, 287, 44, 288, 272, 223, 34, 220, 469, 300, 130, 61, 216, 143, 283, 291, 528, 92, 157, 81, 13, 84, 87, 31,
  168, 99, 5, 28, 475, 209, 89, 101, 483, 103, 16, 546, 82, 0, 315, 275, 479, 313, 459, 111, 460, 285, 304, 63, 302, 9, 528, 92, 157, 81, 171, 153, 174, 213, 13, 84, 162, 199, 544, 74,
  146, 249, 149, 261, 152, 273, 154, 309, 43, 276, 48, 310, 282, 241, 187, 113, 287, 239, 295, 287, 17, 114, 37, 236, 44, 288, 185, 265, 267, 219, 272, 223, 41, 262, 34, 220, 117, 53, 541, 307,
  469, 300, 130, 61, 278, 229, 545, 26, 82, 57, 482, 2, 9, 58, 52, 39, 61, 321, 126, 197, 30, 194, 254, 225, 35, 226, 132, 65, 10, 66, 104, 43, 7, 40, 64, 11, 2, 12, 68, 325,
  50, 322, 252, 191, 477, 55, 8, 50, 110, 189, 119, 303, 29, 192, 47, 304, 250, 217, 265, 215, 33, 547, 5, 0, 546, 82, 56, 548, 29, 0, 546, 82, 86, 549, 95, 0, 546, 82, 158, 550,
  197, 0, 546, 82, 161, 551, 324, 217, 75, 0, 479, 313, 459, 111, 547, 5, 60, 7, 1, 2, 61, 321, 250, 193, 149, 261, 154, 309, 48, 310, 187, 113, 17, 114, 185, 265, 41, 262, 117, 53,
  146, 249, 50, 322, 252, 191, 477, 55, 29, 188, 8, 50, 110, 552, 217, 75, 228, 0, 547, 5, 546, 82, 302, 9, 304, 63, 60, 7, 1, 2, 52, 39, 551, 324, 68, 13, 368, 194, 2, 10,
  254, 225, 64, 41, 35, 226, 7, 42, 132, 65, 104, 67, 10, 553, 325, 228, 0, 546, 82, 302, 9, 304, 63, 68, 13, 368, 194, 2, 10, 105, 39, 254, 225, 64, 41, 35, 226, 7, 42, 132,
  65, 104, 67, 10, 554, 263, 54, 304, 152, 0, 117, 53, 541, 307, 8, 50, 47, 302, 119, 555, 51, 262, 301, 27, 0, 459, 111, 479, 313, 116, 261, 41, 264, 185, 115, 17, 112, 187, 311, 48,
  308, 154, 75, 286, 237, 527, 252, 537, 36, 233, 163, 319, 556, 309, 36, 301, 27, 0, 154, 75, 286, 237, 537, 557, 54, 304, 152, 221, 27, 0, 479, 313, 459, 111, 315, 275, 469, 300, 278, 229,
  553, 325, 268, 239, 554, 263, 555, 51, 8, 52, 464, 163, 319, 37, 556, 309, 48, 310, 187, 113, 17, 114, 185, 265, 41, 260, 149, 75, 524, 277, 537, 236, 43, 272, 281, 558, 215, 152, 221, 27,
  0, 315, 275, 312, 243, 469, 300, 278, 229, 553, 325, 268, 239, 249, 191, 265, 305, 557, 54, 112, 193, 477, 248, 29, 188, 146, 75, 414, 118, 524, 277, 196, 245, 43, 272, 38, 246, 281, 237, 230,
  163, 537, 36, 319, 559, 217, 221, 27, 0, 547, 5, 315, 275, 312, 243, 469, 300, 278, 229, 553, 325, 268, 239, 60, 7, 250, 193, 551, 75, 1, 2, 524, 277, 61, 321, 43, 272, 50, 322, 281,
  237, 252, 191, 537, 36, 29, 188, 319, 162, 414, 118, 230, 247, 196, 245, 38, 560, 154, 101, 92, 252, 74, 0, 515, 25, 480, 561, 214, 74, 221, 27, 0, 315, 275, 549, 95, 469, 300, 278, 229,
  553, 325, 268, 239, 524, 277, 43, 272, 281, 237, 537, 36, 319, 162, 464, 53, 233, 253, 559, 217, 88, 99, 33, 212, 174, 93, 15, 96, 170, 103, 16, 100, 560, 154, 224, 257, 339, 306, 121, 55,
  145, 73, 8, 50, 514, 263, 555, 562, 74, 221, 27, 0, 315, 275, 312, 243, 549, 95, 469, 300, 278, 229, 553, 325, 268, 239, 88, 99, 524, 277, 43, 272, 281, 237, 537, 36, 319, 162, 230, 247,
  233, 253, 464, 53, 38, 244, 196, 119, 414, 189, 561, 214, 249, 191, 265, 305, 558, 152, 29, 192, 171, 93, 226, 303, 112, 55, 15, 96, 47, 306, 8, 50, 170, 103, 145, 73, 555, 262, 16, 100,
  514, 256, 560, 154, 224, 563, 215, 221, 27, 0, 479, 313, 459, 111, 549, 95, 562, 74, 149, 261, 154, 309, 48, 310, 187, 113, 17, 114, 185, 265, 41, 262, 88, 99, 265, 305, 558, 152, 77, 21,
  171, 93, 226, 303, 15, 96, 47, 306, 170, 103, 145, 73, 16, 100, 514, 256, 75, 23, 224, 155, 4, 24, 484, 564, 221, 27, 0, 479, 313, 459, 111, 549, 95, 88, 99, 559, 217, 562, 74, 149,
  261, 154, 309, 48, 310, 187, 113, 17, 114, 182, 139, 185, 265, 41, 262, 141, 71, 563, 215, 33, 212, 174, 93, 15, 96, 486, 155, 170, 103, 484, 25, 16, 100, 480, 565, 75, 220, 0, 315, 275,
  479, 313, 460, 285, 152, 273, 154, 309, 43, 276, 48, 310, 282, 241, 287, 239, 295, 287, 37, 236, 44, 288, 267, 219, 272, 223, 34, 566, 92, 214, 252, 27, 0, 549, 95, 564, 221, 565, 75, 88,
  99, 15, 96, 170, 103, 16, 100, 560, 154, 224, 257, 339, 306, 463, 72, 145, 567, 301, 217, 236, 27, 0, 547, 5, 312, 243, 60, 7, 1, 2, 61, 321, 250, 193, 564, 221, 565, 75, 278, 229,
  537, 36, 553, 325, 319, 162, 50, 322, 230, 247, 252, 191, 38, 244, 29, 188, 196, 119, 414, 568, 214, 311, 27, 0, 315, 275, 314, 203, 460, 285, 547, 5, 564, 221, 295, 287, 44, 288, 272, 223,
  34, 218, 215, 141, 259, 205, 31, 200, 260, 297, 565, 75, 287, 239, 524, 277, 43, 272, 281, 237, 155, 77, 12, 78, 148, 253, 500, 265, 91, 177, 82, 57, 566, 92, 174, 213, 33, 216, 60, 7,
  1, 2, 567, 301, 362, 145, 46, 298, 21, 142, 129, 59, 213, 179, 9, 60, 27, 180, 386, 41, 357, 37, 372, 324, 334, 163, 535, 190, 493, 188, 194, 119, 193, 117, 508, 569, 300, 311, 27, 0,
  314, 203, 460, 285, 550, 197, 546, 82, 568, 214, 249, 191, 564, 221, 295, 287, 44, 288, 272, 223, 34, 218, 215, 141, 259, 205, 31, 200, 260, 297, 565, 75, 91, 177, 82, 57, 362, 145, 46, 298,
  21, 142, 129, 59, 213, 179, 9, 60, 27, 180, 381, 228, 357, 37, 376, 324, 334, 163, 535, 570, 311, 27, 0, 460, 285, 315, 275, 312, 243, 549, 95, 564, 221, 565, 75, 287, 239, 295, 287, 524,
  277, 44, 288, 43, 272, 272, 223, 281, 237, 34, 218, 215, 141, 568, 214, 249, 191, 265, 305, 569, 300, 278, 229, 537, 36, 553, 325, 319, 162, 230, 247, 464, 53, 38, 244, 196, 119, 414, 189, 29,
  192, 112, 55, 8, 50, 555, 262, 554, 152, 171, 93, 462, 102, 15, 96, 170, 571, 304, 263, 54, 140, 220, 0, 549, 95, 565, 75, 554, 152, 171, 93, 462, 102, 15, 96, 170, 572, 214, 301, 27,
  0, 479, 313, 564, 221, 565, 75, 570, 311, 48, 308, 286, 237, 537, 36, 319, 162, 233, 253, 567, 217, 566, 92, 33, 212, 174, 573, 301, 27, 0, 479, 313, 312, 243, 570, 311, 48, 308, 286, 237,
  564, 221, 565, 75, 275, 223, 278, 229, 537, 36, 34, 218, 553, 325, 319, 162, 215, 141, 230, 247, 464, 53, 38, 244, 196, 119, 414, 189, 572, 214, 249, 191, 265, 305, 29, 192, 112, 55, 8, 50,
  571, 263, 555, 574, 163, 27, 0, 564, 221, 82, 57, 573, 301, 362, 145, 91, 177, 334, 36, 359, 141, 357, 181, 21, 142, 27, 178, 213, 575, 27, 0, 550, 197, 546, 82, 306, 129, 82, 57, 564,
  221, 500, 265, 565, 75, 573, 301, 374, 227, 373, 199, 30, 194, 254, 225, 35, 228, 376, 324, 210, 133, 19, 130, 191, 119, 574, 163, 535, 190, 508, 116, 249, 215, 193, 189, 493, 576, 30, 0, 575,
  27, 548, 29, 5, 577, 61, 0, 576, 30, 84, 578, 103, 0, 576, 30, 90, 579, 181, 0, 576, 30, 93, 580, 162, 140, 220, 74, 0, 579, 181, 575, 27, 549, 95, 578, 103, 500, 265, 319, 37,
  383, 293, 378, 267, 446, 22, 75, 101, 78, 155, 16, 98, 168, 93, 15, 96, 173, 157, 176, 217, 23, 152, 462, 304, 265, 215, 33, 212, 493, 188, 248, 581, 325, 6, 152, 37, 140, 220, 0, 546,
  82, 302, 9, 68, 13, 368, 194, 2, 10, 364, 40, 64, 582, 93, 214, 118, 37, 140, 220, 0, 171, 153, 174, 213, 416, 2, 33, 216, 61, 321, 60, 7, 250, 193, 581, 325, 414, 189, 50, 322,
  29, 190, 252, 583, 214, 140, 220, 74, 0, 312, 243, 575, 27, 548, 29, 578, 103, 580, 162, 230, 247, 38, 244, 196, 119, 502, 209, 334, 36, 233, 253, 582, 93, 526, 155, 515, 25, 516, 584, 325,
  152, 37, 140, 220, 0, 63, 7, 581, 585, 140, 220, 74, 0, 577, 61, 575, 27, 578, 103, 312, 243, 580, 162, 230, 247, 334, 36, 38, 244, 196, 119, 583, 214, 249, 191, 265, 305, 462, 153, 584,
  325, 464, 53, 414, 189, 467, 156, 29, 192, 228, 307, 112, 55, 47, 302, 8, 50, 119, 586, 220, 74, 0, 546, 82, 500, 265, 585, 140, 359, 163, 375, 324, 535, 190, 194, 119, 249, 215, 508, 116,
  493, 188, 193, 587, 191, 290, 74, 0, 577, 61, 315, 275, 547, 5, 548, 29, 575, 27, 586, 220, 268, 239, 524, 277, 43, 272, 98, 33, 281, 237, 37, 240, 285, 295, 45, 292, 101, 35, 6, 36,
  319, 162, 233, 253, 216, 143, 475, 209, 469, 300, 278, 229, 553, 325, 249, 215, 252, 323, 50, 320, 61, 3, 1, 6, 60, 217, 33, 212, 174, 93, 526, 155, 515, 25, 518, 588, 214, 290, 74, 0,
  577, 61, 315, 275, 312, 243, 548, 29, 575, 27, 586, 220, 469, 300, 278, 229, 553, 325, 268, 239, 524, 277, 43, 272, 98, 33, 281, 237, 37, 240, 285, 295, 45, 292, 101, 35, 6, 36, 319, 162,
  230, 247, 38, 244, 196, 119, 414, 189, 587, 191, 29, 192, 250, 217, 233, 253, 216, 143, 475, 209, 33, 212, 174, 93, 526, 155, 515, 25, 518, 589, 290, 74, 0, 315, 275, 312, 243, 578, 103, 575,
  27, 577, 61, 586, 220, 268, 239, 524, 277, 43, 272, 281, 237, 37, 240, 285, 295, 98, 33, 469, 300, 278, 229, 553, 325, 45, 292, 101, 35, 6, 36, 319, 162, 230, 247, 464, 53, 38, 244, 196,
  119, 414, 189, 587, 191, 29, 192, 112, 55, 8, 50, 119, 303, 588, 214, 265, 305, 47, 306, 467, 156, 228, 590, 163, 215, 74, 0, 312, 243, 578, 103, 575, 27, 577, 61, 265, 305, 249, 191, 586,
  220, 469, 300, 278, 229, 553, 325, 230, 247, 334, 36, 464, 53, 38, 244, 467, 156, 196, 119, 228, 307, 414, 189, 47, 302, 29, 192, 119, 51, 112, 55, 8, 591, 215, 74, 0, 315, 275, 575, 27,
  578, 103, 549, 95, 459, 111, 589, 290, 289, 267, 218, 141, 586, 220, 268, 239, 524, 277, 43, 272, 234, 159, 98, 33, 265, 305, 590, 163, 319, 37, 24, 160, 6, 34, 232, 251, 101, 293, 320, 25,
  446, 22, 75, 101, 78, 155, 16, 98, 168, 93, 15, 96, 173, 157, 23, 152, 226, 303, 326, 256, 47, 306, 138, 71, 121, 55, 145, 73, 11, 68, 324, 136, 140, 261, 181, 113, 17, 114, 185, 265,
  41, 262, 117, 53, 150, 77, 8, 50, 12, 78, 113, 249, 148, 253, 39, 592, 162, 74, 0, 315, 275, 575, 27, 578, 103, 549, 95, 305, 87, 591, 215, 589, 290, 289, 267, 218, 141, 586, 220, 268,
  239, 524, 277, 43, 272, 234, 159, 98, 33, 319, 37, 24, 160, 6, 34, 232, 251, 101, 293, 320, 25, 446, 22, 75, 101, 78, 155, 16, 98, 168, 93, 15, 96, 173, 157, 176, 217, 23, 152, 33,
  212, 326, 256, 248, 189, 166, 89, 521, 253, 14, 90, 39, 248, 109, 55, 113, 51, 520, 262, 8, 52, 117, 593, 92, 74, 0, 577, 61, 548, 29, 575, 27, 586, 220, 216, 143, 592, 162, 334, 36,
  511, 209, 233, 253, 591, 215, 526, 155, 515, 25, 518, 594, 74, 0, 312, 243, 547, 5, 586, 220, 469, 300, 278, 229, 553, 325, 591, 215, 592, 162, 230, 247, 38, 244, 196, 119, 414, 189, 593, 92,
  174, 213, 33, 216, 60, 7, 250, 193, 1, 2, 61, 321, 50, 322, 29, 190, 252, 595, 249, 0, 594, 74, 146, 596, 261, 0, 594, 74, 149, 597, 309, 0, 594, 74, 154, 598, 220, 0, 594, 74,
  565, 599, 310, 0, 597, 309, 479, 313, 48, 600, 300, 0, 598, 220, 469, 601, 113, 0, 599, 310, 187, 602, 229, 0, 600, 300, 278, 603, 114, 0, 601, 113, 459, 111, 17, 604, 325, 0, 602, 229,
  553, 605, 217, 0, 602, 229, 594, 74, 552, 606, 139, 0, 603, 114, 182, 607, 265, 0, 603, 114, 185, 608, 262, 0, 607, 265, 596, 261, 41, 609, 53, 0, 608, 262, 117, 610, 71, 0, 608, 262,
  141, 611, 214, 0, 605, 217, 575, 27, 594, 74, 606, 139, 610, 71, 33, 212, 174, 93, 485, 154, 486, 612, 191, 0, 611, 214, 249, 613, 305, 0, 611, 214, 265, 614, 55, 0, 612, 191, 595, 249,
  604, 325, 477, 615, 50, 0, 614, 55, 609, 53, 8, 616, 152, 0, 614, 55, 613, 305, 608, 262, 554, 617, 303, 0, 615, 50, 119, 618, 93, 0, 616, 152, 171, 619, 306, 0, 617, 303, 613, 305,
  47, 620, 154, 0, 618, 93, 594, 74, 575, 27, 485, 621, 73, 0, 619, 306, 145, 622, 257, 0, 620, 154, 224, 623, 0, 621, 73, 622, 257, 608, 262, 514]

set_option maxRecDepth 200000 in
theorem unsat : ¬ FormulaSat Fm := check_sound Fm fk toks (by decide +kernel)

def asg (col : ℕ → Fin 3) : ℕ → Bool := fun y => decide ((col ((y - 1) / 3)).val = (y - 1) % 3)

theorem asg_x (col : ℕ → Fin 3) (v c : ℕ) (hc : c < 3) : asg col (xv v c) = decide ((col v).val = c) := by
  unfold asg xv
  have h1 : (3 * v + c + 1 - 1) / 3 = v := by omega
  have h2 : (3 * v + c + 1 - 1) % 3 = c := by omega
  rw [h1, h2]

theorem lv_pos (a : ℕ → Bool) (y : ℕ) : litVal a (2 * y) = a y := by
  unfold litVal
  have h1 : 2 * y / 2 = y := by omega
  have h2 : 2 * y % 2 = 0 := by omega
  rw [h1, h2]; cases a y <;> rfl

theorem lv_neg (a : ℕ → Bool) (y : ℕ) : litVal a (2 * y + 1) = !a y := by
  unfold litVal
  have h1 : (2 * y + 1) / 2 = y := by omega
  have h2 : (2 * y + 1) % 2 = 1 := by omega
  rw [h1, h2]; cases a y <;> rfl

theorem fin3v (x : Fin 3) : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 := by omega

theorem sat_all (col : ℕ → Fin 3) (hp : ∀ e ∈ Ed, col e.1 ≠ col e.2) (ha : (col 20).val = 0)
    (hb : (col 46).val = 1) : FormulaSat Fm := by
  refine ⟨asg col, ?_⟩
  intro c hc
  unfold Fm at hc
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_cons, List.mem_nil_iff, or_false] at hc
  rcases hc with (⟨v, _, rfl⟩ | ⟨e, he, hce⟩) | rfl | rfl
  · unfold vc
    rcases fin3v (col v) with h | h | h
    · exact ⟨_, List.mem_cons_self .., by rw [lv_pos, asg_x _ _ _ (by omega)]; simp [h]⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), by rw [lv_pos, asg_x _ _ _ (by omega)]; simp [h]⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), by
        rw [lv_pos, asg_x _ _ _ (by omega)]; simp [h]⟩
  · have hne := hp e he
    have hv : (col e.1).val ≠ (col e.2).val := fun h => hne (Fin.ext h)
    unfold ec at hce
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hce
    rcases hce with rfl | rfl | rfl
    · by_cases h1 : (col e.1).val = 0
      · refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), ?_⟩
        rw [lv_neg, asg_x _ _ _ (by omega)]; simp; omega
      · exact ⟨_, List.mem_cons_self .., by rw [lv_neg, asg_x _ _ _ (by omega)]; simp; omega⟩
    · by_cases h1 : (col e.1).val = 1
      · refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), ?_⟩
        rw [lv_neg, asg_x _ _ _ (by omega)]; simp; omega
      · exact ⟨_, List.mem_cons_self .., by rw [lv_neg, asg_x _ _ _ (by omega)]; simp; omega⟩
    · by_cases h1 : (col e.1).val = 2
      · refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), ?_⟩
        rw [lv_neg, asg_x _ _ _ (by omega)]; simp; omega
      · exact ⟨_, List.mem_cons_self .., by rw [lv_neg, asg_x _ _ _ (by omega)]; simp; omega⟩
  · exact ⟨_, List.mem_cons_self .., by rw [lv_pos, asg_x _ _ _ (by omega)]; simp [ha]⟩
  · exact ⟨_, List.mem_cons_self .., by rw [lv_pos, asg_x _ _ _ (by omega)]; simp [hb]⟩

theorem perm3 : ∀ x y : Fin 3, x ≠ y → ∃ σ : Equiv.Perm (Fin 3), σ x = 0 ∧ σ y = 1 := by decide

theorem nocol : ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ Ed, col e.1 ≠ col e.2 := by
  rintro ⟨col, hcol⟩
  have hab : col 20 ≠ col 46 := hcol (20, 46) (by decide)
  obtain ⟨σ, h0, h1⟩ := perm3 _ _ hab
  apply unsat
  apply sat_all (fun v => σ (col v))
  · intro e he h; exact hcol e he (σ.injective h)
  · simp [h0]
  · simp [h1]

end PEqualNP.Outside.L_lib_27655_aux

theorem PEqualNP.Outside.L_lib_27655 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 6), (0, 13), (0, 35), (0, 53), (1, 6), (1, 20), (1, 53), (2, 3), (2, 20), (2, 42), (3, 16), (3, 25), (3, 28), (4, 9), (4, 13), (4, 16), (4, 29), (5, 24), (5, 30), (5, 45), (5, 48), (6, 10), (6, 32), (7, 21), (7, 26), (8, 14), (8, 31), (8, 41), (8, 43), (8, 50), (9, 23), (9, 32), (9, 49), (10, 20), (10, 37), (11, 22), (11, 42), (11, 43), (11, 50), (12, 41), (12, 43), (12, 45), (12, 51), (13, 15), (13, 32), (14, 20), (14, 22), (14, 42), (15, 16), (15, 25), (15, 35), (16, 34), (17, 38), (17, 44), (18, 22), (18, 43), (18, 51), (18, 54), (19, 21), (19, 31), (19, 40), (19, 41), (20, 21), (20, 24), (20, 27), (20, 28), (20, 30), (20, 38), (20, 40), (20, 46), (20, 52), (21, 53), (22, 52), (23, 29), (23, 36), (23, 48), (24, 26), (25, 42), (25, 50), (26, 40), (26, 41), (26, 45), (27, 33), (27, 37), (28, 34), (29, 34), (29, 44), (30, 44), (31, 35), (31, 53), (32, 37), (33, 46), (33, 47), (33, 49), (34, 38), (35, 50), (36, 39), (36, 47), (36, 49), (37, 49), (38, 44), (39, 45), (39, 48), (39, 51), (44, 48), (45, 46), (46, 54), (47, 51), (47, 54), (52, 54)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  exact PEqualNP.Outside.L_lib_27655_aux.nocol
