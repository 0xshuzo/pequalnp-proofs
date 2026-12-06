import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27387_aux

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

end PEqualNP.Outside.L_lib_27387_aux

namespace PEqualNP.Outside.L_lib_27387_aux

def Ed : List (ℕ × ℕ) := [(0, 4), (0, 6), (0, 13), (1, 11), (1, 23), (1, 25), (1, 26), (2, 4), (2, 6), (2, 16), (3, 5), (3, 15), (3, 22), (3, 27), (3, 29), (3, 31), (4, 8), (4, 25), (5, 6), (6, 10), (6, 14), (6, 15), (6, 19), (6, 20), (6, 29), (7, 11), (7, 12), (7, 17), (7, 21), (8, 13), (8, 28), (8, 30), (9, 10), (9, 14), (9, 20), (9, 26), (10, 17), (10, 24), (11, 27), (11, 28), (12, 15), (12, 19), (12, 27), (12, 29), (13, 15), (13, 31), (14, 17), (14, 18), (14, 21), (15, 24), (16, 20), (16, 22), (16, 25), (16, 26), (17, 19), (18, 23), (18, 26), (18, 30), (21, 28), (21, 30), (23, 27), (23, 31), (24, 29), (25, 28), (30, 31)]

def xv (v c : ℕ) : ℕ := 3 * v + c + 1

def vc (v : ℕ) : List ℕ := [2 * xv v 0, 2 * xv v 1, 2 * xv v 2]

def ec (e : ℕ × ℕ) : List (List ℕ) :=
  [[2 * xv e.1 0 + 1, 2 * xv e.2 0 + 1], [2 * xv e.1 1 + 1, 2 * xv e.2 1 + 1],
   [2 * xv e.1 2 + 1, 2 * xv e.2 2 + 1]]

def Fm : List (List ℕ) := (List.range 32).map vc ++ Ed.flatMap ec ++ [[2 * xv 14 0], [2 * xv 6 1]]

def fk : List ℕ := [2, 3, 4, 5, 6, 0, 0, 7, 8, 9, 0, 10, 11, 12, 0, 13, 14, 15, 16, 17, 18, 19, 0, 20, 0, 21, 22, 23, 24, 0, 25, 26, 27, 0, 28, 0, 29, 0, 30, 0,
  31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 0, 42, 43, 0, 44, 0, 45, 0, 46, 0, 47, 0, 0, 0, 48, 0, 49, 0, 0, 0, 50, 51, 52, 0, 0, 0, 53, 54, 55,
  56, 57, 58, 59, 60, 61, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 62, 0, 0, 63, 0, 0, 64, 0, 0, 0, 0, 65, 0, 66, 67, 68, 69, 0, 70, 0, 0, 71, 72, 73,
  74, 75, 76, 77, 78, 79, 80, 81, 0, 0, 0, 82, 0, 0, 0, 0, 83, 0, 84, 0, 0, 0, 0, 0, 0, 0, 85, 86, 87, 88, 89, 90, 91, 0, 92, 93, 0, 0, 0, 94,
  95, 0, 0, 0, 96, 0, 97, 98, 99, 100, 101, 0, 0, 102, 0, 0, 103, 0, 0, 0, 0, 0, 104, 0, 0, 0, 0, 0, 0, 105, 106, 107, 108, 109, 0, 0, 110, 0, 111, 112,
  0, 113, 114, 0, 115, 116, 0, 117, 118, 0, 119, 120, 121, 122, 123, 124, 125, 126, 0, 0, 0, 127, 128, 129, 130, 131, 132, 133, 134]

def toks : List ℕ := [134, 57, 0, 132, 86, 81, 135, 105, 0, 132, 86, 100, 136, 111, 0, 132, 86, 101, 137, 129, 0, 132, 86, 102, 138, 5, 0, 133, 40, 28, 139, 17, 0, 133, 40, 44, 140, 95, 0, 133,
  40, 61, 141, 119, 0, 133, 40, 62, 142, 125, 0, 133, 40, 63, 143, 175, 30, 8, 50, 0, 139, 17, 142, 125, 134, 57, 77, 55, 128, 157, 7, 52, 56, 29, 5, 26, 42, 15, 58, 153,
  3, 18, 20, 154, 46, 103, 38, 11, 104, 101, 2, 12, 13, 98, 41, 163, 103, 123, 106, 159, 17, 126, 21, 160, 82, 61, 83, 59, 8, 144, 47, 78, 0, 135, 105, 141, 119, 67, 77, 69,
  107, 10, 74, 14, 108, 92, 117, 109, 121, 16, 145, 99, 162, 0, 142, 125, 134, 57, 103, 123, 106, 159, 17, 126, 21, 160, 82, 61, 83, 59, 8, 146, 173, 72, 46, 0, 137, 129, 88, 71,
  116, 131, 9, 68, 18, 132, 64, 45, 71, 49, 6, 147, 155, 98, 30, 0, 139, 17, 59, 29, 104, 101, 5, 26, 13, 102, 42, 15, 46, 19, 3, 148, 73, 21, 0, 140, 95, 47, 93, 12,
  96, 91, 79, 144, 47, 49, 165, 65, 49, 86, 169, 6, 44, 22, 166, 66, 75, 93, 77, 10, 149, 51, 172, 186, 0, 137, 129, 75, 171, 78, 183, 23, 174, 24, 184, 117, 133, 118, 131, 18,
  150, 31, 50, 84, 0, 138, 5, 27, 7, 57, 55, 1, 2, 7, 52, 29, 81, 73, 83, 11, 151, 27, 154, 162, 72, 172, 0, 139, 17, 145, 99, 42, 15, 58, 153, 3, 18, 20, 156, 46,
  103, 39, 13, 128, 175, 13, 100, 23, 170, 107, 161, 87, 69, 21, 158, 9, 70, 40, 9, 32, 11, 2, 152, 162, 72, 30, 50, 172, 0, 145, 99, 147, 155, 151, 27, 5, 28, 56, 53, 7,
  54, 77, 175, 23, 170, 87, 69, 126, 153, 9, 70, 20, 156, 32, 11, 39, 13, 105, 103, 2, 8, 13, 100, 40, 159, 107, 161, 21, 153, 72, 30, 50, 172, 144, 0, 136, 111, 152, 162, 41,
  13, 113, 115, 15, 112, 110, 143, 19, 140, 34, 9, 2, 10, 143, 175, 32, 71, 23, 170, 9, 68, 87, 154, 172, 193, 0, 136, 111, 131, 187, 125, 145, 99, 85, 54, 25, 149, 51, 150, 31,
  153, 72, 33, 13, 86, 169, 89, 175, 148, 21, 23, 170, 4, 22, 126, 153, 50, 167, 22, 164, 120, 141, 19, 142, 35, 11, 110, 113, 2, 8, 15, 114, 40, 159, 113, 163, 21, 160, 145, 99,
  107, 101, 147, 155, 13, 102, 20, 156, 105, 155, 73, 193, 0, 136, 111, 154, 172, 127, 155, 125, 145, 54, 25, 33, 13, 86, 169, 148, 21, 4, 22, 50, 167, 22, 164, 120, 141, 19, 142, 35,
  11, 110, 113, 2, 8, 15, 114, 37, 153, 40, 159, 113, 163, 20, 156, 21, 160, 145, 99, 105, 103, 107, 101, 13, 156, 193, 0, 140, 95, 54, 25, 154, 172, 88, 71, 155, 73, 9, 68, 146,
  46, 84, 165, 144, 78, 91, 97, 94, 169, 12, 92, 22, 166, 47, 21, 50, 23, 4, 157, 183, 80, 52, 0, 156, 193, 78, 51, 129, 189, 7, 54, 25, 190, 74, 85, 98, 83, 11, 158, 72,
  173, 0, 137, 129, 140, 95, 136, 111, 156, 193, 116, 131, 18, 132, 119, 187, 88, 71, 76, 53, 146, 46, 9, 68, 144, 78, 84, 165, 91, 97, 94, 169, 12, 92, 22, 166, 95, 81, 121, 143,
  157, 183, 24, 184, 114, 113, 130, 191, 15, 114, 25, 188, 111, 145, 123, 141, 19, 159, 185, 142, 0, 136, 111, 156, 193, 114, 113, 130, 191, 15, 114, 25, 188, 111, 145, 123, 141, 19, 160, 183,
  173, 0, 156, 193, 140, 95, 158, 72, 148, 21, 76, 53, 129, 189, 157, 80, 25, 190, 95, 93, 53, 23, 12, 96, 4, 24, 48, 161, 162, 173, 0, 137, 129, 127, 155, 158, 72, 33, 13, 116,
  131, 18, 132, 119, 187, 160, 183, 24, 184, 159, 142, 35, 11, 2, 8, 37, 153, 20, 156, 105, 103, 40, 159, 145, 99, 21, 160, 107, 101, 13, 162, 173, 0, 137, 129, 136, 111, 116, 131, 18,
  132, 119, 187, 160, 183, 24, 184, 114, 113, 15, 114, 161, 162, 113, 163, 52, 183, 50, 0, 156, 193, 140, 95, 162, 173, 129, 189, 25, 190, 53, 23, 7, 54, 157, 80, 57, 31, 77, 175, 95,
  93, 23, 170, 12, 96, 87, 69, 48, 25, 4, 20, 49, 165, 148, 73, 9, 70, 153, 144, 85, 167, 122, 169, 22, 164, 81, 28, 22, 50, 154, 0, 138, 5, 140, 95, 162, 173, 29, 3, 95,
  93, 1, 6, 12, 96, 27, 31, 48, 25, 5, 26, 4, 20, 58, 153, 49, 165, 148, 73, 20, 156, 153, 144, 128, 175, 122, 169, 23, 170, 22, 166, 87, 69, 85, 71, 9, 165, 186, 154, 163,
  0, 136, 111, 156, 193, 138, 5, 140, 95, 162, 173, 137, 129, 113, 115, 15, 112, 114, 185, 41, 13, 149, 51, 24, 182, 129, 189, 25, 190, 53, 23, 98, 83, 163, 52, 56, 29, 164, 81, 11,
  84, 30, 7, 96, 97, 1, 2, 12, 92, 26, 27, 47, 21, 90, 75, 5, 30, 4, 24, 60, 157, 51, 169, 20, 152, 37, 9, 126, 171, 2, 10, 23, 174, 32, 71, 89, 73, 117, 133, 9,
  68, 18, 130, 64, 45, 84, 165, 70, 47, 6, 48, 22, 166, 68, 79, 93, 77, 10, 166, 85, 28, 154, 163, 0, 136, 111, 137, 129, 138, 5, 140, 95, 162, 173, 156, 193, 165, 186, 119, 133,
  18, 130, 70, 47, 113, 115, 15, 112, 110, 143, 41, 13, 30, 7, 96, 97, 1, 2, 12, 92, 26, 27, 47, 21, 90, 75, 5, 30, 60, 157, 20, 152, 37, 9, 126, 171, 2, 10, 23, 174,
  32, 71, 89, 73, 9, 68, 64, 45, 84, 165, 6, 48, 68, 79, 10, 76, 93, 167, 22, 168, 51, 25, 122, 145, 4, 22, 19, 140, 53, 191, 123, 189, 25, 167, 53, 154, 163, 0, 156, 193,
  56, 29, 73, 83, 166, 85, 11, 80, 72, 51, 97, 189, 164, 22, 25, 190, 53, 168, 23, 164, 142, 0, 156, 193, 50, 167, 53, 191, 22, 168, 25, 188, 122, 145, 123, 141, 19, 169, 25, 78,
  164, 0, 140, 95, 48, 97, 51, 169, 12, 92, 22, 166, 90, 75, 93, 77, 10, 170, 154, 163, 0, 136, 111, 137, 129, 162, 173, 140, 95, 156, 193, 113, 115, 15, 112, 110, 143, 41, 13, 165,
  186, 80, 55, 119, 133, 18, 130, 70, 47, 167, 53, 7, 50, 72, 81, 75, 171, 23, 174, 89, 73, 128, 157, 20, 152, 37, 9, 2, 10, 32, 71, 9, 68, 64, 45, 84, 165, 6, 48, 68,
  79, 168, 23, 169, 25, 4, 20, 47, 93, 52, 189, 12, 96, 25, 190, 96, 85, 98, 83, 11, 171, 52, 163, 0, 136, 111, 139, 17, 170, 154, 59, 29, 108, 103, 104, 101, 13, 98, 45, 15,
  3, 18, 43, 31, 5, 26, 55, 51, 113, 115, 15, 112, 114, 185, 7, 54, 163, 183, 80, 187, 24, 172, 21, 163, 0, 136, 111, 113, 115, 15, 112, 110, 143, 41, 13, 170, 154, 38, 11, 2,
  8, 34, 141, 19, 144, 122, 169, 31, 69, 49, 165, 148, 73, 22, 166, 9, 70, 85, 173, 163, 0, 139, 17, 138, 5, 140, 95, 156, 193, 108, 103, 170, 154, 59, 29, 104, 101, 13, 98, 45,
  15, 3, 18, 43, 31, 5, 26, 26, 3, 1, 6, 30, 85, 171, 52, 73, 83, 11, 80, 95, 93, 97, 189, 12, 96, 25, 190, 48, 25, 172, 21, 53, 23, 4, 174, 99, 0, 173, 163, 145,
  175, 21, 0, 140, 95, 156, 193, 162, 173, 173, 163, 47, 93, 52, 189, 148, 73, 12, 96, 25, 190, 96, 85, 98, 83, 11, 80, 72, 51, 152, 30, 150, 176, 9, 142, 0, 173, 163, 136, 111,
  34, 141, 40, 159, 19, 144, 21, 160, 111, 115, 112, 113, 15, 177, 53, 30, 80, 0, 138, 5, 56, 29, 73, 83, 5, 26, 11, 84, 26, 3, 30, 7, 1, 178, 73, 142, 80, 0, 162, 173,
  176, 9, 159, 185, 33, 13, 89, 175, 23, 170, 75, 51, 126, 153, 2, 10, 38, 155, 20, 156, 60, 31, 177, 53, 7, 54, 163, 183, 80, 187, 24, 179, 164, 25, 0, 140, 95, 162, 173, 137,
  129, 48, 97, 12, 92, 95, 81, 51, 169, 169, 78, 22, 166, 68, 49, 85, 71, 121, 143, 178, 73, 9, 68, 64, 45, 87, 171, 6, 46, 23, 174, 70, 131, 117, 133, 18, 180, 142, 25, 0,
  140, 95, 179, 164, 120, 141, 84, 69, 48, 97, 12, 92, 95, 81, 176, 9, 178, 73, 19, 144, 9, 70, 36, 13, 32, 11, 2, 181, 143, 0, 136, 111, 156, 193, 162, 173, 173, 163, 174, 99,
  35, 11, 110, 113, 124, 191, 15, 114, 25, 188, 115, 187, 129, 183, 149, 51, 24, 184, 79, 53, 7, 54, 57, 31, 77, 175, 152, 72, 147, 155, 23, 170, 33, 13, 126, 153, 2, 8, 20, 156,
  40, 159, 105, 103, 21, 160, 13, 100, 107, 182, 9, 0, 181, 143, 176, 183, 25, 0, 181, 143, 180, 184, 22, 0, 183, 25, 175, 21, 4, 185, 191, 0, 184, 22, 53, 186, 164, 0, 184, 22,
  181, 143, 168, 187, 188, 0, 185, 191, 156, 193, 25, 188, 69, 0, 186, 164, 84, 189, 141, 0, 186, 164, 120, 190, 81, 0, 187, 188, 97, 191, 144, 0, 189, 141, 181, 143, 19, 192, 73, 0,
  190, 81, 181, 143, 178, 193, 13, 0, 191, 144, 36, 194, 70, 0, 192, 73, 188, 69, 9, 195, 10, 0, 193, 13, 182, 9, 2, 196, 0, 195, 10, 194, 70, 32]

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

theorem sat_all (col : ℕ → Fin 3) (hp : ∀ e ∈ Ed, col e.1 ≠ col e.2) (ha : (col 14).val = 0)
    (hb : (col 6).val = 1) : FormulaSat Fm := by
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
  have hab : col 14 ≠ col 6 := (hcol (6, 14) (by decide)).symm
  obtain ⟨σ, h0, h1⟩ := perm3 _ _ hab
  apply unsat
  apply sat_all (fun v => σ (col v))
  · intro e he h; exact hcol e he (σ.injective h)
  · simp [h0]
  · simp [h1]

end PEqualNP.Outside.L_lib_27387_aux

theorem PEqualNP.Outside.L_lib_27387 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 4), (0, 6), (0, 13), (1, 11), (1, 23), (1, 25), (1, 26), (2, 4), (2, 6), (2, 16), (3, 5), (3, 15), (3, 22), (3, 27), (3, 29), (3, 31), (4, 8), (4, 25), (5, 6), (6, 10), (6, 14), (6, 15), (6, 19), (6, 20), (6, 29), (7, 11), (7, 12), (7, 17), (7, 21), (8, 13), (8, 28), (8, 30), (9, 10), (9, 14), (9, 20), (9, 26), (10, 17), (10, 24), (11, 27), (11, 28), (12, 15), (12, 19), (12, 27), (12, 29), (13, 15), (13, 31), (14, 17), (14, 18), (14, 21), (15, 24), (16, 20), (16, 22), (16, 25), (16, 26), (17, 19), (18, 23), (18, 26), (18, 30), (21, 28), (21, 30), (23, 27), (23, 31), (24, 29), (25, 28), (30, 31)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  exact PEqualNP.Outside.L_lib_27387_aux.nocol
