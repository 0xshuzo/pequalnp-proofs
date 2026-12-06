import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27831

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

def E0 : List (ℕ × ℕ) := [(0, 12), (0, 36), (0, 50), (0, 52), (1, 8), (1, 42), (1, 57), (2, 5), (2, 29), (2, 42), (2, 57), (3, 13), (3, 25), (3, 43), (3, 55), (4, 29), (4, 37), (4, 38), (4, 49), (5, 9), (5, 19), (5, 27), (6, 20), (6, 31), (6, 32), (6, 35), (7, 10), (7, 31), (7, 32), (7, 34), (8, 12), (8, 39), (8, 46), (8, 50), (8, 53), (8, 59), (9, 43), (9, 55), (9, 57), (10, 20), (10, 35), (10, 40), (11, 18), (11, 22), (11, 33), (11, 41), (12, 16), (13, 36), (13, 50), (13, 53), (14, 22), (14, 28), (14, 41), (14, 44), (15, 36), (15, 37), (15, 48), (15, 52), (16, 30), (16, 52), (16, 59), (17, 34), (17, 35), (17, 40), (17, 49), (18, 24), (18, 44), (18, 45), (19, 29), (19, 37), (19, 48), (20, 30), (20, 34), (21, 31), (21, 34), (21, 40), (21, 58), (22, 54), (22, 56), (23, 26), (23, 30), (23, 48), (23, 52), (24, 41), (24, 54), (24, 56), (25, 36), (25, 37), (25, 38), (26, 27), (26, 38), (26, 49), (27, 43), (27, 48), (28, 33), (28, 45), (28, 56), (29, 51), (30, 47), (31, 49), (32, 40), (32, 56), (33, 44), (33, 54), (35, 56), (38, 43), (39, 42), (39, 47), (41, 58), (42, 51), (44, 58), (45, 54), (45, 58), (46, 55), (46, 57), (47, 51), (47, 59), (49, 51), (49, 56), (53, 55)]

def vcl (v : Nat) : List Nat := (List.range 3).map (fun c => 6 * v + 2 * c + 2)

def ecl (e : ℕ × ℕ) : List (List Nat) :=
  (List.range 3).map (fun c => [6 * e.1 + 2 * c + 3, 6 * e.2 + 2 * c + 3])

def CF : List (List Nat) := [[6 * 4 + 2 * 0 + 2], [6 * 49 + 2 * 1 + 2]] ++ ((List.range 60).map vcl ++ E0.flatMap ecl)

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

theorem sat_of_col (col : ℕ → Fin 3) (hcol : ∀ e ∈ E0, col e.1 ≠ col e.2) (hA : (col 4).val = 0) (hB : (col 49).val = 1) :
    FormulaSat CF := by
  refine ⟨asg col, ?_⟩
  intro cl hcl
  rcases List.mem_append.1 hcl with hu | hcl
  · rcases List.mem_cons.1 hu with rfl | hu
    · refine ⟨_, List.mem_singleton_self _, ?_⟩
      rw [lit_pos col 4 0 (by decide), hA]
      rfl
    · rcases List.mem_cons.1 hu with rfl | hu
      · refine ⟨_, List.mem_singleton_self _, ?_⟩
        rw [lit_pos col 49 1 (by decide), hB]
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
0x1119102b0a22704c30c65338560fd0925d161d800199380dca62182a294554e439208331706b0d48c3a068228261e42d2a8670ac9302048054520840212423000030f02211c620641e1d07f1dc4204c06244611909037001138530440d0e8510287528c81080942480401c630500c20073038052d0bf02c000600f058092b8e9,
0x122c7b0c06e36949518fc3e960480f9575483ecf24a91a3795a3600037400410451f854324b11c47046043215111286a0d09b1688427c9d140831e8000e0c510041564d1529574995b4080054d54548ed560eb5440033d504b80053d290014e1808d38c89175152c8a81100000000000004f4000013c000004ec3b2850f280e6,
0x14302c00017048003a8e10014b3c4b74b53500123554bd001282f127494004bd01000df0016500114394273303e0013a45c00348f4400ee470d946cf34b0004f8004ac002cd1900131380003b0c71e0e442c1a5a01f0001c15c87090581f01d094b0000322ac36414003c0ef51cb8534b9588f835963310881789a16cca1344b,
0x12904f4dccb3089817d1e3513336d22354f734d3459800259453d9083210a319362a56723ccd000ff001034195c2e92135d614c0002f8d055964001400002e0005925400000c1001243f8bb5791f3f5072bc291b03d511430013f001120000044c000410d1f4004386f0008e39c9e30000530f52d932474b557c310bc6d06c28,
0x11c8992b4005080000141000a71a56938800]

noncomputable def c_K : List Nat := unpack 10 c_Kw

def c_P : List Nat := [
0x127c00151420e81442572009272b92509ca80408e024a503c8d3a5230989e0307407ca34447932cea104e4048e91f0e31b877170a7230a15b4e75ace15a8002402326d715052a2b400555705012a2b4004dd6f4fd2a2b4002fd6e4f92a2b4002856d4f52a2b4001ad6c4f01a3a00039d6b4ec1a3a0003856a4e81a3a0002c569,
0x1411085d412394cb38caf1e01f178061d4261741c488024942723809234e92780c49cae28d122a0102957342572054a12603926d7129c8c1dc5c3856a2856d000541809c241420e8235d0413a4cc3ad11418182880c4154227c0f39d6b2856d0010829573081451c541175500505004d4d1c14f2805312c380341605c3d1bc19,
0x1234e75ac0037d58461424257a134b3458b54547607c12038754500f0d8b15a40004078085790185d0705f2bd22008e20492744ce532ce15a800181241e578030a34489f3a4a80408c024a70a08f09ca15b400240a4495770e49b1f099284e8104145c8eb238551309d234e75ac0037d420e9095d943298104181829573000a8,
0x10c855130610c49d2340037c36240095f4075744456ccd0f00d041790e4430800a0957b08d741e5784957729573000541809c24158509080e97c109045d438034a917c3d2c4004203a0957b08141175451c45004d500505312d4d1781605d16084152851b138980e55c01c9b1f15b1f54f2c0e81043a5d8eb2381927c551309d,
0x125050454d143ced25d1a0015e218923e0735fcec0f8720b0b3105190bcd03d07e340603ccb233ceb1a0911b5183dccf360903188f35cea314ce1ad6c000c235042348300a57e04c511745312d400801605d451c4190e9500514d179160851b138151155c01d040615b1f54f2c10745c3a5f1095e9430cd1913c34011590a433,
0x15fc974684951c456000057886248aa1cd811d0892d88b3dd481445a18947350573bd101190a185154750f3d962249613d459518fa1cd4b3d0fd47096141133cd0d46c953c87024c735fcf95146f3c40057886248456007422cf0224d5528511606251cd415cef440464286144cd3434d25809258d4416cee3f073524b53ecb4,
0x1440cc22d84475622491411961349132e90c184ac1490f480af47800578aa4291033583148af3f4ad3f114118ca18d11350c92e546145492d8881d14b3d0cd3ec8b47c96140481fd133cc953c8473e800218922a8441c582478cc18cae148c92e4ad2e146144581894b3c05b3dc8a1d1492d4cb3e4893e0572dc94140461fcf8,
0x124d4b21d4a5484757d2255cfe200a23609020cbb35cd7340601007233d490fcec55570000d4108d22102d618d3580924484658cf6454fd438612b852434d62b4fc0015e2a90a440cb61462164b815cb72b0523e0732bcfd3f51c450462585044d21254b55205151cb9320633ed4832cf91187f52cf016cf71251f000922a844,
0x1374ce180c623c3e1c8d1340c5494415442e2cc2d6188549031404d340043370c036c7e200d5540c353cbd5387b534bf5b8001f02761c6216d4c15cb72b8523e0732b4ba3ecb44484625050454da25cf45285151cb93206332d853f4d91207f524b6164d511cf82207422d8433583444ff42cd81b8931c5821cd81115802ad23,
0x13d07e1f8803ccdd1ed030f87210d8a105893dd5434d2709d8730cbd355020007c54c8562c6033cde344d01e8800b8b31fcdc0c55334d270b5522f0db305242fd6e0007c21443628911a4b21b5183c87e360903d51935cd71ad6c000d43d8416246332d853358342cd8444ff0006f320aa579882f082288f41f881498f733cf3,
0x11a4b20fcdd3c87e3dd8d1058c3d4bc344bb208a22158b205225798830cbd2ad2309d871ad6c0007c1bcc854d8e560d2180302cc2f494cf3ac2d3b0c423c682443e1c8c733c6d4a8434a46b5b000308d0100f7634ce0a0be3108f0ad5731ccf360903d98935cd730cbd355020002654c41631560c17e3188f0a0be315550ad28,
0x1644801fd001ed033497e0f87210d593609035cea0a0be0c5010ad2d30cbd355021058c09d870007c54cc164104168624386115cb7434d63e073328633f4d9334fb1207f3ecb4164d511cf8250502207425cbf22ce05584754d8e324b921d2c114f124d2b42cd8555700007c1bd4763cde338601e88034cdf1fcdc1b09110872,
0x11207f434d611cf932863325062a852584d32b4ba44846454da3350552851524b53ecb42505051d8f444ff42cd824d2b114f125cbf2bcc05584754d91555700007c1bd92378ce1807a200d337c7f3706c244421c8692c83f374f21f8f7634f52f0d12ec82288814b8bc36cc1640416308562cc32f42761c6b5b0bf5b8001f153,
0x11bd92555700007c518c84559524c73344713c9141189414111350934c4972fd5611d536446f649555c0001f11251d94180d337cd13406c2442e2cc694c02d568d4240c223cd73a8c5338282f8314042b4b4c036ccf498bd4b82761cc74bcd93f95611d536446b5b0bf5b9555c0001f08164d07578923e07358cf63f4d943861,
0x13d4af3015611d536446f649555c0001f16165c733e55e3f4ee2485016862254b515cef520514286152d0543d203306332cfc164b82b0522ad5d440464559525cbf2bcc05584754d913ecf5434d251d9444cd3555700007c584c86587f124fb1155c330632187432d5b224b611cfa520511c09352cda1ccd122ce05584754d91,
0x11447224d49484713cd12119156546f6490b4cd114c947660f941c001f15f321991885b3b857584fc1ccaa148fb2d059354ad2e894140881d112650934c4874b08b380972fcaf3015611d53645555c0001f0f851d98364481fcfc1cc473e8f92dc7024c56188733b45b410592e10e184ac1490b580ab4184557cc86590d348fb,
0x1180f74a8d337c2761cc74bd5611d53644d12ecf52f082288854d1622495f6696165c8164d555c0001f06d66c6215d6216d042187443861224b64351b520511c09352cda1ccd14504644cba164b82b0522ad063219951d984453242d333e50722ce02bcc05584754d911bd92555700007c57d9a358ca18d0c184cd4150f3b54a,
0x1474a33fc954d0484e4942d04d405082cc754dd6f2c56900036021200459e5907c670002e59d40c3e1c87a200434a44135c7f400f61f8d6240d2180f32c8d54c0cf3ac682446d66cf52f0d12ec82288854d1622495f6696165c8164cd93f95611d536446b5b1555c0001f19c2f8293382b4a0c423c7e200c358c7b378f21f8ce,
0x10880a4246f094b1000901e0200f5a3074ff259011500e0380a054131900d29400020104095d688ae498022a010495770009029922291a1085194d91b3055a01d500515914d4d1c0004594e570396803b474a347d094d0483b8764e5653c5354dd6f001203b10367c040cc370d4813b076028153bd093c535034a44783b4081d,
0x10e00d0f5a50459e184310257d000df0d8900e92069c261d01f488021dc5c1e57849cae0880a495772a1750957b295730844341442000602403a0e508699a3085791e57849577295734246f00060240100f5a55f1095e9432611925d4e6815914c55130610c49d2340037c900e91657039690261d01f489a129c8c1dc5c29573,
0x167901421375bc000d808598116a579045080800a4001d0957b40ca44257608d740301550c3302c810d0040cc491e5785902a4942759c7723809190033fc952341618c1b4d0482d8005a4a64e4e12ec2d481a71544c184312748d0257d4dd6f2e59d000df0d8662403a6a1a2571a440d9f45c823b4370c8040d43350976421a6,
0x167400198602400808836569ac5e1255dc785e4a53880018090040216aca65a02a4819f594493b4370c8040d48102815409a2034a557007564550380e04c650900a08579045a91e5784942759c7723809190032341618c1b0003619860240080895a2ddaa0540b2040d290340110207433124ff255640a934121692993938520,
0x123809234164ec3418c1b12c6600003240b7021b004c5530c51309440801405d432601728000148185014f6bcc20517214013154994c82250c334c4830012e0e909148356b9ac56c7d08ca700090180660d8080edad010330dc35204ec67c0a055026880d2955c01d591540e0381319424028216ac11679210b4ba000b76a8b9,
0x1198db1e12f19d3b0d00000c902ddb369838035096b8004b890180351483c0e9b23355a01c106955d11000240605603d6c5a240d9f571a0484a653daf5a02a594495049a45c823b4370c8040d5ae0649f14c4a421a6370050e00d37da80edad0f5a5045a936c784bc671845659c770dcc41380b1342f1900319d0a4f8014f42e,
0x1370050f5a537da80459e36c784bc6719c1e4842d2e8002ddb32e59d00003240081803a0d9b40851b139171795c01d4c0515b1f54f2c03a6c83d6c5511c544081411745004c552653208853129430cd3120d1913cdc01434010df5f5590a4330c8086c0373104e02c4d0bc6400c67428611593e0053d0b88e0248d0586306c4b,
0x100c90020606d853560070e00d575a20f5a5044752c84d2d4944e04840d9f4d4a33b4c54703b47c685982a594e3188031942f56c851300b028155a48413cc4034380d9b412c6619c1e4842d2e8002ddb32c5694dd6f2e59d00003240081803a6d5a0575a253daf40d9f5049a45c823b4370c8040649f0d5b2421a614c4a0e00d,
0x1591090e9b86815d6894f6bd0367d4126917208ed0dc32010116780048008148180d0390d9b71942402812038216ac111d4b21340f258b5250fe075381210367d3528ced3151c0ed1f1a1660a96538c6200c650bd011504c02c0a055692104f3100d0e0366b42329c3a6d44b19867079210b4ba000b76ccb15a5375bcb967400,
0x119d3b0d067079210b4ba000b76ccb15a5375bcb96740000c90021ba010330dc35204ec67c0a055026880d2955c01d591540e038116780048008568120d9b9134b31d4b525010689381210367d3528ced3151c0ed5c01d1f1a15b215660a80a055692100d0e0366dd5914c38034356b81927c3d1bcb15a5375bc004b92002052,
0x16f00d0f4440e443570070800a56ccd08d37001580e824045bb1d410038b21340f258b5250fe075381210367d3528ced3151c0ed1f1a101151660a80a055692100d0e0366e413194240295b1f42329c3a6e1085cc21388a45dd240092342d6538c8c0246200c8f0b865064531293c004dc0153f1592715cdf0c4606d8db1e12f,
0x12a100074ee1d90367ced3151c0ed1f1a1660a96538c6200c650bc4c02d69210f11e44f3100012866480fe0ddbe0248f0b88d42d3c005220093f1592715c606f1255dca55cd096b853128dc01434010df6a0db1e12f19d3b0d067078ba000b76cc330c9590a4086e8b96740000c900e8366f5b20f5b10012e241580e83514860,
0x12856d000030e91650012568df7041f1e5391d5142d04d0800a2cc7508d372c56900076090117007154014510205345e5045d458211401346c4e15499570074c82214c4a56c7d53cb050c334c4834644f370050e9bd0d00437d7d0ddbe564293fd380cc32021ba4842d19c1e2e8002ddb312c6636c784bc672e59d00003241bf,
0x15a8b15a4a15b40000c1170c5f2a010091c029c281dce4000a4045257081314c87144c25082005017514710643a05ce5540144181853c975347041442460210e00d46c4e0f44457007564550380e045c04243c0945f2a01029c281dce44900248c1c17006184311544c49c1a2940f2780c28c1117c864f0014fc30241bf4ec34,
0x14745817c865a4c619803194194f0014fc304ec3418c1b2d8002ec2b241bf045c33856a4dd6f2e59d2856d000030e8080cdc50e49d43099284ea1041405ce933017394e75ac002681841dc4048e30f4e50907607c60018750985d0712200925708794e4b4134b31d527068a503c9e030a30445f2193c0053f0c0906fd3b0d0e1,
0x1180061d4261741c1e488488020900a4942808c8c298102a43c4201841dc40643a5401453c975347041442460210e00d26ce646c4e0f444370055700737dc1564550843656c850380e0281504c3e034a44081d3fc95404a84d0483b8764e4e13c4c74803b47c685982a594495049a45c823b43736c7849c1a2940f2780c28c11,
0x10e80837dc80ed213851f42538120ee1d935254ed599375bc00470f03fdc706107395051081605c38034190e83d111500515c01d4d17959155167040e0381170d090f0a8040a70a124009230705c018610c45f2193c0053f0c13b0d127068a503c9e030a3044906fca15b40000c3a568df05140538127181238c3d394241d81f,
0x1674a15b40000c3a021ca08143261411754e0505004d510e85526c00510525301972498539c6508205045d054c2140131544c5146956c8514c5a4c0224cc594bc6704c3e4081d3fdc73c479474584045402815034380d8040cdc50d43f1300b13c7a19803194194f0014fc304ec3418c1b2d8002ec2b241bf12c662e59d00003,
0x106107710197249b398dc014df7214d1c105108380343d1115c01d59154210d80e038130f902074ff71c531695b21501151300880a055451a533164f11e40d0e03601033714db1e12f19d27068a503c9e030a30451d1605f218350fc4c02c4f1e86600c650653c0053f0c13b0d06306cb6000bb0ac906fc4b1981170ce15a8b9,
0x15642946c9c5146914c5a4c0224cc590d8040cc32021ca0d43f1300b13c7a19803194194f0014fc304ec3418c1b2d8002ec2b241bf12c664bc672e59d2856d000030e8df730214653645c5e568075301457444544c8001584694e0f5cb048e30f4e50907607c60018750985d070792212200824029250a023230a6040a90f108,
0x10e9cf71019725060614d1c105108380343d72d4f734000e958469441489a421ce115040601405d07710197254d179160851925c1728000469441489a4214f7341705ce5065c94181853470414420e00d0f5cb4243c2a01029c2853c98490025082048c1c5045d054c21700614013184311544c49c1a2940f2780c28c1117c86,
0x11d81f180061d4261741c1e488488020900a4942808c8c08443298100e00d2a43c0f46f421ce26ce63700537dcc14c5a4c022514694cc5946c9c0d804564290cc32021ca36c784bc6749c1a2940f2780c28c1117c860d43f1300b13c7a19803194194f0014fc304ec3418c1b2d8002ec2b241bf12c663856a2e59d2856d00003,
0x1594493b437474585a4c619803194194f0014fc304ec3418c1b2d8002ec2b241bf40c3e0480e03c360800a095d008ca70e9cf045c32e59d000030cdd1048e30f4e50907607c60018750985d07122009250a0a6040a917c7922127068a503c9e030a30445f2193c0053f0c0906fd3b0d0e15a8a15b40000c257401238c3d39424,
0x145c82594492e59d00dd20003a0d8080ccdf74c5402815024294001d3fdc73c479034380d8040cdd1560075746440c3e0480e03c360800a095d056c7d08ca70e9cf045c30d43f1300b13c7a19803194194745818c1b4f0012d8004fc302ec2b241bf4ec3412c662e59d00003748a84001d3b8763fdc73c4c74803b47c685982a,
0x10248d05891068b600126008bb0b52570920678b9674000d808291222381175098539a0509760e00d4217b0f4b10900a08c5c575a21d81f40d9f085791d426484a61e578488025a02a045a94947b59c7717806190031742318c1b4e8012d8004fc3049c1a2ec2b241a819c7a1380b4f46a134a9010081843101c8912c403b437,
0x138caf0649b17806150132649d174351448a3856a0014054060148db7581d404a83fdc73b8763c4c74803b47c685982a5a4c6198034745818c1b2d80040c3e2ec2b0480e241a5045d423c2e1942f4f0011300b4ec2348c1c4fc5b13c2c170060180817caa0142512c403b437594492e59d00dd200036020332903d1800e375d5,
0x15d010694000e8360203d181421509c198907603b484c747c683c0765982a3bca85a4c64001d1980340ca44745818c1b030152d8001942f02c852ec2b1300b56807241b113c2c564553fc9601808039d50142512c403b43759449574442e59d00dd200036020332903d180dd75cab05817268390550e2750d530143901253daf,
0x15701040dda5e420028116a423171671dc7607c6400c750986306d22008b600127068bb0ac90760671e84e02c4d2a4040209d434552640722c795e0e404932089251ece32bd4321d311685e018527585d0d4da014dd75c4b1012f27941268df74ca55cc255ed51320b967403748e15a8000e836020334203d181d96b15b33423,
0x11104b1012f278df74ca55cc255ec03748e15a8000e836020334203d7750b48802230094957723c2e2442b4f0012e8004ed672dc1b49c574fc562e59d000a4184637701d404a83fdc73b8763c4c74803b47c68474585982a2d8005a4c62ec1e3b437594492e59d000334086776c075645556c850380e0281504c3e034a400008,
0x1748b9674e75ac000e8080ccde42039181df00923099251ec7407c5e0187932c5d0d4e4048da014e31b8dd398e15a800378764986026dde115040601405d077101943c1712c9c0e45204c55264992745122932088da0153139cdd09404020070b04e02c4d0bc6400c637706776d03768117009b1b8770f4e2048e5090607655d,
0x10343d774255eca55cc4b10117208df74c03748e15a8e75ac000e83602033421e000c650bc6776c4c02d037684f0b15d138060211a084050951925cdc0154e050db275510e8980e4187109b7786306cb6000bb0ac906984b101172094d1c0116ed5914c77170220282110c255ed272b8a85d49d430ea104e9331060610510803,
0x127c0f24009291d423c2e4f0014ec2348c1c234164fd0a1980318c1b2d8002ec2d4819e19477599a92856d2e59d0003602011175e100c650bc6776c4c02d037684f0b15d138060211a084050951925cdc0154e050db275510e8980e4187109b1b8e204863770e50906077c9d430ea104e9330116ed060615914d4d1c10510838,
0x107c75098792212200824029250a02323000081261d8a77901029c282940f490022780c49c1a28c11240092341623c2e2d8004f0012ec2d4fc5b481b80180814c4a01425370054ec2348c1c36c352a43c2856d2e59d00dd20003a0212e590de4245d78c392750d2649d390123680538caf374aa3856a000de2685f7880c28c11,
0x11e578000101802449924798224cc8b4c45a01808149b80146a4842d4f0012e8004ec6c2dc162300923c2724411490022880c48c6b27c0f2901029de41dc3d388124fc5649c573942418006175e317de226c7c084433a0410e00d3ac8e2a43c0f46f421e037dd3594494bc9e00dd22e59d2856d3856a39d6b0003a0d8080cde5,
0x11082110c380343d79c255ec03748000e93050810181087a0a0058175381405445534ac410185002041dc4514c30649b15013144c914c4a4b8223700526dde4cc8b37c89018080146a4f0014ec2336c35170061dce417c7b491e64fc3049c1a241a5544c800dd20013050810181080903d79c5c1d81f0880a1d4260857948802,
0x118c6d4f0011280b4fc5b13c2c0180801425370054ec2348c1c36c351700617de226c7c3a04137d763ac8e2a43c421e82856d2e59d00dd239d6b0003a1313050810181e904c5526c5132453128187112e088dc0149b7793322cdf22406020051a93c0053b08cdb0d45c0185f1ed24798771713f0c12706906060220289069905,
0x12b10406140081077114530c1926c5404c513252e0893322c060205312805094dc014db7a803748004c1423789a421507ac20504ac514c3530141501353ca014c4b05817054454101841dc40650f270392649d1448a0014226908540db7a81029c282940f490022780c49c1a28c1124009234162d8002ec1e1980323c2e19419,
0x1194190146a19c1e4f0012e8004ec6c2dc162300923c2724411490022880c48c6b27c0f2901029de4084430e00d2a43c0f46f421ec26c6e1dc3d388124fc5649c573942437c31181e93856a2856d2e59d00dd20004c4c03a508107b442410180e00d41dc40f4c80643a541eb0003a4c1423789a421ec2801605d4e050151154d,
0x139d6b3856a2856d2e59d00dd20003a0d9f0708a503d240089e03127068a3044900248d058b6000bb0786600c8f0b865064631b53c0044a02d3f16c4f0b00602005094dc0153b08d23070db0d4a15b4b96740374800130113785d7bded045a959d1050c334c4831343f0d0040cde50003a0d8087b80b12c6d13c2c1880301808,
0x100132148df7c40b12c6d13c2c1880301808194190146a19c1e4f0012e8004ec6c2dc1623009244112880c23c2727c0f490022901048c2629de41d01f1dc3d388124fc5649c573942418006175ef17de226c7c3a0410844337d763ac8e0e00d4217b2a45f1e4880f4b1091bb041ed50c334c4831343f0d004564290cc32021ee,
0x10bd3c005260084c7bd3b08d230713f16c5c018060205f2a805094dc014df7c4db7585321d42081412b14c050ff2554f25d5132134121180843c03539251173283914cb413525709586ecb31d51b27133165451a4367c0a55cc255ecb967403749375bcb15a4000e860420117c8224bcc94c4e714013010081544c01c8900dd2,
0x102429561ce14c4a3700536c3526dde170063fdc71dce417c7b47458491e62d80049c1a2ec2b241a557444034383c47946c9c514690d9f00957b37df3045f22e59d0003a181080f5f47b44d2a54321d3116804020527c40722533164367c003748000e81037df31b44a6f86200d210b467078ba000b70588c0248f0b89106865,
0x1134b31d4a15b4b9675375bcb15a4000dd221908e045f81b44a6f86200d210b467078000dc643f8bb7dc87149f1509764cc590d9f00003a424df7d80536c353744a17006149ce17c7b26dde491e61dc5c49c1a0880a241a656453084430e00d0f5f437df3045f20957b46c9c514690d9f00003a181087d41d4045440dda02815,
0x10b8650653c0053f16c0602005094dc0153b08d23070db0d45c0185f788df7d89b1f15914ce810438034eb238a90f03d1bd087d40d0e0367c0a15b4b967403748e75ac000e8607e8075746456c850480e0281503c96025380000c560103fdf9708a503d240089e03127068a3044900248d058b6000bb7dcff2553412139250b4,
0x17680a0540d0e0367c0117ec000e95c3f8087f06c230094e801244114f4192880c191f827c0f23c27290104900229de448c26084431d01f0e00d2a45f1e4880f4b1091c00d9f049c574fc561dc3d3881239424181fa2856d3856a0003a045fb040a70a0a503d240089e03127068a3044900248d058b6000bb7dcff7e4117e08f,
0x17c0df0c49b1b8e2048e5090607e8e15a8000e90880029021fc561fd574443fdc7475fe18ddc29573181fa5a4843c4790d9f00003a4203d7fc031947719c1e5982a2e800595682dc582e59d001681891d7f9ec4c45a50c98149ce539cb46c9c514690d9f037c3126c6e3881239424181fa3856a0003a4203d561fd0750115103,
0x153e0445c3a8040041e0329c3a8040008e02064647dd3c004ba0013b1b0b70588c0248f09c9104524008a2031231ac9f03ca4040ff7e4a77915914c2110c38034a90f03d1bd08800117ec770f4e20493f1592715ce5090607e80d0e0367c0b9674a15b4e15a8000ea017b14321d31168527395914c380343d7fd1b271451a436,
0x105036180110220804c511745312d400801605d451c4190e9500514d179160851b139430cd1913d5c01c34011590a4330c8088184d2a40402055130072254f8115b814037480005036044df81c7a1380b1980312c4018c1b0c8042d800194770d5102ec2d599a94819e2e59d000360444c022061f43a8040056e052c03a80400,
0x1814b967423808000d8600400801433828170643a05cab54014269e25345e1780645821175ef46c4e4644f1343f570070d004564290cc320220837e0753e0456e05000140d8600460904c531685526d300881805c512293322c172acda0152f278060209a788dd2a832010052a45e018354404c8185d785666a4df81c0374800,
0x156e0500036180082ee0c08c5c0193a0045f1ed3f0c1245e0906ac785e42002825194120380f1555801d5d2940c0540b20434010338293d1a8238095b814000d860040080160b6e4131952129824799680a9251ed671dc5e0186400c5d08c6306d3a004b60013f0c127068bb0ac906b0671e84e02d651244b1004d2a53d1a95b,
0x1420361800883c3a06017541d605cab36805269e2374aa178061760d49428298102a45f0900a084360380e04c3e409db1980314c5a1942f4c0221300b5049a4bc9e12c4029573054454101808e0241e030010818010138de4c93e1888c0ce0e0248f0b8910693c005260093b08d23070004f88c4905d835ac2442b19c1e08e02,
0x1060b9674037494f810238095b8150780c0042036182107792744c77458785e49a7acb21342002951304b5454251951a08412039173280f1555801d5d2940c055430cd3120d1913c0b20434010338388d0586306cb6000bb8313f16d3322cdf2244f0b0060200582c118241511504060b15a4238095b814b9674037490780c00,
0x129061046110786600cba00065064b7058631b53c0048c8344a02d3f16c4f0b00602005094dc0153b08cdb0d45c0185f788df1305404c511749b2ac5312d250a1400801605ca6041451c4190e8a917d50050240294d178210d9160840e0391b13813191430cd1913c4d0fd5c01c34011590a4330c80883c11824a55cc1511504,
0x10161219ddb4bc9e12c4000dd2000141846240833850102a45f29de40900a49c571dc3d388123942408e023856a000a41842084c1705c4b0650f1481327039154992649d1448a4c822368054c4e73742537c3126c6e38812394243856a000141852e0161207c75098792212200824701257092715c770f4e2048e5090e15a800,
0x1420114f85d85c14534ac5443a500200601750c8705c4b0544541018514690da1553e0441e030010814e16305507ad1a085430cd3120d1913c3401033851173295801d5d191030f8120380f0d82084c118449b1b8e204863770e5090df0c460840a55cc15115040615b814e15a90780c00420368540b13c2c1342f0180819003,
0x10e0f11e4df7c45385933164368545f8615b81423808b9674037480042060868650480e0900a03c96085ab3f9f72442b08e020003718010190bb8649b15013060171448a05cab36805269e2374aa054454101837df114e164cc590da1541e030010817e187e08f0b8650bd3c0044c7bd3b08d23070df7c453859331643685400,
0x10a40b1515801d000755d191030f812038ff71c0f0d91d7f82084c11844637706086969210f11e40d0e036854a55cd5b814004221b054090a40b1515801d000755d191030f8120380f0d8200282517ca8040a70a0ff71d248351d1608d058b6000bb864650653c0041185d3f16c0602005094dc0153b08cdb0d45c018a55cc0d,
0x10053b08ca15b4a9874001753e232235e9430cd1913c34011590a4330c80882c0402007224118850886c03748001803637e22010350fc330c84c7bc087845c0185f788df2349c0e499284148249b8800018036046211f0e887c0026e20104e75aceb878003a21f2390886c003ae1e0f10886c002a61d27d0886c000661c05409,
0x116436890b9674037489b880001822605c152841712c980e4527c49d234198709b880004c8df8943f1300b0d00412c6d0cc32188030220c19c1e2e8002dc1623223194194f0014fc5b13c2c0180801425370054ec2336c351700617de237e2226e2000dd22e59d000600da2403c9e030a4040a3044a70a090025248348f0b93c,
0x1194190146a4842d19c1e4f0012e8004ec6c2dc162300923c2724411490022880c48c6b27c0f2921100dd24fe292e59d49e282856d18226000360462a15860898004fe2915c608980049e280c4608980037e27864ba000117e0b70588f0b8650648c88d3c0053f16c0602005094dc0153b08d23070db0d45c0185f788df89533,
0x1368054f46a374250462a49e282856d1822656e0553e044fe2937e27000360162d04c5530c5312d440801605d412b0154381987000141425362c0814321d451c45204d50050552654d4393208814849412692f2793139c51228da014dd0954f81060898df89c00014338ac3f0d0041300b13c2c0cc3212c6d018080219e18803,
0x18a0a15b460898b967403748000d8338bc0a084e209465291dc049b9188034842d19c1e024321942f1300b12c4013c2c018080162d08e021822656e0500dd2000360ccbb8b80923c2724411490022880c48c6b27c0f29213084360380e04c6457007564ca4582146cc1540145362c50c334644f0d0040ce2b2346c1448a4e801,
0x1305500514d8b051324631b52e0884a02d430cd3120d1913c4d0fc34010338bd3322c4f0b006020058b4118a93f8a4b9675278a0a15b4608995b8154f81003748000da300248f09c9104524008a2031231ac9f03ca484c210d80e038130f90276c6600c8d0586306cb6000bb8b8650bc4c02c4b100118a84f0b006020058b527,
0x12880c4f41948c6b27c0f19234292114fe2949e282856d18226000118d427239f84900248c6b292110da3049e28182260006404634210368c0005a6331e4368c0003c6320e0368c0000363100c65064670793c004ba0013b1b0b70588c0248f09c9104524008a2031231ac9f03ca484c210d80e038131915c01d59329160851b,
0x1000918f8650923a000138f40249e2848e39001248f00c2856d27e38000a28ec0a08e0208637000248e86b29236001238e40f292360009f8e0e229236000218dc150242902c54560074001d5746440c3e0480e3fdc703c36475fe0821318ddc0363156e05046353c6325a63318226000a48d8092346c23c27244114e80149002,
0x10653c9186491c00921f70da303fe422ea450006491c014fe294ee440013c918002e59d2de43000ba9146c232410013b9101623241000b790c9603a40000ff908092463e23e3f0008c9040e0463504e3d0000e900274923c0008f8fc1128a3b]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat CF :=
  checkW_sound CF c_K 10 c_P (by decide +kernel)

theorem no_col (col : ℕ → Fin 3) (hcol : ∀ e ∈ E0, col e.1 ≠ col e.2) : False := by
  have hab : col 4 ≠ col 49 := hcol (4, 49) (by decide)
  exact unsat (sat_of_col (fun v => sig (col 4) (col 49) (col v))
    (fun e he h => hcol e he (sig_inj _ _ _ _ hab h))
    (congrArg Fin.val (sig_p _ _)) (congrArg Fin.val (sig_q _ _ hab)))

end PEqualNP.Outside.L_lib_27831

theorem PEqualNP.Outside.L_lib_27831 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 12), (0, 36), (0, 50), (0, 52), (1, 8), (1, 42), (1, 57), (2, 5), (2, 29), (2, 42), (2, 57), (3, 13), (3, 25), (3, 43), (3, 55), (4, 29), (4, 37), (4, 38), (4, 49), (5, 9), (5, 19), (5, 27), (6, 20), (6, 31), (6, 32), (6, 35), (7, 10), (7, 31), (7, 32), (7, 34), (8, 12), (8, 39), (8, 46), (8, 50), (8, 53), (8, 59), (9, 43), (9, 55), (9, 57), (10, 20), (10, 35), (10, 40), (11, 18), (11, 22), (11, 33), (11, 41), (12, 16), (13, 36), (13, 50), (13, 53), (14, 22), (14, 28), (14, 41), (14, 44), (15, 36), (15, 37), (15, 48), (15, 52), (16, 30), (16, 52), (16, 59), (17, 34), (17, 35), (17, 40), (17, 49), (18, 24), (18, 44), (18, 45), (19, 29), (19, 37), (19, 48), (20, 30), (20, 34), (21, 31), (21, 34), (21, 40), (21, 58), (22, 54), (22, 56), (23, 26), (23, 30), (23, 48), (23, 52), (24, 41), (24, 54), (24, 56), (25, 36), (25, 37), (25, 38), (26, 27), (26, 38), (26, 49), (27, 43), (27, 48), (28, 33), (28, 45), (28, 56), (29, 51), (30, 47), (31, 49), (32, 40), (32, 56), (33, 44), (33, 54), (35, 56), (38, 43), (39, 42), (39, 47), (41, 58), (42, 51), (44, 58), (45, 54), (45, 58), (46, 55), (46, 57), (47, 51), (47, 59), (49, 51), (49, 56), (53, 55)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  intro E hE hcol
  subst hE
  obtain ⟨col, hcol⟩ := hcol
  exact PEqualNP.Outside.L_lib_27831.no_col col hcol
