import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27795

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

def E0 : List (ℕ × ℕ) := [(0, 17), (0, 25), (0, 31), (0, 41), (1, 13), (1, 24), (1, 29), (2, 26), (2, 27), (2, 37), (2, 38), (3, 4), (3, 7), (3, 30), (3, 42), (4, 36), (4, 43), (4, 45), (5, 9), (5, 13), (5, 51), (6, 13), (6, 20), (6, 40), (7, 23), (7, 36), (7, 44), (8, 25), (8, 35), (8, 36), (8, 41), (9, 17), (9, 21), (9, 31), (10, 12), (10, 21), (10, 22), (10, 34), (11, 13), (11, 34), (11, 40), (12, 29), (12, 46), (12, 51), (13, 15), (13, 16), (13, 25), (13, 26), (13, 31), (13, 32), (13, 37), (13, 39), (13, 49), (14, 17), (14, 21), (14, 34), (14, 40), (15, 22), (15, 34), (16, 29), (16, 51), (17, 28), (18, 33), (18, 39), (18, 46), (18, 49), (19, 30), (19, 36), (19, 45), (19, 48), (20, 26), (20, 28), (20, 38), (21, 51), (22, 39), (22, 46), (23, 32), (23, 45), (23, 48), (24, 27), (24, 37), (24, 47), (27, 33), (27, 35), (28, 40), (28, 41), (29, 47), (30, 32), (30, 43), (32, 42), (33, 47), (33, 50), (35, 38), (35, 50), (36, 50), (38, 41), (42, 44), (42, 48), (43, 44), (43, 48), (44, 45), (46, 47), (49, 50)]

def vcl (v : Nat) : List Nat := (List.range 3).map (fun c => 6 * v + 2 * c + 2)

def ecl (e : ℕ × ℕ) : List (List Nat) :=
  (List.range 3).map (fun c => [6 * e.1 + 2 * c + 3, 6 * e.2 + 2 * c + 3])

def CF : List (List Nat) := [[6 * 1 + 2 * 0 + 2], [6 * 13 + 2 * 1 + 2]] ++ ((List.range 52).map vcl ++ E0.flatMap ecl)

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

theorem sat_of_col (col : ℕ → Fin 3) (hcol : ∀ e ∈ E0, col e.1 ≠ col e.2) (hA : (col 1).val = 0) (hB : (col 13).val = 1) :
    FormulaSat CF := by
  refine ⟨asg col, ?_⟩
  intro cl hcl
  rcases List.mem_append.1 hcl with hu | hcl
  · rcases List.mem_cons.1 hu with rfl | hu
    · refine ⟨_, List.mem_singleton_self _, ?_⟩
      rw [lit_pos col 1 0 (by decide), hA]
      rfl
    · rcases List.mem_cons.1 hu with rfl | hu
      · refine ⟨_, List.mem_singleton_self _, ?_⟩
        rw [lit_pos col 13 1 (by decide), hB]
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
0x2eb00184003523bf92e657e9c9f42a0045532b78926109110030536007e2c59c00000004694740f19a004e80000ea00001d20000001c8ab3c97c007e560014ae2229e81e3343898420d08848281c05080500612134102b018d0321509814084e1e824644b0387c4e170116c920100074a60c07060d891080a4ac6e0006816b3,
0x3045924c731f2934552e30b0fcf631003d800007a80000f400001e600003c800007880000f000001de00003b8006451b411ea0261d4700085800e6740043000ed004359ebe3b2221106208ecd6a2471fc00600d93dc04420479c25d7298e350f212554ea6002b50b026bbfd14005c405b0de0042614006e801d8001b000c400,
0x2da000b5a69c3c39cee2c901a22d0e230bd180089b150c9a620012cdb1d000bc7d40398b2902aab8dedf8d88a382e0009400002b8c001035d00192c25dc5000c350a26325100301481e00474b06d582493e9e0033172f864441ee8b801c400667db5a30005e128e1075f800a0d21bbe4f8aa21800005c2d0000105001a4d400,
0x15e8022edc5415196485a31da88363208ceb6653651ab56a8f95e81]

noncomputable def c_K : List Nat := unpack 9 c_Kw

def c_P : List Nat := [
0x2b58204e041b83a0602b48604616b3880424af789bda12648a91800fe0fc38ef2e7a948140095cb5e85205001df2c79948140071cade452050018b2a7894814005fca5e0520500143287794814004dc9ddc5205000cb267694814002fc95d852050008f2475948140014c8dd45205000472274821640058c85d008590012720,
0x21c2592c9e6a8b030840b8ca208287441290ebf7609e364978af87ebd459a4c0482e9a1df2c2fc94004c679ce623299af2626796219940294aed92f895cb400cc971be60ba460c6201047ae6264792096181191a0a16668204e0e855c0524eb85d994f0263bcba1e8448add6e837fada12648a91800150f9d0632f12c8d0527,
0x3327fad96e8316b0036fb003682b3445b1867020db0d850164a30632412a45912363c5020741344566777d42822b80a49d8d0f62aed88c5950016cfe891e11d0c84ccc28b942aed870609b1867053330d850a08a30630d23a3d831208445147497c3d08915b8c0d62f44b70991523424c8df7c8b580b741b1654006d0543f32,
0x20e1c0366e1d1d93a6acf41018941c42c149e6a11c88003c26200873724186085d81b485486253459c894397e4a00453388336368459a13663a00aa226b9cd89f65a86500075038f73581240632612a35752564c4021000dc5595034643823234142ccd0409c26670d80a3e002e359e5fe317f37899137ec1df8dd14870501f,
0x2d59e02c833621cdd9ed040854ac002cce87f3845941e0277693ddf2c000f0b44c791be770c2102da42a20cd99f0b22148930a7b07dea92689448f24003c9143e2cce83c7d489fe12ac020a920ab4789e1029918015c7a79ce419194446d1c882513838878392d1b178322ca0f013bb49eef96000986f1fce01e251a8846938,
0x2773831654006ec39710084d00ca78132e8287563add2b2212b0867275ab1d17020dbfda90a08c95a70d40b1654003b439710083cfc04cb33b244330192900733692a4a8d803b5d28340bcbc5833870006ca66a331b73e0645ca71937c7040700b4861a73688023c6e8d3367a6d08b342693740155003738ad4a6e003a94c0e,
0x26b18d045e8962ca800146ec1e861b7fc4a0298610cc2c5563b0c331162ca80014812ee848a88040e8268991cf2658a91a18115d0503c28859996e990d9c6081384d020f3f80a6172970b1561e840cc403a293b9c000146e8c6821185b521a477f06e241081a2e2b0f630ccf02661a54ead588a596c140d0a176c40f9903a29,
0x21b389d04d04099e4cb09a02e8281d149dce0006ec1a1d00892d971452a85d2e194d2e0281e142dd321b38c1026bba14258b03460745307a180028dd87d11341e14060aa1b4b05d311008400371360bfdb08e18c884a9189c9d70c6199e04cc34a9d5aab60a2ee85156540d190e08c95a70d40ae50a1d149dce08d6bc2dac2c,
0x3470acd1b73e000d94c6e6a332921639c5ce23696219940294c59931595cb4006e664be90998204d6d4584d0172970b15433468991e02b4860461f4483d0e16d646b5c586b18d045e890e8a400146ed1d728e18c904a916449d8d140842027236c4452d0538bf8361a1440e281f4d000388c834022419a311a28100f0a2228a,
0x27f4ea5010a2269f4ae972b27d38e802aa0060e9e39c56a5373527c6f984bc5847920a646939028650001b1695cea6db314d4b059050e4335220944e0e21e304b25c581919379c02c73989346eb20946db6b56d0fd7a8b34980905d342c6425f92800dccf90d2806a92a29442d803b2004d74db2ccf30194be91336cb7898dd,
0x34e1cc7a7ab20946d1cb53a13a9919379c02c6f9d9cda2b190800785a66bc8994d059066c439bb3da0810a95800599d22d411a0645c963f4692838001e16a30f227132989f8c03099318d924e416388d994028b94d922e8e082434a670a9a251699ccb00024148ae38229c9e41f7a961eedd56010549055a784edc3d07a3e2d,
0x335739b0b00024148f5392b8e08a7249c81c72b23c90005a573a9993279d401097122545ee411a9806e111294760e9a9ea72f2a72a5bc939038e56001e1695cea66d3e748b3a96000420595c2a3f1d2000c83270e81a391a0801e85518946b38074d4b6622d19cb2b4094dd44b31b905424ca6ac642659308e44002d0f19af2,
0x2f93c0dd4a9c1e26548939038e569b9380006cc2d3cea69d3f079444d3e95d3e9c740141d3c738ada94950ca0003675330f46e535483ef52c3ddbaac020a920ab4f09db829918015cf23dd445cc80147040cb33c869530191be612f3bb500ed92a2a0071f16a9c5e940425c48e411b5cecce1538444a51dba00ad128b4ce60e,
0x2420595c2a3f1d2000c83270e81a391a0801e85518946b38074d4b7375110542622d13298672c93ce8b4094654eb31c88e4465932c642001e169e51faa52db44c538bdbb194a02068174b89066a67208da8076b9d9c2226fb65b2d2740141d3599541d63d7e025f67c739b158043d4e55e7b36004d67a2c001568f2b8e0d279,
0x26fab29eab1faa3cea6f93c0dd4a9c1e265483d3f30030bd3eafe529b9380006cc2d55c00599d15c2a3f1d2000c83270e81a391a0801e85518946b38074d4b6622d19cb2b40922ca137512cc6ef01393276ed2788e4465932c642ef96000785a791beac208e8ba431b640092c0865c692a2f49c8000cc8f29eab3a459d4b000,
0x2aa023ac7aaf2ebf012fb2e0d02e3353352926f9c0f816a7aa90e6f1f1c9346eb2092d4b2662d18cb734074dc3a41204e46a82030901e816f884683806ab5523b1f9a80285541b47c5aab9a4f2f93c0dd4a9c1e265483d3f30030bd3eac642659308e44bf94a6e4e0001b32b1523dd45d63d57975f8097d970681719a99a949,
0x23e0593838439bc7c724d1bac824b52c998b4632d92d9f34074dc3a41204e46a82030901e816f8846838068ec7e6a00a15506d1f16ab2ccac0f4fcc00c2f4fa693cac642659308e44bf94800075a04bf47afb3e3aa9eac022bcf66c009acf458002ad1e571c3ca9c693cbe4f03d3f30030bd3eb32b0bf94800065aaca78f552,
0x2ae1e575389e2683a78a34eb500e7e0f35cec7d48ba00aac0239d00ab3fa865000752b8f4a66c3e6b89f8c03099318d924e416388d994028b94d922e8e0823e2d4a0212e2490d29c82337aed9c2a7088a508668945a673074d65abc2c00090523d4e665502b8e08a7249c81c72b95cb48f2400330b4ea573ceb73d37ce2368e,
0x2ab550100c1956aa40a4435004d2302b000b35e45941e0277693cdd523dd45e75b3690d0a1a1e575372701d69df2c00330b4ea572986d5f1d2000c3e9d20dc400792111459af034763f1c97cd4015e060d24260978dae1550100c19569f00aaa7d025f35c7eb81b2411b5494f5537d5a3f543dd45e75b5fca4075a00330b4ea,
0x2a6b2058e649388da340c6500a2e53648ba382090b6968128ca7d663726070976258c8400cc20138dd1eb188242db8e8ba340c6400a326f658d8e01639d8516752102e2e4b1fa3400cc201ba3c4bb1129128843afe300c7609e364978af9df2c004591473b0d1db84c0acd000de6d5802e352e0cd58fa04a6078f93fbf5c69d,
0x28aaf20dc40079212304e2cd9812f93fbf5c6aa0201832ad548148803ad0015cfa35d9406a510aa4acc80125810cb22a545b1eb19be612f1636ac04f31ce01d370e9048082032042a5600164f46a009a484aa022b4f8fa04be6b8fd7037cc4d9208dabe7ba8bceb66d21a143535308801e25300f2ba939008e440066169d4ae,
0x203074d552543d079b0073e95dae9474014681773a0066e4003a8fca61b351f36820b600e360bb5456335626078e602a7556e9570d4b8060cbeaca05221a80269181580059b313ce8b4094654eb31cc7aaad756a9ac8850d1b4863caebceb6b19080eb49b93800b4cc752bace1c2592c9aa18b030800b1f8ea36a0219d50006,
0x29517b8e569390001d47e7e29eda03528855256640092c08659152a2d8f5a8df3097dad272000331d47e7e33d4d6c04be6d0fbb48dcc4deb036c58d53b801d47e7e29a5f6b0b1c46c73b0b28051729b245d1c10486948b34980905d3417e4a006633e3c6eb50f132ac4eaac6417030646a5c02aa9372701d6800367dda476a4,
0x20f428684a601e034725f5e061825e03064763f02910d40140854d2302b000b2927a07de76e37cc19f6c97dad4f6d7e975eee53fabcda7b5759c075a5fca4472249c8000cc2d3aade2a68945a6732c00090522b8e08a7223c90005a673cedd691b905f4096c01df2806a8adcc057495cf81e3dcd41e227008dca244b021aead,
0x2392f964f43b1faf0306a00b04bc6d708183205553e812f93f9a484aa022b5227c0f1eea2f3b733ed47f8e3f47a6f984bee0eab788e44bf9480eb400661695d1eb8b91f0091905df7691b9886a946f581ac076d8b1aa776cb99fa3d003ae5f7001a9442a92b32004960432c8a9516c7ac64f31ce01d370e904813530a080c20,
0x23c068e4bebc0c304bc060c8ec7e05221a802810a9a460560016524f40fbddca6d3dbcedcaeb8b3ed51fb91be612fb804d60eab780eb4bf9488e44006616ae66d0788822e77008d4c0352885ca245495990024b02196454a8b5c72b49c8000cc0947ee4639c0389d639b87482409a98504061003d0a1a1298102151e034ac00,
0x2416734054cfb521550d38f0e6ea6d1f16ae62391001986e8f5d832072f01488c00c1a802bd2f9a63a03ad2fe5200360e6ea546c01d50036b9d94a3b740141d35739b0f5397907dea5856011564234004d7657dda46e626f581b62c6a9dcda3e7bac4005b573a94d2fba18e700e2758e6e1d209026a6141018400f428684a60,
0x3308fdca5f7009ac000cc75de40ed515b6482e6028dad2e9573eaca6a009a484aa022b4b0f40fbce727b65a789aa36604ae51eaab5d5aa6bb9b47cf75896ae6a19400198ae755e006a510aa526c80104ae4cb22c7aec6f984bee85ab980198ae7529aee0f109844a609a038780d9b874764e41019023a1f02e7263219a89d63,
0x35e7dda5e7391bdf8f7356a9b81e3b3690d0a1a1e53d997b002b9d45a45297004f374f5d8278da81e250665eddf2c00479177f194bc59314db6ac0d603b7cc4d920ccefa006a0defd1f665ec0133beb79997b002a6f97a75de400ccbd80d4a2154a4d9002095c996458f5d8df3097dad4f6d7e974feaf575e000cc755eaec6f,
0x2b40933cd11953acc725c2447afe6134a2b04580015c606800a14346d218f29e6bb2bef02b19097e4accbd8015cea2d60c46e51238444960403a6a95179ea72a601bcabca5c021434580015c6068009aecafbc09b4863ca7b8e5693902a6f8ccbd8015cea2d22b042b6a5f9cc051b5a5d2ae003a9f781181a00256001aeca59,
0x2007ee2d5eaec4800ff8ac2baf0c00576266a0fc23af0c003de2302ebc3001f787373500ea401b5d36a773cc0641036cbee0d97304d60a9be4cefa0fc2001d786022b4b0ab213d03e6800bce72f7589b47c6bb29ee6a5ac1bef020fc20015ceac28212e244a8bdc8235300dc222528ed272071cad537c0003f0966279d1e76e,
0x102baf0ce7c7ba71c00c8201f18d0039f1e573e63000e9c7025f7877ee2c00f8c6878f7883fe28007cc61755d89]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat CF :=
  checkW_sound CF c_K 9 c_P (by decide +kernel)

theorem no_col (col : ℕ → Fin 3) (hcol : ∀ e ∈ E0, col e.1 ≠ col e.2) : False := by
  have hab : col 1 ≠ col 13 := hcol (1, 13) (by decide)
  exact unsat (sat_of_col (fun v => sig (col 1) (col 13) (col v))
    (fun e he h => hcol e he (sig_inj _ _ _ _ hab h))
    (congrArg Fin.val (sig_p _ _)) (congrArg Fin.val (sig_q _ _ hab)))

end PEqualNP.Outside.L_lib_27795

theorem PEqualNP.Outside.L_lib_27795 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 17), (0, 25), (0, 31), (0, 41), (1, 13), (1, 24), (1, 29), (2, 26), (2, 27), (2, 37), (2, 38), (3, 4), (3, 7), (3, 30), (3, 42), (4, 36), (4, 43), (4, 45), (5, 9), (5, 13), (5, 51), (6, 13), (6, 20), (6, 40), (7, 23), (7, 36), (7, 44), (8, 25), (8, 35), (8, 36), (8, 41), (9, 17), (9, 21), (9, 31), (10, 12), (10, 21), (10, 22), (10, 34), (11, 13), (11, 34), (11, 40), (12, 29), (12, 46), (12, 51), (13, 15), (13, 16), (13, 25), (13, 26), (13, 31), (13, 32), (13, 37), (13, 39), (13, 49), (14, 17), (14, 21), (14, 34), (14, 40), (15, 22), (15, 34), (16, 29), (16, 51), (17, 28), (18, 33), (18, 39), (18, 46), (18, 49), (19, 30), (19, 36), (19, 45), (19, 48), (20, 26), (20, 28), (20, 38), (21, 51), (22, 39), (22, 46), (23, 32), (23, 45), (23, 48), (24, 27), (24, 37), (24, 47), (27, 33), (27, 35), (28, 40), (28, 41), (29, 47), (30, 32), (30, 43), (32, 42), (33, 47), (33, 50), (35, 38), (35, 50), (36, 50), (38, 41), (42, 44), (42, 48), (43, 44), (43, 48), (44, 45), (46, 47), (49, 50)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE hcol
  subst hE
  obtain ⟨col, hcol⟩ := hcol
  exact PEqualNP.Outside.L_lib_27795.no_col col hcol
