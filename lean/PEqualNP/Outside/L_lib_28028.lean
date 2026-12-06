import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28028



noncomputable def neg (l : Nat) : Nat :=
  match Nat.beq (Nat.mod l (nat_lit 2)) (nat_lit 0) with
  | true => Nat.add l (nat_lit 1)
  | false => Nat.sub l (nat_lit 1)

noncomputable def bit (T l : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight T l) (nat_lit 1)) (nat_lit 1)

noncomputable def setBit (T u : Nat) : Nat := Nat.lor T (Nat.shiftLeft (nat_lit 1) u)

theorem bit_eq_testBit (T l : Nat) : bit T l = T.testBit l := by
  have h : Nat.land (Nat.shiftRight T l) 1 = (T >>> l) % 2 := Nat.and_one_is_mod _
  unfold bit
  rw [h, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow, Bool.eq_iff_iff,
    decide_eq_true_eq]
  exact ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl _⟩

theorem bit_setBit (T u l : Nat) : bit (setBit T u) l = (bit T l || decide (u = l)) := by
  have h : setBit T u = T ||| (1 <<< u) := rfl
  rw [h, bit_eq_testBit, bit_eq_testBit, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]

noncomputable def litVal (a : Nat → Bool) (l : Nat) : Bool := a (l / 2) == (l % 2 == 0)

noncomputable def ClauseSat (a : Nat → Bool) (c : List Nat) : Prop := ∃ l ∈ c, litVal a l = true

noncomputable def FormulaSat (F : List (List Nat)) : Prop := ∃ a : Nat → Bool, ∀ c ∈ F, ClauseSat a c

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


noncomputable def Trie.get (t : Trie) : Nat → Option Nat :=
  Trie.rec (motive := fun _ => Nat → Option Nat) (fun _ => none)
    (fun v _ _ ihl ihr k =>
      Bool.rec
        (Bool.rec (ihr (Nat.sub (Nat.div k (nat_lit 2)) (nat_lit 1))) (ihl (Nat.div k (nat_lit 2)))
          (Nat.beq (Nat.mod k (nat_lit 2)) (nat_lit 1)))
        v (Nat.beq k (nat_lit 0))) t

noncomputable def Trie.root (t : Trie) : Option Nat := Trie.rec (motive := fun _ => Option Nat) none (fun v _ _ _ _ => v) t
noncomputable def Trie.left (t : Trie) : Trie := Trie.rec (motive := fun _ => Trie) .nil (fun _ l _ _ _ => l) t
noncomputable def Trie.right (t : Trie) : Trie := Trie.rec (motive := fun _ => Trie) .nil (fun _ _ r _ _ => r) t

noncomputable def Trie.set (fuel : Nat) : Trie → Nat → Option Nat → Trie :=
  Nat.rec (motive := fun _ => Trie → Nat → Option Nat → Trie) (fun t _ _ => t)
    (fun _ ih t k o =>
      Bool.rec
        (Bool.rec (.node t.root t.left (ih t.right (Nat.sub (Nat.div k (nat_lit 2)) (nat_lit 1)) o))
          (.node t.root (ih t.left (Nat.div k (nat_lit 2)) o) t.right)
          (Nat.beq (Nat.mod k (nat_lit 2)) (nat_lit 1)))
        (.node o t.left t.right) (Nat.beq k (nat_lit 0))) fuel

noncomputable def Trie.All (P : Nat → Prop) : Trie → Prop
  | .nil => True
  | .node v l r => (∀ c, v = some c → P c) ∧ All P l ∧ All P r

theorem Trie.All.get {P : Nat → Prop} :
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

theorem Trie.All.root {P : Nat → Prop} {t : Trie} (h : All P t) :
    ∀ c, t.root = some c → P c := by
  cases t with
  | nil => intro c hc; cases hc
  | node v l r => exact h.1

theorem Trie.All.left {P : Nat → Prop} {t : Trie} (h : All P t) : All P t.left := by
  cases t with
  | nil => trivial
  | node v l r => exact h.2.1

theorem Trie.All.right {P : Nat → Prop} {t : Trie} (h : All P t) : All P t.right := by
  cases t with
  | nil => trivial
  | node v l r => exact h.2.2

theorem Trie.All.set {P : Nat → Prop} :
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

noncomputable def mask : List Nat → Nat
  | [] => 0
  | l :: ls => setBit (mask ls) l

theorem bit_mask : ∀ (c : List Nat) (l : Nat), bit (mask c) l = true ↔ l ∈ c
  | [], l => by simp [mask, bit_zero]
  | x :: xs, l => by
    rw [mask, bit_setBit, Bool.or_eq_true, bit_mask xs l, decide_eq_true_eq, List.mem_cons]
    exact ⟨fun h => h.elim Or.inr (fun h => Or.inl h.symm),
      fun h => h.elim (fun h => Or.inr h.symm) Or.inl⟩

abbrev Cont := Trie → Nat → Bool → Nat → Nat → Nat → Bool

noncomputable def stepRead (k : Cont) (db : Trie) (id C F P x : Nat) : Bool :=
  Bool.rec
    (Bool.rec (k db id false (setBit C x) F P) (k db id true C C 0) (Nat.beq x (nat_lit 0)))
    (k db (Nat.succ x) false C F P)
    (Nat.beq id (nat_lit 0))

noncomputable def stepUnit (k : Cont) (db : Trie) (id C F P x : Nat) : Bool :=
  Bool.rec false (k db id true C (setBit F (neg x)) 0) (Nat.beq P (Nat.shiftLeft (nat_lit 1) x))

noncomputable def stepClause (k : Cont) (db : Trie) (id C F D : Nat) : Bool :=
  Bool.rec (k db id true C F (Nat.xor D (Nat.land D F)))
    (Bool.rec (k (db.set 64 (Nat.sub id (nat_lit 1)) (some C)) 0 false 0 0 0) true
      (Nat.beq C (nat_lit 0)))
    (Nat.beq (Nat.xor D (Nat.land D F)) (nat_lit 0))

noncomputable def stepHint (k : Cont) (db : Trie) (id C F x : Nat) : Bool :=
  Option.rec false (stepClause k db id C F) (db.get x)

noncomputable def tokenStep (k : Cont) (x : Nat) : Cont := fun db id mode C F P =>
  Bool.rec (stepRead k db id C F P x)
    (Bool.rec (stepUnit k db id C F P x) (stepHint k db id C F x) (Nat.beq P (nat_lit 0)))
    mode

noncomputable def stop : Cont := fun _ _ _ _ _ _ => false

noncomputable def runS (e : Cont) (toks : List Nat) : Cont :=
  List.rec (motive := fun _ => Cont) e (fun x _ k => tokenStep k x) toks

noncomputable def runWord (W M fuel w : Nat) (k : Cont) : Cont :=
  Nat.rec (motive := fun _ => Nat → Cont) (fun _ => k)
    (fun _ ih w =>
      Bool.rec (tokenStep (ih (Nat.shiftRight w W)) (Nat.land w M)) k (Nat.beq w (nat_lit 1)))
    fuel w

noncomputable def fuelW : Nat := 1024

noncomputable def runW (e : Cont) (W : Nat) (words : List Nat) : Cont :=
  List.rec (motive := fun _ => Cont) e
    (fun w _ k => runWord W (Nat.sub (Nat.shiftLeft (nat_lit 1) W) (nat_lit 1)) fuelW w k) words

noncomputable def entryIn (db : Trie) (e : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun q lits _ =>
      Option.rec false (fun D => Nat.beq D (mask lits)) (db.get (Nat.sub q (nat_lit 1)))) e

noncomputable def verify (B : List (List Nat)) : Cont := fun db _ _ _ _ _ =>
  List.rec (motive := fun _ => Bool) true (fun e _ ih => Bool.rec false ih (entryIn db e)) B

noncomputable def loadF : List (List Nat) → List Nat → Trie → Trie
  | [], _, t => t
  | _ :: _, [], t => t
  | c :: cs, q :: qs, t =>
    loadF cs qs (Bool.rec (t.set 64 (Nat.sub q 1) (some (mask c))) t (Nat.beq q 0))

noncomputable def loadB : List (List Nat) → Trie → Trie
  | [], t => t
  | [] :: es, t => loadB es t
  | (q :: lits) :: es, t => loadB es (t.set 64 (Nat.sub q 1) (some (mask lits)))

noncomputable def check (F : List (List Nat)) (fk : List Nat) (toks : List Nat) : Bool :=
  runS stop toks (loadF F fk .nil) 0 false 0 0 0

noncomputable def checkW (F : List (List Nat)) (fk : List Nat) (W : Nat) (words : List Nat) : Bool :=
  runW stop W words (loadF F fk .nil) 0 false 0 0 0

noncomputable def checkFirst (F : List (List Nat)) (fk : List Nat) (W : Nat) (words : List Nat)
    (B : List (List Nat)) : Bool :=
  runW (verify B) W words (loadF F fk .nil) 0 false 0 0 0

noncomputable def checkSeg (B : List (List Nat)) (W : Nat) (words : List Nat) (B' : List (List Nat)) : Bool :=
  runW (verify B') W words (loadB B .nil) 0 false 0 0 0

noncomputable def checkLast (B : List (List Nat)) (W : Nat) (words : List Nat) : Bool :=
  runW stop W words (loadB B .nil) 0 false 0 0 0

end PEqualNP.Outside.L_lib_28028

namespace PEqualNP.Outside.L_lib_28028

variable (a : Nat → Bool)

noncomputable def MaskSat (m : Nat) : Prop := ∃ l, bit m l = true ∧ litVal a l = true

noncomputable def BitsFalse (F : Nat) : Prop := ∀ l, bit F l = true → litVal a l = false

noncomputable def EntriesSat (B : List (List Nat)) : Prop := ∀ e ∈ B, ClauseSat a e.tail

noncomputable def HintInv (C F P : Nat) : Prop :=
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

noncomputable def Good (Q : Prop) (k : Cont) : Prop :=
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

end PEqualNP.Outside.L_lib_28028

namespace PEqualNP.Outside.L_lib_28028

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


theorem perm3 (x y : Fin 3) (h : x ≠ y) :
    ∃ σ : Fin 3 → Fin 3, Function.Injective σ ∧ σ x = 0 ∧ σ y = 1 := by
  revert x y
  decide

def cnf (V : List ℕ) (E : List (ℕ × ℕ)) (a b : ℕ) : List (List ℕ) :=
  [2 * (3 * a + 1)] :: [2 * (3 * b + 2)] ::
    (V.map (fun v => [2 * (3 * v + 1), 2 * (3 * v + 2), 2 * (3 * v + 3)]) ++
     E.flatMap (fun e => [[2 * (3 * e.1 + 1) + 1, 2 * (3 * e.2 + 1) + 1],
       [2 * (3 * e.1 + 2) + 1, 2 * (3 * e.2 + 2) + 1], [2 * (3 * e.1 + 3) + 1, 2 * (3 * e.2 + 3) + 1]]))

def asg (g : ℕ → Fin 3) (x : ℕ) : Bool := (g ((x - 1) / 3)).val == (x - 1) % 3

theorem lpos (g : ℕ → Fin 3) (v k l : ℕ) (hk : k < 3) (hl : l = 2 * (3 * v + k + 1)) :
    litVal (asg g) l = ((g v).val == k) := by
  subst hl
  have h1 : 2 * (3 * v + k + 1) / 2 - 1 = 3 * v + k := by omega
  have h2 : (3 * v + k) / 3 = v := by omega
  have h3 : (3 * v + k) % 3 = k := by omega
  have h4 : 2 * (3 * v + k + 1) % 2 = 0 := by omega
  simp only [litVal, asg, h1, h2, h3, h4]
  cases ((g v).val == k) <;> rfl

theorem lneg (g : ℕ → Fin 3) (v k l : ℕ) (hk : k < 3) (hl : l = 2 * (3 * v + k + 1) + 1) :
    litVal (asg g) l = !((g v).val == k) := by
  subst hl
  have h1 : (2 * (3 * v + k + 1) + 1) / 2 - 1 = 3 * v + k := by omega
  have h2 : (3 * v + k) / 3 = v := by omega
  have h3 : (3 * v + k) % 3 = k := by omega
  have h4 : (2 * (3 * v + k + 1) + 1) % 2 = 1 := by omega
  simp only [litVal, asg, h1, h2, h3, h4]
  cases ((g v).val == k) <;> rfl

theorem edge_sat (g : ℕ → Fin 3) (x y k : ℕ) (hk : k < 3) (hne : (g x).val ≠ (g y).val) :
    ClauseSat (asg g) [2 * (3 * x + (k + 1)) + 1, 2 * (3 * y + (k + 1)) + 1] := by
  by_cases h : (g x).val = k
  · refine ⟨2 * (3 * y + (k + 1)) + 1, by simp, ?_⟩
    rw [lneg g y k _ hk (by omega)]
    have : (g y).val ≠ k := by omega
    simpa using this
  · refine ⟨2 * (3 * x + (k + 1)) + 1, by simp, ?_⟩
    rw [lneg g x k _ hk (by omega)]
    simpa using h

theorem cnf_sat (V : List ℕ) (E : List (ℕ × ℕ)) (a b : ℕ) (g : ℕ → Fin 3)
    (hE : ∀ e ∈ E, g e.1 ≠ g e.2) (ha : (g a).val = 0) (hb : (g b).val = 1) :
    ∀ c ∈ cnf V E a b, ClauseSat (asg g) c := by
  intro c hc
  simp only [cnf, List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap] at hc
  rcases hc with rfl | rfl | ⟨v, -, rfl⟩ | ⟨e, he, hc⟩
  · refine ⟨2 * (3 * a + 1), by simp, ?_⟩
    rw [lpos g a 0 _ (by omega) (by omega)]
    simp [ha]
  · refine ⟨2 * (3 * b + 2), by simp, ?_⟩
    rw [lpos g b 1 _ (by omega) (by omega)]
    simp [hb]
  · have hv := (g v).isLt
    rcases (show (g v).val = 0 ∨ (g v).val = 1 ∨ (g v).val = 2 by omega) with h | h | h
    · refine ⟨2 * (3 * v + 1), by simp, ?_⟩
      rw [lpos g v 0 _ (by omega) (by omega)]
      simp [h]
    · refine ⟨2 * (3 * v + 2), by simp, ?_⟩
      rw [lpos g v 1 _ (by omega) (by omega)]
      simp [h]
    · refine ⟨2 * (3 * v + 3), by simp, ?_⟩
      rw [lpos g v 2 _ (by omega) (by omega)]
      simp [h]
  · have hne : (g e.1).val ≠ (g e.2).val := fun h => hE e he (Fin.ext h)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact edge_sat g e.1 e.2 0 (by omega) hne
    · exact edge_sat g e.1 e.2 1 (by omega) hne
    · exact edge_sat g e.1 e.2 2 (by omega) hne

theorem main (E : List (ℕ × ℕ)) (V : List ℕ) (a b : ℕ) (hab : (a, b) ∈ E ∨ (b, a) ∈ E)
    (fk : List ℕ) (W : ℕ) (words : List ℕ) (h : checkW (cnf V E a b) fk W words = true) :
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  rintro ⟨col, hc⟩
  have hne : col a ≠ col b := by
    rcases hab with hab | hab
    · exact hc _ hab
    · exact (hc _ hab).symm
  obtain ⟨σ, hσ, h0, h1⟩ := perm3 (col a) (col b) hne
  apply checkW_sound _ fk W words h
  refine ⟨asg (σ ∘ col), cnf_sat V E a b (σ ∘ col) (fun e he hq => hc e he (hσ hq)) ?_ ?_⟩
  · show (σ (col a)).val = 0
    rw [h0]; rfl
  · show (σ (col b)).val = 1
    rw [h1]; rfl

def E0 : List (ℕ × ℕ) :=
  [(0, 41), (0, 65), (0, 79), (0, 80), (1, 8), (1, 33), (1, 76), (2, 3), (2, 34), (2, 72),
   (2, 87), (3, 12), (3, 43), (3, 54), (4, 43), (4, 88), (4, 89), (4, 94), (5, 55), (5, 63),
   (5, 85), (6, 45), (6, 64), (6, 78), (6, 88), (7, 20), (7, 42), (7, 76), (7, 87), (8, 13),
   (8, 58), (8, 71), (9, 18), (9, 27), (9, 76), (10, 14), (10, 46), (10, 62), (10, 73), (11, 33),
   (11, 35), (11, 76), (12, 34), (12, 63), (12, 85), (13, 30), (13, 76), (14, 47), (14, 55), (15, 60),
   (15, 67), (15, 75), (15, 84), (16, 39), (16, 42), (16, 52), (16, 76), (17, 64), (17, 88), (17, 89),
   (17, 90), (18, 25), (18, 31), (18, 68), (19, 21), (19, 48), (19, 51), (19, 81), (20, 28), (20, 56),
   (20, 93), (21, 34), (21, 57), (21, 85), (22, 36), (22, 67), (22, 70), (22, 75), (23, 38), (23, 55),
   (23, 91), (24, 37), (24, 47), (24, 55), (25, 60), (25, 76), (26, 41), (26, 74), (26, 79), (26, 83),
   (27, 68), (27, 74), (27, 83), (28, 42), (28, 45), (28, 64), (29, 59), (29, 67), (29, 80), (29, 84),
   (30, 36), (30, 71), (30, 75), (31, 60), (31, 71), (31, 75), (32, 35), (32, 59), (32, 76), (33, 58),
   (33, 77), (34, 56), (35, 61), (35, 77), (36, 76), (37, 51), (37, 69), (37, 81), (38, 45), (38, 53),
   (38, 78), (39, 55), (39, 91), (40, 60), (40, 76), (40, 84), (41, 76), (42, 91), (43, 44), (43, 72),
   (44, 54), (44, 78), (44, 88), (45, 91), (46, 55), (46, 86), (47, 69), (47, 73), (48, 55), (48, 85),
   (49, 50), (49, 55), (49, 63), (50, 53), (50, 54), (50, 78), (51, 57), (51, 90), (52, 55), (52, 86),
   (53, 55), (54, 63), (55, 81), (56, 57), (56, 87), (57, 93), (58, 68), (58, 83), (59, 61), (59, 92),
   (61, 79), (61, 80), (62, 66), (62, 86), (62, 94), (64, 93), (65, 76), (65, 82), (66, 72), (66, 76),
   (66, 87), (67, 82), (68, 71), (69, 89), (69, 90), (70, 76), (70, 82), (72, 94), (73, 89), (73, 94),
   (74, 76), (77, 79), (77, 83), (80, 82), (84, 92), (86, 92), (90, 93)]

def V0 : List ℕ :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24,
   25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49,
   50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74,
   75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94]

def cert : List ℕ := [
  0x1134e0800573402480c9e33c780880713ce40949c600415fe0c4a8334b607814b54c8345f6264be115183800010200d2081284c14a0514832431485fb47557690472481a68dbe255550011e6809638cc80b90f7a50d7ad4a0e1d82d1478992e3097c2e54931d0b7b61216a17314111f52780545894006d61420026348e65447631c324960348d24808571d0158153e1e523804e5210171280e20d37134e03402433c7813c8406005054854102d425e34382e435e805c890447d41de5001b5200d2498764294931c5076e1675dea4c8344282e4c612435e8520c24bcb4764a70a00843def0acab516250001020026348e65447685cc50d13384d318194a0e12a0cd478992982d7c2e52d8280004080349511d92e520c21e0ce09015220d1381460e04c0394b8a04f391801057f26c2201c4b394212760015e0380d240c923490740547948c8405c832e6052d425265278040004080349511d9485f0b9221460e0141e14b8a04f391801057f26c2201c212760015cce092034f4d14dc00040d2091485f20420cb909ce1700e56f1e814d380d5eb4ad374a0004d1ec388772d80505c83064781300e0480412cdf03c79000101381433c780e14b8a14722180104140157f38c1720c191e04c038120104b37c0f1e4ce090d14dc8205c854f84f39c0004080349485f2052d4283adcb3a5c7768505083775e145060e000e6511d84bcb49f9cc00400704019bdcc004006a4b397d8e00000834009658e000006ccb2951cc0040062cb091d8e000005dcad771cc004003ec7f759cc004003d47c6e1cc0040037475699cc0040031474585cc0040026c73429cc00400194713b1cc0040014c6e375cc0040011c65321cc004000ec622cdcc004000bc4e1d1cc0040002c44,
  0x1710e8368e741ced73229420651c4006d6141f82634880428aa53514424da3a54c39d0723819455f2245532354e001b585026348804294d8a5083690c0b9457210f3b4ea0a0111f54188c006d4d22010a534e63a0da3a50f3b5db3ace9711120bdd77251170d4188c006d614098d22014d450e741c415fe276060d5f49a520384b033080dd51e114a6054b83452de94ce10438e94c4de5103775dc9505c63982876ceb3a5c4449013ad4d4002c240ec4557d40d7a2b81e2b4b13fd03188128a5d119d023c0d050e244ae0919471001b58507e098d22013a2a94f374090c4b10b4ac4082c1e816405791f52e0bc4e0007e3f8ad2c40c0fccd10ccc458301681046df8465f4164f2828585383981e205361d104d18264b00179159504ed040bd117c1155f624174ae07a2777cad5e4002aa2844901404dd4a60808497001b5200d23a14043d4d3b42c405df3fd038985d188128955119d02230193c0d023d4f19471001024ea282414f3b02f445c344ca1398280a0083adcb0aca800026450e876ceb7ad0c0b9d81410b35c0085026439d6768e90202b2a029285da141120bdd77251170ce60a0eb721440ddd98554383c0009914500e84c4de0a0e7724eb721d6141440ddd98554383d303254937015215040b5db7b14b7a50978c111f507794006d480348204a1403a10f3740708c9e0949c80857600418153e804e55f4e2210171280e20d37134e03402433c7813c84060055fe2705c8900010200d208014524dc22014325460e14b84d320d12f2d1d97ad497a02125d298213183d420dd4188c00040803494d39944434da0202b2ac2929e16169d8142137b5d77a800850267690b35c1219d0818d004f8363b0294f61e3bdcd194710013a3c14f3400e12ce5,
  0x1709396f0e409ce16f4e3555a011c94069a57ec97565200c51d5191f501a39b220172234281f2421616a1944a1343c6842e1fa3e3017e338cd378615a0ed598b15d4ec7948d520e88405d556bc834dcd0090cf205855fcac07a354d5574c8af4bc7e374ab5ed100bd13710e8368573c4935693b875e98a4111f6399d4e741c005414d09a14348806d514428da1823b9f237251bc12c1a019bb9e01d24a1a16e1d9a9a411db97f1a17e4008e218079a24754616e1d9e61b249bc12c1c019b99e81b252361823b464433305a041bb7f4593bc0015a388601e47d400303f34c41345b812d78101bd9f17b93d772b4006e8428ed190303f34c41345b812d78101bd9f17b93c433323a1805a04237250593bc1a0191e0c5bb9e01d2491d7e61a42921565a011c96069a36f895554e209ce5709ec14deb4ac76054e16e87549d340d5a59b539870573c493569e98a5772b400536381e1368601e88d0a44e1a42a199a1a011c96069a36f895554e209ce5709ec14c6a04deb4ac6d45c76054e16e87549d340d5a59b5398722217221420573c493569e98a400536388d1841e1368786842e7a8d8606e04b8ee4f6f6795e8408705b6ecd45e4d1101095dcad000568e1a4380978621a4280c0fcd310ccc6e04b168106f6796edfd164ef8705b4783186668475f96804768dbe38827485593955600056690e08684025d091660f8c211205540e812011536b80f1e60d000000415633c81109839418743a3017c6c04e33a406b458008d1841a221420293bdd03c5028985d19812895de18d033f8b12b01e2bd7d451098a5083b5cc5303953cdd19471001b58507e098d2201504293a2a8dd5e8ae079020b0ad2c4ff40c6204867408f00a4ef74226176257c101405100bd13,
  0x14282e06005435e205c864182d4148b0680643def07c900010805148072176394007c90479678585a8651284d0f1a10b15cf14de181e5232101720d3a87e8f8c05f8ce330014d850d2200fe2ba346115b0423859c90079408585a479678651284d0f1a10b87e8f1e5238c05f210178ce334de1820d3a5683b565628d573575603fd5e614a40a0088a5f22bd7d0aca2450da8e6750447d15cf13b5cc0015053426850d2201b53697e2a81e608422b4b161e521fd35000ae610fe8d57309ce16f4e3555a011c94069a57ec97565200c51d518e5591a39b220172234287948c8405d37860834e95a0ed595881f2423594a161698610a1f4561343d8343093569e98a55d580005361434880042382b9843f91e8606959d2b1d9077a8534d0357b5c24e5bc001e83488004136395646bcd0091540e8cf205574c87e5847d4d23217e318c9538b000348102b8fe8d1595892d2a81e1e8162b4b1000ae3f87c1f961090d14dccf2048205d578b8854ec00348800415d580293bdd03c5028985d19812895de18d0319471000ec8a0ff57a2e558815703b3382456d3a3453720817215231e015566171d527000d2200101d93541c151dd2b1d5277a8534d0357b5c24e5bc39027385bd38d55680472501a695fb25d59480314754668e6c8805c47d4088d0a865121a10b87e8f8c05f8ce334de185683b5662c5753b1e5235483a21017555af20d373402433c818d53555d321f8b12b01e2bd7a4082c3fd031881219d023c0293bdd08985d40501895f02ad7b8a5534402f24019614a444dc423d4c0a00807c8d3a0eb0aca84202d768d7415e1428da15cf12354e24d5a3b5cc7a6290447d41de58e675194710015053426850d2201b5450da054774ac7549dea14d340d5ed,
  0x10b6137b5057840053614201088ea346115a42dd612dbd9e5b97f21c16d1c0c61b9a51f7e9a211da59b5a16f622170e009e2186ce36ed360d535754e574d2132d396e61f454686de192441a018433497a101bb9ed799381d254573c493569e98a41f2406d445772b400534808d18456a178e5d614deb705ed4b0e209c786e0e16e8007a080568e44d5d516e1d9e61b9a5bc12da211db97f1a17e51c0c51f56094069a56fc9755800249ba86120395d30303f34c4132db812c58041bd7f85b3c1bb9ec433497a10179939772b40015a39484cb17e33a42318ca20171580ee238715d864008d15a879396e4172153b20d225703b1d815566171d52700080568784d5b805c854ec834895c0ec760555985c7549c794b1340d5ec14d39871eb705376ee22170e209e1f9ace16f4e5559a011c96069a37e8955611e0c5213c05a0405932c400311d7f03f34db812dbd9e5a59aa1c16e1b44c6a04e21420573c493569e98a400534808d1845686c6e842860686dc5075e1476dec4b8344382e4c612435e8521a600128421d84c8161290a69c2e43de9435e2528384182d51c884148505005065a500128421320584a42948698334b60d4ae06600414c0345f6264be115fce3518381300e52c8a13c84001284c84a520196942839dc93a5c7758505083776e165161000140760ea4cda30e9578c5536ba10164ce0920f200d11e810681558b60d000005361434880049083f8ae8d18456da009ce36f8e16e9a211d340d5a19a1a59b5398721816e1b44e221721d24c6a04e214201e0186943c1b23a1216a176381d2563859d49370151d8e55900e0102125de98a5378621fa3c6d43986109839423017e338cc005361434880049083f8ae8d18456c106803851de752c8a,
  0x13ad31378e9791000b1155f5035e87f4bcae6808d5394188c2f13a0d0000053426850d2200124223a3f9a07753384d4a32549370151d80e0102125d298200053426850d2200124c1da041dd404ab5ee2954d100bc90065137108f5300023114404e9790e975e1443de94b834528c94a608524dc084970014d09a143488004014769324c1dd8512e0d1d63a53384d0f7a54a3254937131378151d8e97100e011120bddb2a11528811771115ec2a021554c4aa078292907c584ad2c5845cc7f4d6346802125d298214188c0053426850d2200124223a3f8ae682144b834758e94ce1343de9528c9524dc0547603804045dc5562d569d5395d968e6c4de1b8805c88d17875144c4de1b0133a5c41a50f4482f8485a87e8f4457b85cab76ca8454a28c05f2a81e0a8088ce512b57f1ad0d0a4a4611a0084974a608506237a6290014d09a1434880049088e8fe2ba346803a55e3154dae840593382483c803447a83400000d25501177027385bd38d55680472501a695fb25d5900092688e4485db0d535755396e4007a0808d21e4d8e4569d59e9b812e36181bb9e23932dbd7fa1a16d200c6199a11d7e51f561a011c94069a56fc97558573c493568005363a871a2395d968d3269dd9728e80a0eb534900648f54a26176257c0e770e29781100bd020b1135f1015e4ac078ab5f98210987295152882a020297644b37cce090d11e8171dc1075d0b7595b6808d539298214188c0053426850d2200124223a3f8ae8d1846802c40de0405798a05d2b01e895f02ad7b89d524402f23819455c52454d3a9a34c9a7764a744ca12354e4a608506230014d420fe2b90a0584a0a5d90ed595895d58000348803f8ae8d15a041d7252361801a0181d232397581f2421616906,
  0x18d62188d17875140849748dff4a6087a62942cd70014d09a141d1588004c769308e8148c86d68027395d938dc1385ba68e6c7a8534d035881f77b52c4e5291e0151dd254903249e048105780c9e088070949c600415f62651838525dd5fe0c4a83352e134b6074c8344bda04de185683b576340849748dff4a6087a62942cd78751488d170014d09a141d1588004c769308e8141b635884415f6266049c5183809007525dd08c9e5fe0c808574a8338160452e134b607498324c834495254bda01d8154de181e5295683b4e1f788e91576348d05f8c65060842885166150d0849748dff4a60842cd70014d09a141d1588004c769308e8148c9861ae1f0e9578b9534c15c0ec7a0595b8cc7d4d000561541fa33874354d61a4de188785c5683b88e915763400158881388d5f70202b2ac29292161698410a1343d834300009a14618697cd14871d91b01368e6c1ad16390278805c38dc187e1a385ba7a8534d0357b52c4e5291e0151dd254903249e048105780c9e088070949c600411a50f5f4e28485a1280e85def13c844382e06005435e805c890849748dff7a6290014d850748004c42a3a051368897e525dd4521c7646c04da39b06b458e409e20170e37061f868e16e9ea14d340d5ed4b1394a47805477495240c9278120415e032782201c25271801057d3884a0384f210180146943d7f89c1722612169480e2177bd4b7a50e3a5d7851478442125d237fde98a40053426850748004c76a3a051368892f681dd4c4de76ceb044803a54c8385923819844b7455f2245530c0098a15e0b4af3f9a08ee76425e604c7e6d84a6d4da2354e3b5cc50623834000bc4e6ccb20015053426850d2200da2b02c0247a058312dc7d4c610165547720f20010775db,
  0x15601e4e0e28d64917e31a3e357de1e1722191da19a21816e1b24a2345e1d4501c0186c04c1b2386b4361216984108697ce172ad872942a021835f829284aa079120bcad2c5118847f8fc002302685158450e80793838a322b8fe92027395bf385ba690474d03568e6c4de1b00138389a08864709ce16e8e56fd340d5a411da39b13786da19a2201721816e1b24a1fa3e2345e1d4501c01a3017c6c04c1b23a339446b4361216984108697cd835fa172ad87294aa0782a020ad5f029285120bd11884ff2bc2c026354d4af4bc312b82f1380023026851143a01e4e0e21fe3f84d320d14a0e12f851497a1d63a50c0b90f78d080b547221052150b35c0009a14769304181587e518c9a06104260d7e61ca52a81e0a8082b57c0a4a14482f446212bd2f1fa1f3fddd2354e76ceb4c4de506230014d09a141d1588004c551143a23a051dd9463268184109835f987294aa0782a020ad5f029285120bd11884af4bc7e87cff774151d80e0123b9d8131f88d539db3ad313794188c005342685074562000404c551143a1b78bc5d89d528a5e0238194082c2454d405793a8282b01e895f039dc32ad7b0008c3a0fe2b9118842f4457b44ca12a81e0a0082bd800aca5619a08ce1d2b4b13fddd4c4de5062376ceb0014d09a141d1588004c551143a23a0507e87c161ed331f52e8c05f2b01e8d6522bd80619a08ce1d1fcae0c0092ad780b4af0bc4e0014d09a141d1588004c551da4c23a050ff774131ae1f1a5f31b5a00014d09a141d1588004c769308e8148c9866802738dc1385ba7a8534d0357b52c4e5291e0151dd254903249e048105780c9e088070949c600415f62651838525dd5fe0c4a83352e134b6074c834395d94bda068e6c4de1b8805c87e8f8c05f,
  0x168e5588647685bd3802738dc17a8537b52c4e5291e015395d31dd25484cb6ee7b490328e06049e048ee768dc9486491810576d84a0680680c9e6d5e50748c088074182d0949c4248760041060055f4e2054821280e13e541b51107c908585a84ded415e14282e43dec7685075e144b8345fe274c612435e805c890849715cf124d5a48dff7a6296ccb20014d85074562000404c76132612345265412dbd9e5b97f21c16d1c0c61b9a51f7e800861ba481a395431485db4754647d4068e6c865128805c1a10b87e8f8c05f8ce335683b88e1c576194e0354d654395c27b0537ad2b4dd288e6751d8156d04a1e5266dc7e49832048044960303c768085705005814e70648415cf124d5a48dff7a6296ccb20014d1d15880010612340581e13e540c51d5191f5012176e19449a36f86842ce209e1f868e16e8573c49356800535848d01e1e2384d8e44d6540384b3884f2117c104180157f89c172254894d812702401c2327a0215e05811260c925494760547992c1f25a3a7741587d07795b4129b78bd31379db3ac2125d237fd298214188db32c8005342685074562000404c551143a22f7a50e3a54a0e1d7851478452e0d133934004a026851da4c180522531057d8997f831460e12a0cd4b84d2d81c004a1805213393647686688805c8624a88d171b0131ad0d610421a5f361d802ba4b87e8f60e508c05f8d6498ce1d1fe3f38dc17a8537b52c4e5292354e7a6290014d09a1456154450e80787992d782a81e3fa482b52e1f0161ed338c05f8d6491fe3f0008c09a14561143a01e4e0e28c8ae92c060749206c8e8685b8485a8751485d110021407a181b64a0181d2481b23a1a16e1216a1d45217446199a06c04da091c6b458697ce207dd879480009a14,
  0x105074560788d1849505b8749386668078066804706c8e68dbe8485a3882785d8e385ba86d13425e64d0351a8136d84a6966d4e61c1b5176d675074958885c8e10b885086ccb20014d85148050784d8e48d21e610689502738dbe385ba688474d0356966d4e61c8885c395c2885087b05387e5a686681a5127ad2b4dd28862591d8151e5264983249603808578149b60657526544cda38d573764a7614a43fd5e0a0088a5f23adc52bd7d0aca24522f555af134e00447a340248053c5653933d361d521200da084973b5cc48dff4a608506237a6290015053426850d23682738dbe385ba688474d0356966d4e61c8885c88508686681a51286259395c27b05387e5a7ad2b4dd281d8151e5264983249603808578149b60657526548d5736157f2b01e2bd7a4082c3fd5e4ce102ad7b8a553510374402f24019405e4765ca50dc744dc423d4c3a22f084972354e3b5cc48dff4a608506237a6290014d09a141d15880010131544522f76d2096da39b220172234281f2421616a1343c6842e399649356a1f969374a0e5709ec14deb4ac76055e98a400536141d158041848d1481e218964415f4e25fc9b1280e0880713ce70949f00020131808149b0c51d5191f5001f2421616a1343c6842e1f96a39965374a076054573c400536141d158041848d148861a24807896c3b56e33576198c85f4e0358c68f4d61a001588d13687e5a0ed5d8655b8cd380d63217d3586a319421e1718210a2345d874386c04c6b44e1a16e1d24e214201e0186943c1b23a1216a17638151d80e01109798131f9b6129b59d41d255b32c80085158041848d148861368e6590d12f84531819460e12a0cd4b8a12d834004a1325218195c131a5151ad138785c8685b88e6d8766a69047,
  0x1054797753786e201721fa3e2345e3017c6c04e339446b43400534268508413014800e81da34451581a154615dd7747549e3b259340d41e92d394a400534268504c052003a114561544d879775c138a3f7a85307c967b52c8e9a01e0151d5274d0354de1b8805c87e8f88d178c05f1b0138ce511ad0d6104260d7e2a81e2bd2f1f8161ecac0b0090c4b74e619840595703b83e3056e2d1f5312354e7a6291a5f30bc4e834000014d09a1413014801da4c0e81da3445158618ac555a0109835f987294aa0782a020ad5f029285120bd11884af4bc7e058ff2bc7b2b02c024312de10165859460f8c07d4c63217d540ea318c9538b02f13a0d0000023026558e88d1145665c29dd868c28020eb7142b28800500264cd1596c090c4b70b4ac840591e81683e301f5315503a54e2c562541fd350bc4e834000014d09a142115613014801da4c0768d654705ea14ce29241f259ed4b1394a63a68078054754848005e338cc834e95a0ede98a55d8d18794800534268508413014801da4c0768d5589502c3fcaf405e40b0093a1dd0c4b78ee76840596d84a83c806d47d0422f4557d40d7a2b81e2b52e1f0161ed305483a2ad7e5562d608425683b61e52576341fd358d254616591e526565391d52149832200174960320d3d808578149b084972354e48dff0bc4e834006ccb20014d09a14211565204c052006022f5e9020b0ae078ff578ab5ee2954d100bc9006501791137108f530e83793094ddb2a1152882a020ad5fc292908d538ed731298214188c005342685148601859643147546485db68e6c8805c88d0a47d408e4950718e424870600505c7707c90042598585a8651284d0f1a25415cf124d5a395c27b0537ad2b7a62987e5a4dd281d8150014d85148,
  0x10d4758bda39b13786e201721fa3e2345e1d4523017c6c04e339446b43584109835f8aa078af4bc697cc7e058ad88587774ff2bc7b2b02c024312dd39866101655c0ee0f8c15b8b47d4c5548fde98a5599711596ce971d420dd458414188c8d5382f13a0d000005342685084559338d0768fc1e2ad7e2bd2f608421fa1d616518c85f8c63f2b62161ddd1ed305483a5665c4565b3a5c75083751610506232354e0014d09a14211564ce341d9548fc27395d938dc1385ba8ec967a8534d03507a4b7b52c4e5291e0151d62f68e6c4de1b8805c88d17875141b0131ad0d6104287e8f60e507a6294565b3a5c75083751610506231a5f30014d09a14211338d1581d95461a318fdb956d3a4e035208174d52720521000848d21e4d8758bcaf0b0093fa212bd2f0c4ae4402f1f81644d7c1f52e0bc4e0008c450e81e8ad884ae1f8160c0091f52e0b4af2b01e3fa212ad7b4402f44ca10a0082bd800aca50bc4e0008c099143a07a61ddd0e9558c1534c20e1647a05a112dc7f2b8300247d4b82d2bcac078fe884ab5ed100bd1328428020af6002b29586681599711596e3595077495240c927810e971e0415d420dd3181a03279db859458412a0cc2201d3295d2d83425271808be01394152084a0382125c8d539237fd298214188e0d0002f13800534268504e211565204c68230838595521d844b71fcae0c0090b4af3f82c40de08a05d89d52238192454d8c85f3a8288c650895f039dc3608424402f6157f44d7c405792b1a02354e834000bc4e0014d09a142104c05200769303a0768d114561866821d1fd2f8c85f2b81e8c6502ad7e60842615dd555a01a5f30014d09a142104c05200769303a0768d114561862b1a06e55b4e9380d48205d3549c8148474,
  0x11a8130a8081a50f0a4a78485a7605085def76dec00026851d66086c43e5e129b5795b79d9060b63a759057850a0b90f7b1da141d9885859448d53a35681b32c8005342685156431087588056a33974476966d685bd8885c380278861b38dbb4da2f000841d634688e487a59010111f40f1d9b412814015b77981921db32c8000481642654694ab5f9821095997187295152882a020e97282929c002302655a3461233766218847b2b0ac0782c024af4bc312b87e4c5546942f1380055a333a114231582a9a5078ad884af4bc7b4c07e875520e800231568cce8451582a9546962c5483a5603b55531576341fd350015656a35680314754647d4000056689208601e8e1404e95a7588205c81484740547992e355ccaf8fda3954e574d2132dbb9ee3818237252192441a0186d4441f24216168ff2bc1d231da35e137b42c025060b50a698312de3b9d90979a10165b612a0f201b51f410011052140f1d814014196944b389859657c1058195d338c077922033997f38c1720c4c680573c48d53893569237fd29821e98a42f13a0d001b32c800534268501213884559482dc131a5151ad138785c8685b88e6d8766a6904788647685bd3802738dc17a8537b52c4e529001e81b218391a21e64b790e83ad000b1155f5035e8002302676cfe2be3f09ce5764e3704e16e9a39b23b25a1d24dea14d340d6207dc1e92ded4b1394a478054754848005d37860834e95a0ed598b1520e9554c55d8d07f4d6348fce971d420dd1596d458414188de98a4005342685084558764ce30024312dc2d2b2101647a05a0f8c07d4c42f13a0d000001f9554c457816048053c49832200174952520d2200122212021de487663b258e409c1e920e3705ea14ded4b0e16e87805534,
  0x14c8342ad7e4be14608427585061651766218c85f2354e506230014d09914619da559308d230694415f4e26049c1280e09007134e608c9e000201397e80cda1057d389812704a0382401c4d3982327a02920768c1099517f89d318490d7a017225482dd576c0854e04f384131ecd23682125d237fc005414d09a142de4b395d368e55484cb6ee7b8e0608dc94864918ee76068066d84a07c906d5e50748c8585a4182d84ded415e14282e43dec76850766218d66e885161a8131b6611a50c60a5f8c66038dc17a8537b52c4e5291e0151d65d75e144b8344ce3015cf12354e24d5a7a6296ccb20014d09a142115643130420768c03a54e2c55531561f71fd35001564e2208d66e25a3a765a39b0e409c1e926207dce16e9598b1340d5520e937861554c55a6807f4d634885d8141db7b10e0b90b7b61216a1d452174448d538005342685156431d64e0e28c06d98621616518c85f0008c099568c1d98d2217663b259a39b0e409c1e926207dce16e9598b1340d5520e937861554c55a6807f4d63417e339458410a1d451874386c97d394a4e3705ea14ded4b1e98a631980005342685156431087587960a5f25a3a7641e928e409e199a0e16f5a091da39b2201722345e1d4506c97e1fa3d83941394a4e3705ea14ded4b1e98a400534268510c421d61e6319824b395d368e55484cb6ee7b8e0608dc94864918ee76068066d84a07c906d5e50748c8585a4182d84ded415e14282e43e5e15cf124d5a7a6296ccb20014d09a1443108758796086c97e768e9d66d84a614a46d5e50a0084182d0aca8415e1768e94282e43e5e1b5178885c8861b4da2f87e8f60e508c05f8ce5d8d5a056d3a20817205216ccb20014d09a14211564310875875974426150d61ca5,
  0x12788005e02920834882125d237fd298214188c4f384854e1576c15d865380d53586800534264311434d085221f4d8779f57a4082c2b81e3fd5e2ad7b8a5534402f24019405e444dc423d4c2354e3b5cc0014d450ac3a6740547949875485260c88005d2580c834f60215e013960526c4a0384d38d7e1057d899460e14b7a50e0b9818350b7a92c0cdd61412b819d988530696356815b860774a02125c8d539237fd298204f384854e1576c0005342643114619da34d488c1379c9a58c68f8d66e87a6f886614e5291e0151d65f1de4880cda5fe274c6120849748dff0748f1ad10454a261ca576ca80a8080a4aa13ce12153855db00014d09a1534e3a5267092ce574da3955bb9ee38182372501a0181f24e1c9bd2132c6d45e2217219980573c4935686b441394a4e3705ea14ded4b1e98a6219841d23c00536158e87987a6f764e492da39a61a16de98a4005363a1e6181b21c9bc5b86e78874936e84b078066e67a06c948d8608e4cb6f5fe000560723a8612132c608e4cb8dc94480310680647d5807c932501a871d925d5639027475f9385bd6824768e6c15cf124d5a4e52938dc17a8537b52c7a6290014d0723a1e6219845c88d17886471b013686681a5120006a4e0e287a1998112862301a0136966d1b5178885c8861b4da2f87e8f8c1a58d5a056d3a20817205212153855db00014d0981c1a914619da34e3a4c07597c2d41de54148b6d04a068066de7607c966ccb20001c4223b97655484cb6ee7b8e0608dc940680607c938705b86e6968a3015cf10014d070841d634879a48623a8c0608e4cb8dc94480310680647d5807c932501a871d925d56475f9392596804715cf124d5a0014d070841d634879a48e9a28c1a55665c3a5c75083751610,
  0x18d6914e61c8ce518885c6104287d1560d0c1a0131b5148705b86e6938dbe0849748dff7a6290014d1a9863481807a18518108e22068e7e22416015480e0152094b8a04a0398026c4f39e0415e0380d240c9274984d38078054d0092014f075484cf20480581578b95c0ed5b860774a02125d237fc00534d206146041584de7204c694546d4521e1721c16e219b21b9a5a29c0e5709ec14e23429eb4ad374a0760547949875485260c88005d2580c834f60215e0526d818a2013954a0e04a03a399d54779e19245492244d20db41290a0b81a01816951b77990f78c1f2350897c854e04f384131ec2125d237fde98a41d23c6b4410d7b9b32c80053426854d397ddb4814015cf124d5a0014d07a188e0e468a700b505785072190a0b8160150f7a4192294a0e1478452e0d13393415209812704a0382401c4d3982327a0292076054799f531378e99c87597d499c23b9742125d237fd298214188c1d23c6b4410d7b91528987295db2a02a020292a84f384854e1576c00053426854d34225f69631a3e359ba1e9be21985394a41d23d1528987295db2a02a020292a80053426855568e9301e67d4a478055380d4779f53586a1e172214222345e354d5379c86c04c7e2c63194069430ff5798210a2954d855fc90064ac9d08f5308d538ed73000534261a90c45186768d3421481d0e99c857804e58149b1280e134e35f8415f6265183852de94382e42dea6060d758504b03380d3d766154ae06208174c25f20521084974a60813ce1215380014d0981c1a90c45186768d38e9481d65f0b505785072190a0b8160150f7a4192294a0e1478452e0d131378e99d0ad4b87c0587b4c1520e933935558b47f4d415209812715a0ee349684a0382401d594e44d39823,
  0x14dd28495251d8158053c565391d521200ed1e68a52de94382e42de1054854102d8e67541de50849748dff4a60850623454a24267e34e5f61ca50a8080a4aa435ee1ad100748f0014d09a156d4ed2104e368180157f89c17224000801480d49a315e8a5533f8b1240192b27423d4c2354e3b5cc0014d4507e3a5e48ce3217d5a75e354d4af5e87e2c5020b231940ff5798210a2954d855fc90064ac9d1017908f530e83b48d538ed7314188c111f40053514618d26d50f200ed2c4ff5787f4ca2954d5620490064ce090ac9d08f530d14dce83b48205c819fd5b861360d60380e31a3d35869240ca1e9be21985394a5274988548c8d538ed731237fd4188d15289db2a23b974111f50e0b90b785040b507795099f8d397d872942a020292a86b4401d23d0d7b80053426855b51e68a0cd2b8192d835306958026d578b84d3820415d5c0ee357dcd0092014f1594e4cf4d82125d29820005342645186768d24e2208c202568819fc8905805520380548252e281280e6009b13ce78105780e0349032134e049d26340241e0151dd2b8053c33d361d5217a853201647b5c23927068e6c4de1b8827e8e6750447d51de7864916d04a4282e068066dde643de307c8d064870849748dff7a6296ccb20014d0706a43186349099f88905805520380548252e281280e6009b13ce781057134e080e0334024490328053c33d3649d26201641e10a4de72566328c05f8ce516104260d0c1a0138d6911b5178885c87e6b68047695fb392704814068e7e0849715cf148dff7a6290014d1a9863481807a18518108e2209f88905805520380548252e281280e6009b13ce7134e081057340248053c33d362016480e033902749032385ba49d264d0351e10a4de72566328c05f,
  0x1692308885c866608861b38dbb4d8352153b4e5b95703b87e8f566324d5b81d0158c1a51e67d8d53555e311f9318405956d3a1dd22551dc83c8020a93042924c61208497454a276ca88ee5d4267e34e5f61ca50a8080a4aa435ee1ad100748f04c7e6d84a6d4ed2067f834006ccb20014d09a155267d8615a9fd3696a31a3e357de1e9be21985394a47805477920854fa0415e014f1594e475485237fe3b97603a38131f9b6129b53b5099f81d23cd397ddb2a187295152882a020292a90d7b86b441b32c80053426854819fda58c6328d5355603b55e311f93156e2d84059551dc83c80042925753b21017084974c612834000014d09914619da3481252482202931d8143700e01000080d20494920010a4a328c1a55603b8d5355753b55e311f9312101720536840593382456e2d551dc83c803447a0400403c760528c4c6125228e52e741e5266049c49832090074960320d3d08c9e084972354e48dff834000014d0986a43114619da3490804a03a39e4518384ce4d4a6080014d0986a45186349086007852948a383b5753b5665c210178d53555e31205361f93156e2d8405933824551dc83c803447a0400403c76050053a5ca05c86760504182d75dea415e14282e43de90648a834000008c0990c451da349080488252e7437cce0904a698d11e8171dc1075c81a2a1e1715b8ce2345e3217e214206c04e3194069430ff5798210a2954e354d4af4bd855fc900647e790ac9d08f530e8379300d12f8450b79c8d538ed731298214188c00534261a914618d2420785213251de44a13696876055594e475484001e23487c81a290b1a50c87e5a608428d5356157f1f9e42b2743a0de4c0344be114ce4d518385268c6049c0900708c9e808578160449832,
  0x12501a0181f24e1c538e36ed360d5356e0814d8ce090d11e8102dda59b622171396e4799bd2132e1f456194486804c6d4398610a21a41859455b8ce3217e313b4573c4935686b4410d7ba3b9741d23c005358275a158d108520d23b5bd3802768047395d968e698685b0014d8ea18690e28714e7b1da1410e0b9d98550b79d302dd460e14b20000535d643108520d21e0102dc507661576dec4c0b74382e42de75183852c80044591e66f87e8f435ee8ee5d0748f0014d75a158d108520d28c4ed15e0581203369260c97f831254944f3912a0cc76055809352d81e014f075485320d0803242125d237fd29820152212f845460e00053548348780414a4c0b7010131f80f1d9b612814015b579417219060b5057850a0b90f7a419229b32c800431080414b201281da8e4d8354e5b95703b4d5b82053656e2d33824551dc3447a566321e66f87e8f0014d856348e8d28c4111665c8d5355603b55e311f93156e2d84059551dc83c80040c93a5c74c606508374a833516104b6074c9e4054885753b1e523518382101752e7420da55267d2067f04c7e6d84a6d4ed4267e34e5f76ca861ca5454a20a808435ee1ad100a4aa0748f850b7084972354e4a60850623834006ccb200150534260028e5703b87e8f566328c1a58d53555e311f93184059551dc83c8005c770400412cdf03c793382456d3a345371dd22454a276ca88ee5d4267e34e5f61ca50a8080a4aa435ee1ad100748f04c7e6d84a6d4ed5267d834006ccb20014d09a1520da56993381d0b7a92c0cdd61412b819d9885306948d53929820005342645186769085204a059568d2306966d692308885c866608861b38dbb4da2f1d0151e66f0748f1ad102153b4e6190014d8563a1da345761ea3a6d,
  0x16ccb2001e8425363944d8c670395bc68e6c4e0358805c4d52788d0a1d0151dced0014d8781e862384d878428ed4dd280014d8781e862381dced172219b223429a29c07948ce55908405de98a4005361e07a180423834936208807548905805520380548252e281280e6009b13ce70002006146132056966c8805c68a7088d0a395c21e5267b053498327ad2b4952548dff7a6290014d8781e862384d8773b44a6d5e56dc7e4182d048044148503c760528c808578053c202300454e395c2816047b053498327ad2b4dd28495251d8151d45934da55fe27520ed1e66f8ee5d0849748dff7a6290748f87dd91ad106ccb20014d609d68563442059754814d95b8b4ce09154770d11e8007a234878d24d8e40454e6f4e009da011ce574da3955bb9ee38182372501a0181f24d2132e1c53a19981a59b4e36ee22171360d621a41396e63217d5b8b63116554770108c13549c814842125c573c4935686b440d36957f89e3b9741d23c00536158d21e421491d459795b4129060b5b71f90521412a4814371b32c80008108524d2200108c21b4da2f8805c1d01588da51de4880cda2153813ce10849748dff1e66f0014d8563487a3a5f8d36961b4da2f8805c1d01588da51de4880e232153813ce1348ed0849748dff4a608435ee1e66f87dd91ad108ee5d0748f0014d609d685634421483b47705805040800648a5283851de44ce4d054826049c1280e09007134e608c9e000204a1d6431085204e80e23141d9855db7b1300d10e0b92f8450b79c007590c4c947790426165161d0e8c85f1b0138c68f1a515001821aa3487dd9054799bc758c21f456194486804da59b46d45c1d23c6b44000536158d23a2107688da56f4e009da011ce574da3955bb9ee3818237,
  0x14d94e8d5351f93156e2d551dc001e8688e41e0d287a320450a4f8849220415c76056014f075484808c2039702125d237fc00535d64210c1e0d252410326482153e1d815810571e6318053c565391d52120230520c980e5c045dc34e238ee5d4250a5553161e521fd358d059435ee1ad100748f0849748dff0014d4418275a15166064c0c94a833205394b607562314c9e41e0b751838084974a6088ee5d52c800564d045dc34e23555311fd350014d7581c4323542148325261e0b7498325268c496030849748dff0564d0014d7590c420d2042039704a6d5e56dc7e4182d048044148503c766ccb20010804015935f7886614e5290014d072358e9581e6319ba21985394a4780547792203368754848005c834e95a681576c0854e04f3842125d237fd298223b97400535d60710c8d50834e2389d4888d7e36800081287590c4204e80cda16e1b9a61d451a29c06c04ce570869455ec14e1e3b5eb4ac768c6399d54779e19245b41290a0b81a018d29f9b77990f78c1f235e98a5b32c8005341c1a90c619094282f44d7c455f22b01e8a15e2ad783f9622bd805627261a7e34e314d90a1dced8e6750447d51de7864916d04a4282e068066dde643de307c8d064874205987dd93b5cc0748f1ad10435ee6ccb20014d4418275a158d0590547949875485260c88005d2580c834f60215e013944a03a056944d20c16950854e04f384131ec2125d237fc1921c00535095187634e31384d241c4e038814f04b3960015e056944d8c4e409ce3704e16ea0380dea14d340d5240c9ed4b1394a527498784282125d237fde98a41921c111f4773b6399d5b4129b77981f235b32c8005361e426185193642936338242016434c7b04a54344e005c830447d6d04a6dde6,
  0x10044a6ccb2001b66d048121a92cc006a9a61104362cb00018c62043101772b4005e9781002b3ec7f000fc3e02b0a8f51f0003d8f20a82637475000de36826088c51d000318c20881b26c730009c2601b048651c400198620480f14c6e000541400f0344719400120440340b0ec620003c0e00b0242f138000c02c0240302c440000c0200337cce0904a698d11e8171dc004a108429484c8d2045b717e35a46318ca22171580ee2186d5b861367561f456194486804e339446b435845795d4ec8405c005351060a140786c8e0d2208800416759d5a75cff57a35948af60186108ed730005351060a148e0d2200106115e0bd135f1157c8ac07a28578ab5e0003b1102b8ff5789b134e0810573402480e038053c33d36490322001749d26215230849748dff0014d600d220879569261e0ed49832200174960320d3d808c9128f12153813ce10849748dff4a6080014d6081e1b1088e10a76132600d342e528d10b618426150d1a8131a512860ed87d4e4dd281d8151d5210014d6081e1b238204783b4426150d61e521a8138d28a1a515001821b0811e21f538831300e059a7001284210a761321384a3c49b134e3810575f841804e55f4e2000206020212cc9435846dd5b4e86a764694548205e1e9648148474054779220336a3588c854e04f384d22dc7992c43348e574da39557a1010a0b9bb9ed799390d78a381812132d060b637252192450522e3b9741a0182125c573c493569237fd29821e98a5772b4005358275a140786c43908070b742a1f766339446b4358475a354d4814d87e4c55b8b4ce09154770d11e8102dde98a4005358275a144223a4310b688e41e0d22dcc9520b7001d64310853478348102dd3b212595703b1d015566321dd288c05f,
  0x11c4bb6547330c3c02c3931000178a50c9c91d0496b5906c59b2d820300592e5947184d724712f46e6bc652ed8f378267154836d3f66d6f1ccc30f00b0e4c40005e2943221c731896b3d0be0845c044c1678613f000178722f1c91c4496c667678466751f1c0146b5991bd1b66d6f1ccc30f00b0e4c4000a56b8bd1b80f144e8154ba2d8200d80a2e5910d4bf000322e9af1941b2755f265185b83e1b8145b5971c51c000725a8bf188496c6676bcbf678460d00a6751f0dcba1c0141500f1bd1b6b590144e82f0212d8202fd9d2e5940019a0c8722e8c071c590fd738f17590d660f5e01456960ddf1a0b407c0400971910b161c031a9dd5a40718cfc0acf958c00590b227de31303d5a58359e3c2d01f5c83f5c6442c5875d64378852780517946b77c680100200c646204379e88636587756901c633f02b3e563001642c89f7cc4a15e01396051384a03a034f44d20c8205c16950854e04f384131ecd21288118a399d4111f5b4121b77981921d081310f7bc6d4441f2421616a15166132a5d72998328d1128026001298202125c005414d0007b3482404a54344e005c831304e8105780e034903249d261e0ed8053c33d360849748dff4a608064878e6756d0486dde60014d609d60786c4390920462859da1413295dd97ad492250c0b8160150b79c15209466958026c4a0384f39c00081287590e062051304e4dc82568d0090783b4cf4d880128116dcd342d8195d33859da141d97ad497a10c0b90b785040b639255072301c2dd29822151640053510609d60786c43908132703956468e6c4de1b8805c88e918d05f87d15865128c6321a0135603b8ce511ad0d56d3a6115e57560209677a6290014d441828501e1b238348102004a131c100400709be,
  0x103445364d4094d96cd741d0d76d4cb6b1d213dd1a0171905dc145e11a487521c4165992e85f3f8b362d638e9d5a15df5a8a00709f300a35b800591fd7e5ae2e8323a01f2c5872d583788525a03d7964559e3c79e885c83f7c874001642c998219705d0740f5678f16960d720fcb407d71910b161de2149e51ac04008031918810de7a218d961f21d17590c071a400590b266086784698f1660f5720fd6960d71910b407de21d4b161194115971f000590b2660865d1f21d0496b5906c59b2d820300592e5941ccc37184d0f00b7247466d6f0e4c42901d29d70670ad2a57758e3a0005e7e5ae2e83271059651c6134b8081c92b4b7641ac125b12c000179626b8ba0c9c4670ad651c6134b8081c92b4b7641ac125b12c1af1959d5c0bb63ca6074de098a51cdc5520db4fc861f196115992e8332dcc925d951d5e3131f3129dd5a45f3f8b362ca95dd638e9d5a1400591fd7e49f300496b4b26c4b0675702981d6bc652947f2ecb3714fa1701122d44184f92a57758e3a0005e7e432664ba08ccb6a4cd1c9600f00c00d5f2ec091b400588c80ccb706089524874fdc6134da099c9654df63c00229c42ecb3098df63cdb4fcba08086060b965089525c6135c92b4b76408b511c53e85c044613e40017999671ad2c83c57e35584bc668460d00a67e670dcc0001620c99c6c4b04819e118721c59b994bd664001799c725ad2b43d59e3c5a5a45c83f318225d6435c5b130d9f780513502577e8135db5364db7484f1200d745ab114d600164751dc32497525c613488061c91d0871cc8b511c53e85c044613e40017999294321fc4469e716ad477b854228187c66322543001f2219971f0527968779d897c0542d01f7be622c584000b27c9e2654751b9af194bc,
  0x11c5b0124bd1b9af9999c1199f8dd620f07330dad2f95f2ec3c02c321cd9b5bc39310a4075618e4a75d8a95d1f6155c2005f55b1bf5989e070a15a8a3595de144fc0addd19cf91840242dee151f39cdf198daa11196115c5521a751595509e190de791800179f86617521ce8111ab9cda7515f215086061f198c8950d961159951def42de7919740fd738f1660f569690c6088c367cd4094d76d4d936d719040319dd213c480348b50595461dc25dd16ac45359c564cc82dcb608032194b9645ae3a0bb301d5a15638e85f3f8b362c00591fd7e4c0028352f0371bd600f00c00d5f6a0091c0c808ccd3604803445364d4094d76d4cb6b0d96cdd213d741d1d1a0171905dc145e11a5992e8874fc332e0da0985003cdf63c553a85f3f8b362d638e9d5a15df5a8a00709f300a35b800591fd7e4bb300446ae7369d457c854218187c66322543658456654722d41655187bd0b714ed79e465d03f5ce3c5983d5a5a43182230d9f350251bd1e35db5364db668465c64100c677484f1200d67e673059b6763677097745ab114d66c0495803c320b76b4be57cbb0c8e817cfe2cd8b58e3a75685001647f5f96b8ba3a0527968778d877c0542c01f7ce642d586000b2799ee66547080b9650b7635c6134da099c9528df504002e9c422d410608b50487514de099a6110db635ab9ccb6081f2150b9651f198c8950dc613596115c93f1993e4002e9c47b9941851b098db634df504b60808a060b965089525c6135c93f060044875085d3dc00178ba71195460020146b01c66790526304378e866265600002799ef42c1b2655d2751a5a83e1c8145b5971c51c5bcf62f821180112f59c174fa0005e3006e714ed028352f0371bd600f00c00d5f6a0091c0c808ccd36048,
  0x10f15f8d5632f59a118360299d998352fdae5299f6b48a0608950d961159557d61568a55c9be005c35a0a207033525d3a04a15a85f3f9f93009f578b362c00591fd6608677d49155f58e1f75d95e0f0a6075638dca95c4007e0a45819f6b40b0f4c60e4c12a01d1b81429d701c51f1cd1d670463002166e652f5996b0492fd9d6c5927184d2e9417158d7254a0005e2908b6b99e5299b6c049300ed6b6651bd1e66846675830005e291ae679c5635676bcbf0d00a67e370dcbd5883c57d5f0005e7e032291606555f66db0124c03b5ad9946f4799a1199d60dc459c00291951799e6b967474c03b4720506f3043802c3d318a8074a75c07147c00178a47159d60c0b0f4c60e4c12a01d1b81429d701c51f1cd1d670463002166e652f5996b0492fd9d6c5927184d2e918724fc18011174f70005e29195679ae71167569f415436029f78e4352f0007e1d20c961569992f0216b0492fd9d6c5927184d2e918714ed3051d1c8146be661c51f1bcc1670460e00b67d710f4c62a01d29d767d8557d63866e35724fc18011174f70005e7e0a46555f57c456547565c7c78c4c7cc4a001642c9982189f57823335ad32da97504f5803c7468357e3858cbd32470020030346f001d20ddf556943220186584522d4165518715932d8202e5916b8496c5492ecea1500f6b4be144b817cfe001647f598218a00cd491d5e3131f31289e070a35a1c2005bf5c8a4074a75c0a93199c1183c02d9b478393046e3b5c446194115975259f99cc166c5f3f8b362c00591fd66086280ba6c549074a75c0a9318a55c99c1183c02dbe0059b47839305c35a06e3b4a2071c45049f1288a061f21f08950c5f3f8b362cc166d9f99c00591fd218a02e9b165d49674be085c6134c166dc9,
  0x10005e664a87dc7f125b166cc01b8005a8a56b1ae525477bd0b79c6c01802000b266404008711887330cbe0843c02cbd1b839310005a9ae300a51b99d2f8217184d3059b724716c0492f46e6be666704667e375883c1ccc36b4be57cbb0f00b0c87366d6f0e4c42901d5863929d762a5747d855708017d56c6fd662781c28d653f02b3e461008022856a01468779ff775d301c6663043626567b8547ce737c6636a844658457154869d45655422194917cfe7e4c0001647f598198557d5d67de84324d67484f1100d755b6124db360253559f3082231da45a03d59e3c35db25c83f746805c64117cfe7e4c05d5d321949001647f598775d3674be085c6134c166dc91c5b0124bd1b9af9999c1199f8dc7330d622ddad2f83c02c321cd9b5bc39310a4074a95d1c2005bf5989e070a75d8a15b5f6155f5758c925dd5a08a35ade01445f3f9f9301c552000591fd21dde771ff2b5af1959d8d8332dd600f1636a8cc08ccb6b1d213dd1a0d5f8e1c5520bb63cde098db4fc0017887750c87d5d6145dd905df525701d1e11a4b362d7574c00591fd66086525cc27d5e21ce8365b317cfe2cd8b7e4c0001647f5985d5d38e1f41555e6a4332f9f78e4352f1ac125606b5b199d9e74ca5755af730007e1983605e2189e7301c2856d28d687d855708017d5756fd72001f8278a575543220186584522d4a655670005e660866b99e291d3005bf5c9c35a0a4074a2070a75d8a15b4a95c5f61559e119f58e19b8d55e6a4332e05003c553a8ba6c59d998b9644352fc00179f8660d82189e6bdcc50c88061961148b50595461c564cb60800017998218b82e9b136444034d409449360d76d4cc08dd2568cb6a4c91c1600f00800d632f40d1bc36028007e0d80d15e0c9a9,
  0x10f1ad2f95f2ec321cd9b5bca4075618e4a75d8005a85e21ca87dc732f5620f0360295f8d4332e19a1185003d9d998352fc553a9ae528ba5059f6b48a061618e487514a5755f6155a6111f95b9ab9cca2071f21509f58def42cf80ade71b0fd18c06008051a0a15a88950df198c00179c47d1df65c0252a736a8447c85469d457c663219cc65845664712ccc07bd0b79c6c0180200c613e02b3f5652881c5ce422856a01468778517e68578682365b6750ad27d6c001647705e651c47d4ad0fd71911758f5e2149680f5e5621676080059172798b3300656b8492ecb36b4b222d446606b6c4b0676360ccb75803c58daa780513302377e8132dac21dd67484f3249757e3874683001647705e651c47d5d42b5852c869658450016465086785981acad6bc65676360ccb75803c58daa3302332dac7484f324977468357e38756827d055780517dd6d77d6a2801c28d653f02b774673e461008710146b27c7f2ecb3714fa1701122d44184f9660667e4c02cd8b17cfe001647f4662b5af1959d8d8332dd600f1636a8cc08ccb6b1d213dd1a0d5f8e1f4155f75b4c925ca0071d5a08a35ade0145dd74d75919e6149e51addf1a1e361cb007cb5618b362cbb2cdc53e85c044613e48b5109f1fd98199f93005f3f800591fd0146b2b5af1959d8d8332dd600f15f8e1636a9f4154cc08df7a10cb6b0c9359d213c44035d56d84936cd8094d567cc2088c7691680f5678f0d76c9720fdd1a0171905f9300bb2cdc53e85c044613e45f3f88b5119819800591fd5d1dd74cd6321d61100d755b6124db0005e21df5364f4155f55b1f71fca95d1c2005bf59800179f86649f1fc466766667e376b9495883c6b4be57cbb0c87f66d6f2901d5863929d765acf417011184f9,
  0x1074a75d8a95d1f6155c2005f55b1bf5989e070a1300cd6a9621c4a51b9af525c73ecc16616e0f96d3d45e1ad6b748f20a8f7769fe159fd199658f9fba25f91fca31b0008addc0c8716b0ca08dd213cc925dd1a0dd5a09f4155e0145f75b5df5a800591dc7e0cc284c0995ac1259a119b12c19d8d9600f15f8e1f4155f75b4a00709f599be005c35d19f5c4a8188005a8c07e0a20c9ae5887111595611991c4b007cb3301e71b00600973908051a003185de144f80ade15acfd594b5631fe159fd199658f9fba25973e05e1ac008addc28c6c135c5671c9654bc084ba194bf66800718c00c9af5244d7159c725952f0212e8652fd9a6b8620ccb7324977568558e3a2a57771cfb305985b83e5b4f51786b5add23c82a3ddda7f8567f4665963e7ee890022b771f91fd201c862678462f82166e652f5996b0496c4b0675702981d2946e0016a300a8588326b862165af194332dd638e9f8155f71ccbb63cde098db4fc861ad991fcc925dd5a08a35ade0145df525f52b5c53e9953dc5c044613fd6b748f20a8f7769fe159fd199658f9fba24008addc1786b005bf599c35d09e070a81cca15b4005a85e288877dc73070a15b49f1fdf6155f961c00591dc179f4289991fcc079c6c2c8710180200c613e02b3f5652881c27c7f7e5876604565d495ce422856a01468654f717011184ff7f8567f4665963e7ee890022b7705e77d492dcc925c322e9d5a15638e800591dc179997e587165af194332dcc925dd5a15638e9f8155f71ccbb63ca95d0de099c2004db4fdbf598861f09e071f3960a35958c10cfc0ad89190f9184025296b748f20a8f7769f52b5c53e9953dc5c044613fdfe159fd199fba25658f8a15a8008addc179df65d491199d9999f8ddae52562,
  0x11787f57e387d0550ccb77de84324d658daa7484f1100d3306e755b6124db360717e46c746807706b5add23c82a3ddda7f8567f4667ee895963e0022b188ea2e9411500f22818144b821d450c80a698440d4bc0dc6f6ae735803c030037c85457da802470714fa7bd0b320231701179e46334d87c6632254317cf85d03f1200d6586c5ce3c114d95983d350255a4723647435db532dac7484f7568558e3a184ff7f8567f4665963e7ee8900c675c641746807706b0022b7e46c165af194bb63cde098db4fc861d1c53e9953dd992e85c0445f2c8332dcc935844035756cc4936c613fd6b748f20a8f7769fe159fd199658f9fba25638e8008adf936474189af524c16616e0f9c73ed6d3d4a95dd638e8005a9f90c85f2c8656b8492ecb36b4b222d4466074714fa654f721cf417011184ff7f8567f4665963e7ee895d5b36c4b0676365803c57e380ccb7324d61100d124db58daa3306e746807706b0022b7d4d91787f614b21d196115658f971905dc1ac008ad742199466074730873a1995105f3e1740fc8a1c5961b1738f1660f5691c9658f89f5a571905dc1ac008adf836071094d76c8d567d720fcc2089758f4c7690005c0d85a47251d983a1ef42c86061e79188950c5f3e1740fd961b1738f0b36080319d71905dc1ac008adf8229671c42332dac324d67484f1100d755b6124db001d0330d91b9477bd0b6604579e46655845d03f2c01f5ce3c2cd822d58c7f8567f4665963e7ee8900c675c6417706b0022b659671b2666704667e376b86e66d6f5883c2901d5863929d762a5747d855708017d56c6fd662781c284c0334720300357cbb0246d0c87128c6c7e47f305985b83e5b4f51786b5add23c82a3ddda7f8567f4665963e7ee890022b7706b,
  0x11c8a467414135c9679c564cc0084b6080bf668b9644bb3a9ae1245403dad2f8512e0321adb199d638dc005a196718b02f0727e19f1d0ea2e8201500f2dd93144b87104d0c80a7259e2e5910d4bf300216b86e2fd1c1c0141bd1e66846001c62f0720d99c6786e129651c5751a9d3a11dd5a5f61549e755f55d4005a1962c1f829472909de145720fde1130d9684c6089718ecc368800771d25d1651c468010027785100c6a79e46786437756901c633f02b3e563001962c09f5d46a61998114b407d951d4b3621f3961e41498c10de31a98919000658b0798031a8496b6656c59b66846300216751f2fd1c000bc679ae1c46e61998114b407d951d4b3621f3961e41498c10de7919e31a989191740fc0200973908051a1de145e1130d9684c6089718ecc3689641280718cfc0addd5a4f958c9e071d3a10a15b5f6155f58e15e0f0a31ad611b0005a1962c0727e0325886b094d56d0d76c9d013d720fdd5a097590c0074970361e113045654756658678c4c7cc4a2d01f2cd825983d00168658b027d641286921d42780516504577641665865c03f2d01f5ce3c2cd825983d595a2308225d5b331da1361a957e3877e817d0557495a7de390d4bc00168658b07e0325846c2f0346a5600f15f8e1f4155f71b0d91aca55c9be005c35a0005a0727e032588a31ac141c51f1bcc1670460e00b66e350f4c667dad5783c2a01d5863929d76000727e162291f71b00b0e4c10f4c61b8142a01d1c51f29d76670467d85566e357d68367dad5783c7404f5855a74e8177851776415c03f5ce3c5983d595a230822755b65d5b331da17856b295726f80170d68001681c9f80c96228cd91ac4666e6567d716b0492a0626bd49305986c4b05b83e6763671cfb5b4f55803c,
  0x1a14a35b9f81b1600f15f8d59a1199f480c91c07206c0800d632f40d1bc360299d998352fc332e1ae1245003db1648553a8ba461c5671ad664bc02d9411599051699005f0a8008bd962c00b159fd62dfb3f4b207c5c044b5618613e5ffa2c5f0a8008bcb06641457d611b0a51c9f98e96206c332e05003c553a8ba6c487509941145f0a8b9651c60507302d69900008bd962c0bc6600b028352f0371bd600f00c00d5f6a0091c0c8129d5a14a35b9f81ac00658b01c9680c96206d8b7f0562c81f7ecfd2d5861701166045184f6655675b83e6bd9a5b5975ad5d294c42f8212601b0e00b67d203051d2751a0f4c37fe8b17c2a0022f658b02f07302c141cd1a2701b2f5962655d5a83e5bdd43d82a3cdd82c58a7e8567f4fe71cfb65cf85b4f55a6407fe8b0022f17c2a99db01c59e1b99d8d832028352f0371bd600f00c00d5f6a0091c0c8129d5a15638e8a35b9f805000659c62c1682f0720501f2cd822d5865983d660455963b655425c03f2184a5cc6d354745d46a00168658b0289d43204a08ccb6b0cd361d213c48035d16d04536400750c8354740344536449360d4094cc08cd76d4cb6b1d213dd1a01dc145df5a8a00709f1a9e190cd96cc00658b0289d4321751a84d7259e71593300212d8202fd9a2e5912ecea6b8491500f6b4be144b8001c62f1b00cc71905700fddc129731b4005a1962c0a2218d45d04a088c3688c7685640f4d8095678f0d76c8005a0d45cc6d5a9de144a0071e11a49f12999618b407cb3609660f5651b4005a1962c0a2218d45d1dc12825365a135db5318227487130da2000d45d1dc5946d1b4321ac0800d632f40d1bc361b99d0519f1d0a51c8005a196718b02f0727e01402c3d31839304a80746e050a75c07147c00,
  0x14fc86034332dddda00c96add013dd5a15638e8a35b85f0a8008bdd27e4225a9de144a0071e11a49f57999050b36159602cb106dffa2d65008008bca277086034517768077d6a7404f2801c7568528d6e7e1cc27c027844c74c0d00c6462043636587c87c21c44365a1318225c63b30da217c2a664146580b2c41b7fe8b0022f59402008051a00718dde144fc0addd5a4f958c00009e027c020f1638e9618d9f81559c119f55d59b478a46346e3b59f99cc166db0125af644b86c4bb3a85403dad2f8512e03202835128371bc0c00d5f6a0091c0c808ccd3604803445364d4095f7a10d76d4cb6b05f0a999050b106dffa2cd9684c6088c368887111718edc4114008bd6574c0d5d5f4154a4635f98e99f8dd620f1af2fd612f000179c57d95e0d44a028352f0371bd600f00c00d5f6a0091c0c81d0d4094d76d5d2128332e05003c553a9d5a15638e8ba505f8114d9684c6088c36888a06087111718ec8950d9602cb106dffa2c008bd6571045529de145f5a0ddda01d013de11305f0a8d9684c6088c3688031918810d8d961f21f087111718ed9602cb106dffa2dd5a15f8114008bd65711d2128596bc650ccb7325ab7404f74e8177851786435d03f5ce4577467790520090b78e867b8547ce732ed8f7568558e3a6a844378267e03e7154869d4536d3f17c2a7c66379d892d01f2cd856580b2c41b7fe8b0022f5c087110517844c77d4a74e8400c647d855620437d56c7756963658279cc7c87c21c3e17c2a664146580b2c41b7fe8b5c63b365a13182230da20022f595c47e045a19e2149ee151e5915f39cd720fdaa111753a1a75145f0a999051f198de7624b407cb36159602cb106dffa2c008bd707e0870f8567f4667ed8a59581001fe2c41b129d5,
  0x181e204e8d03c5021981218d033f9d72bd806184288690616518c85f8c6324d5b85603b2555b465f47ae2a538395340057560824010015004182200d21e21a8d15a0285b866778766a6e04b690476edfd68dfa0021a6f1a047c030c51f7e921565a211c96069a16f493550e009ce5709ec14de94a874054e36ec774a1a59b5360d622171396e49556deb8a80053c788d15a4d2204721e00a8d8b001002090045e8ac628bc010022c004596bc650ccb7324972ed8f77641378265c0447154836d3f218037568558e3a7e0015940217c2a0022f0051e668461b8ed67e673059b6c0496bd912e1b1711412ecea1500f6b4be144b80c80a676360d4bc0dc6f5803c0300357da8024703207435025365b35d03f5c6417700d2281817c2a66414225436580b2c41b7fe8b5ce3c5983d594025a64035db57481128d6e58e3a756857e0010022f218030fd71905756cddc144d8731e11a49f578870045f0a999050b36159602cb106dffa2d738f1660f56500969901dfa05d2044008bdf8004b80c80a1400f0dcbd154ea5883c2e9b157e352e5910d4bf668466b98d67dad67583586397114a7d855778517d683776417404f5c03f00c64755b65d5b362043295d5361cc636587846927d5e7c87c21c017e42217c2a664142cd856580b2c41b7fe8b5ce3c5983d594025a6400022f748118dd620f19e1195f2ed9b5bc321959d998a4075ae124a95d1b166dc2004c0085bf598bd6589e0716a1cca3594fc0acf9185618e4a75d8a15b5ad6400242df6154b6081ee46df52b4bf674b9650bb63ddd905c6134de099700f9c552195508db4fde7624b407cb36159602cb106dc93f0600445d3f5fa159fd19965009ffa2c5f0a8008bdf821c01165af194bb63cde099c5520db,
  0x14e8364fe228285881df64583046ccf109198e8604754687d158dc94864911a013068066ee7868e691ad13074928681b3bdcd465f44f61e538395340007c8d8e6756d0486dde6444a060ca38240100150424271b080348788a01b061ba051210444333d1a0c1177da061620b8893e0d93b41862048670713786dbd9e6201721c16e1f456194486804cad5fc6b4358410a23a458794a3406c593c89556cef735197d13d8794e0e54d002399d5b4121b7799112818328e09004005410909c6c200d21e2288681b0bd137c5155f626174ae07a2573cab4b4ec0a47a03cf1408003b9108a0ac19c1c0689355c975591c0c4e409d1f7e8e36f8e16e9a211d340d5a59b53987222172214586a04da19a06944a1816e1d9e5bc051bb061210444333d1a0c1177da061620b8893e0d93b418620486703e1fa3c7b4ce3017e338cd378615a028593c89556cef735197d13d8794e0e54d000111f6399d5b4121b7799112818328e09004005410909c6c200d21e22886a3406d12861401a01368e6c1ad168805c88c182581a24d5715cca470310f80c47dfd104d407c8d8e6756d0486dde6000944246c8693687842481bb061ba381094d0356966d4e61c0021a4d8401589788c189ea36181b812e3b464008e0426f1ba0527a8d8606e04b8ed196ecd41000c0fcca158106f5fe16cf0000588e042484115f4ae02d140bcfe0b1137c50177e261762573cec0a503414f1408003b9108a07a19c0f0a0e9710e752d120bc8c065157c89154c00239103aa29034161f52e1fcae2b01e0c0092ad780b4af0007a2b8ff02c151d52a1dcb67a0537b5c2390273855438cc82481a25d594803147c036866b878026f4d5474ee1080c15904104d10fccd5e040458305ee4c46df882858,
  0x1380228866c2555b496007ae2a538395340060ca300150424278a06c8012068c2a0d539871374a222170760561f53875484006086c881341e0810a8354e61c4dd288885c1d81587d4e1e52c7b0537a5c04d5ba380228866c68826395562581a24d574703147c25684231d521200214841110ccf4683045df68185882e224f8364ed061881219c1f8144e164f22555b465f44f61e7ae2a0648743de38e6756d0486dde66060d60ca38a40d3ac1d75ca64ce074b0334ae0950e24444a023d4f538395340082401001504252809c6c13020085c0380277a05338dbb7b52c4da5a1e28a8d6528785c61842885166150d1a8131a51288e6d861466904707c8d8e6756d0486dde656539001ea425821b0816811d391a2099c0380277a05338dbb7b52c4da5a1e28a8d6528785c61842885166150d1a8131a5128605b86c920700606c948d86088e6d8766a395bf8ed19690476edfd68dfa07c8d8e6756d0486dde656539001ea425821b042205a047c250181d2481b2521a16e361821d9e63b465bc051bb7f51e0c6199a11d7e41f236399d5b4121b77980042442481a108c1a24d5725d56470313902747dfa38dbe00094480e068c224f6023248205c4a038854e04f384d206c79081258014e0e54d0000054109600278a06c1302081080084578060280d3d488322081749d262152300124810801e42015e0180a034f5220c88205d274988548c7806c814e4d36c158875560ea3217d554c6359487f2b98610830025855fe314cd534c02d2b0ac0707a03cef735258014e0e54d001112818328c005410909e281b20419c1f0d1318552f839d8141400dddb72d457200050932758eb074024d5b88869056e338c85f8d652618426157f8c5332b01c1e80f1981218d06,
  0x11821a16d3b41a3725219244620481a018670701d23cad5fe141698410a1d45217445874386c07e29034eb076132a5d72998328d112808f53cef735197d13d879438901f236399d5b4121b77993381d2c0cd2b8254e0e54d0020900400541094a027084201e01b2053c8002510ccf4683045df68185882e224f8364ed061881219c1f8142612c8234c7b0500504a5405c2108c98465f4496004f61e064876060d8a40d3ac1d75ca64ce074b0334ae0950e24444a023d4f538395340082401001504252809c6c07c415fce35f49a1300e0800713ce70949f000226004a814262d4814e4d36c158875560ea3217d554c6359487f2b98610830025855fe314cd534c02d2b20407cac0707a03c66048634193a0d93f88a0a162077d9160c11b33c42096012757d26820085492244d20cef735197d13d878111f5b4121b77998328e29034eb075d72993381d2c0cd2b82543891112808f53d4e0e54d0020900400541094a0271b0170845c8851687e1a1a8134d0351a5124ddbb8605b3882786c92385c0070067a05306c947b52c4e5298d8601e02b8ed19204256edfd47831395bf4742688e6d8766a6904768c2a6842348411164f27ae2a538395340007c8d8e6756d0486dde660ca300150424278a06c8004209427385c038dbb7a0534d8357b52c4e5291e02b4d61a8785c885161a8131a5122042686146395562581a24d572555b7ae2a07c8d60ca388e6d6904768c2a68423484118e6756d0486dde6164f2538395340000150424278a06c80042474260c927811234920415c74056034f4774888205c854e0d206d258014e0e54d000005410909e281b200200780ac3249e0448d24810571d01580d3d1dd2220817215383481b2042a1e52c7b0537a5c04d5ba,
  0x14da5a1e28a8785c201d78869056e338c85f8d5352bd2f2555b7ae2a0014f04222481a03fa30349581fc4458a354d4af4bc7e374814e4111f4ff40c6204867408f03414e0e54d00000541b50993a8510a2a8d256443465bb9e23a1821a16e3725219244008e21c1081b0fc0c104d10fccd5e040458305ee4c46df80011810a0b0f8e25f0b51282681020205395603b5762e34db05583d1e01556e181dcb64d8351d52a4d61a7a0538785c7b5c24e5bc8866c39027385546884738cc82481a695fb25d594803147dfd6e84b6e677686688624a855ee525e84302e42c3c8c6506082b1fcae0c0090b4af3f82c44df1405df8985d895cf3b02940d053c5021981218d064e8364fe228285881df6474ee45830158106f4d546ccf16ccc08c98164f22555b3bdcd465f4496004f61e50e247ae2a07c8d43de30447d6d0486dde688d17824010014f42532600268586d8a0430ae1d8c85f5662c8d5a05483a555310007e8c15a5583d0a0e9728e770dd8141100bddb2a1152882a020292aa14168eb076137b5d77a8005093209a164490b0f1ca3a028760503ac1d75dea4282e4342a39dc376ca84401c0a8082b57f0a4a4610423bdcd50e2443de361d0e1981218d064e8364fe228285881df64583046ccf465f44f61e824010014f42532600261b62810d820ace25f0b5128268102034db0205391e01555a6e562491dcb61d52a8d1d94d61a7a0538785c7b5c24e5bc8866c39027385546884738cc82481a695fb25d594803147dfd6e84b6e677686688624a855ee525e808c982555b496007ae2a07c8d0447d6d0486dde688d176f4d5474ee1581016ccc164f21ad0d6104261d0e0014f425800986d10d824342a0c1177d91b33e06160424660b889bb9e13e0da3a,
  0x12ad7b4302e4402f42c3c2555b50e247ae2a07c8d43de30447d6d0486dde688d176f4d50014f42532600268586d4091410d1c4484f0b1015e4ff02cac0787b4c0af4bd520e87e875578b9556bd5c0ecd0091594e4cf4d8801340053c10601022a9481e55a8ccd2134e25f0b5128268102008c98496000014f041805207934880134e25f0b512826810202053934db056249559a008c984960007c8d0447d6d0486dde60014f4258009948850e24e07956a3510c1e2bc452ad7b4402f44c4c39dc9758e976ca8454a20a8082b57f0a4a46104260c4342ded8485a8548f0700606c3f4ee208185882c3e684234841110c2b164f223d4f465f407c8d43de38e6756d0486dde64ce076060d4b0334ae09538395340009c2161d0e8751488d178240100150425288586d8a02b0648d5449153624174ea0a2277c4e97100023a2839913131351f9318d05f5503a8c63254e2c00232559591283249e0448d24810571d01580d3d1dd22208171e529205394e0355625a4dc49804e51280e1348305a542153813ce104c7b348434d61a8785c885088d5731f8b16157f2b01e2bc458c6502ad7e1a50c4960043de36d0486dde63fd031881219d023c0d05383953400001504242688a28481a04ea144298310c578160480d3d498322081748d242068a1d0151e52c7b0537a5c03804638dbb1dd282555b496007ae2a0014f481a08d21f212004dc496fda411ce409da30880025120680e2380461115910c111f4ff40c6204867408f03414e0e54d00000541b509a22481a04ea14428aa8c07f34843725d63a4e60a1db3ace971112404eb535000b0903b1155f5035e8ff40c6204867408f03400053d0e09a284ea142a8af115bf690473902768c22385c07a05338dbb7b52c,
  0x122d040b50778a21a423217c159350910d59588ff2bc2c024312b8af4be354d40053cd2042301fc423810d151fb6904748044000d2041588c07f53da268044111a3089217f9bc12db99dda19a21816e1d24c1e019bb9ec1d256381449556d59588ff2bc2c024312b8af4be354d40053cd2042301fc423801a86852051bd9e5bb7f61c16d1e0c6199a11d7e5a0111a308921044593c89556d59588ff2bc2c024312b8af4be354d40053cd2042301fc423821a8e0515191c0c5a30891f7f521045ba05239255bd9e41c6381f2421c16e1616a1944a1343c593c89556d497a2157b80053c42381080510d8686913d0f8485a1a01385d8e1ad1307492525e8855ee0010d1b1080521b1366d69047888443fcaf0b0090c4ae0014f34810562301fd20689a01126d690478884468c2268423484118e6756d0486dde6164f22555b3fcaf0b0090c4ae0014f348e0041588c07f1090910c4d34db08c85f5583d8d44356e181e0151d52a4d8351dcb67a0534d61a7b5c24e5bc8785c390278866c385546884738cc82481a695fb25d594803147dfd1fd2f6e84b2b81e6e677686688c6502ad7e8624a6082a855ee525e84302e42dea7581d3a8283a5c42b57c4484f474ee159046f4d55e0401083e5ee4c8285881e2039d4b4e8d023019455f240de03c5d1245538a02b88d1723d4f2555b465f450e247ae2a07c8d43de30447d6d0486dde64ce076060d4b0334ae09538395340009c218240100150425288586d0a82c405793fcaf2b01e0b0092bd2f0c4ae1f83d55db03484d8c85f8d44356e181e0151d52a4d8351dcb67a0534d61a7b5c24e5bc8785c390278866c385546884738cc82481a695fb25d594803147dfd6e84b6e677686688c6508624a6082a855ee525e8,
  0x143def07c90002384310885c441594b200159350d1510910c261104333d1a0c1177da061620b8893e0d93b4186204867148ef735197d13d8784d380d0090cf205574c8e1145398655c0ed59588754848075cff2bc2c024312b8af4bd5b8ce3217e354d5eb8aa090040053cd2042301fe2810c1e2b5792ad7b4002c4400f40d052bd2f1ecac3fcaf0b0090c4ae000ee1fe2819c52054794b0774a1ec14d360d5e9701356e8007a8744e0e11460d600414b0335f4e24a6051280e4b8345fe274c61213c844ce165218e060057685e8585a05c86854611b5148705b4182d8649184c8e4148b07495068528e05186c440564d43454424434ae09616518c85f565623fcaf0b0090c4ae2bd2f8d535134e03402433c8155d320014f348108c07f098423804410983431872946804c2a0206b440292a800610261b215185ef4382e8585a42cd7000264321276a141785c87e6b88d17680441b05968e694ae0961651886908c85f565623fcaf0b0090c4ae2bd2f8d535134e03402433c8155d320564d0014f348108c07f099084321b1120d600414b0335f4e24a6051280e4b83413c844ce1606005768d75fe274c61205c894282e5218e43def8585a854aa0a0080aca56184284d0f60d0c1a0131ad13074920012a6104c1b1084301409a1b164416060d5f4e24b0331280e4a60513c844b834060055fe274c61205c895203851de44ce16768507645675ca64ae090014f1310c0514a8a027158e21280e5f04113c846060d060054b0335fe2705c894a605520384b83451de44ce1051037505c6398554c6153a5ca23d4f4ae0950e24444a075ca60014f1310c0514a8a02776456715140bcea0a1131300023a28440e839855111a19ae1e1722345c6c135a39a61a1481b,
  0x186512380271a01338dc168e6c1ad167a8538805c7a52a88e1c395bc1d0154e0351e5234d50787e5a210171dd254de1820d3a49032569d748e022053c25d5c49e017b62b07c8d8e6751b50e565622bd808d6520447d6d0486dde6000fe5450961cd2804640c51d5191f562194492176c940686804c93551a39b06b458e009e20170e370623870e5591ea14d380d5e94a93541c7405477495240c92380a0015e054f87948e1f9688405d37860834e95a75c814d8ce09203398d13809757127805ed8ac1f236399d46d43959588af60235948111f5b4121b7798003f951425873484d18d4b2301939855000e8442282408e18a054b8344a01f4ce10545505103724019505c62354b398558a46250e2423d4f3a5ca4c615444a000109519d6764271b18753c1f4e95a75c8205c854f8814da0415cce09203398d1382012744c0382001c4f390252704b208d31ed8010414014129517f89c172257d82cff5e1480e1280ccaa0794b84d2d81cad5f132075120bcea035157c81921c111f5b4121b7798af60235948232608f53d2b8254389000425467591061d4f8a4620384f3904b20980104140157f89c17225480e14779d0a0b90f78c1921d081517d82d280cd0d7ad4b84d2d81dd814132076132a5d7298260206d4382b29429285db72e3993986109120bcea035bd35578101835f9115ec420f97b930aa07a0a160ad5e607881000b13a341157c903780f17462810c4d38185944d0090ff2be3217ccf2042c026354d5574c8af4bc312b88f53d197d12b82543892090040053cd2042301fc4344a1816e1b9e21d24dba12c1e019b99e81b252361806804e3b9746b4401d23e1416a17110006f2381b21243108150948d860068068ee5d0748c4182d415e14282e,
  0x138c674d5077b62b07c901b511001513481020076479a085d851a98e52630074950849d8e146800574703180e03485db4903268e6c24d5448d248805c380271d01588e1c395bc8153e1e5234e035210174de1820d3a4d50707c900564d0012634810200763891e85e188790856c690bd157c9135f228188ac07a25778ab5e0fe75caf60186109859463217e35a46318ca22171580ee2186d5b861360d5396f0e409e1f9ace16f55d580e319d3541ded8ad112818328c00544d2040801d8276846884948309300d1338592f2d1da141d9728e752ce81888c0648f54a26174915414589511281d729800544d2040801d82789228188151d52a1e5297a0534e0357adc14ddbb001ec1d93438c67a46221723417e21192318c9580ed5b18e1f4561944800545092015c1d9348c8691983147d58485db2501a24d543802738dc17a8537a52a1d015395bc1e529475464e03568e6c4de1b25d5c7b62b07c8d8e6756d0486dde600151424764d218884640c51f5612176c9406893550e009ce37051d519ea14da39b1e94aa201707405623870e56f07948d380d48405d37860834e897571ed8ac1f236399d5b4121b779a1944a1f4540054509200764d06956c6301c232782126a0215d7c1060539d813904e03a011904d18c4b208d31ec14014129517f89c17225480e14b84d32138252641921c00758fe4c1514254661c4e3897c1044a039811944d20c169504f384131ecd21397f8312a0cd298152e0d12d8281921c00758fe4c151425874c84e15e0327a051382201c212697c10581196011904d18c252641921d0f78d7f8312a0cd2d82800758fe5450961d324a0d2138050548205c891280e5225713ce4000184c928131811955847831485db2501a4754624d54,
  0x11f5b4121b7798915400042551348801da14611831c6338c85f569d78d5738c6503fdde608428905d614a48a5f22bd7d0a008450eb0aca889d523a54c768e92381975dc92354b398c709ca98485a85d1161d0e43de30447d6d0486dde62455000109544d2200768506d1c06e6866b68e698785c8685b88d17875141b0131a46b884648e675864916d048068066dde607c8d4206d435ee1ad100748f4d50700151348102007647a151bc6b618428d691616518885c8c86687d1560d0c57560884644d507864910680607c8d4206d435ee0748f001513481020076854691ac31485fb47546690470011e07a188e1a06886e0c92580d234920215c74056054f87948c8405c834dcd0090cf1e04f2120127418014208c017225481b14b200159352780400544d2040801d90c4206d845460e12e30800544d2040801d94a5206c845460e12e309498c0212760015e0380d240c92349074056054f87948d4b2008405d0918c834e95a75cff1886804c26020af6006d4382b295278053541c292a86b4410d7b800544d2040801da158d1871ac2f455f244d7c8a0622b01e895de2ad78444a00015134810200762b8273fc620bd157c9135f228188ac07a25778ab5e0fe1ae35948af60186109851a9112818328da11a000544d2040801d91e09e171a86942466865121a1088805c88e1c4e03587e5a8ce334de18569d75656249e015756038c674d5077b62b00151348102007647a17610ae8d0fe1ad3720817340242153e33c7981057038048049d04c7e082306d84880e035218e6d67549032074928e14648d248685b470311d0158766a485fb1e529690474e24768e6c8805c88e918d05f8c6325603b56c690564d4246687d15865121a0138ce511ad0d49e0157560,
  0x13bd1e321b99dda19a2181e51d55c92068955545b3cc975711b7d4005441c8ea1c38c7c182379ea39939b812d78101bd3557b348421cc3f328561d5bb9e21a16c5b3cd1b7d4005441c8ea1c472181e43147cef484cb160100005a0723a472181587593a3815178101bd3557b348004210c8486c10c74162077da0b0f9160c1193384003209004004683e108730d5396e5356e15b8ce3217e1f7663594986109855fe314ccac0707a03c6604863400ec0a4ef7422617625546290348c0658328d112808f53026020e80a02b2a0e7719da141400dceb075d98554383d301bd3384d4a0e1491c1d77a94779d0a0b90f78c1921c91540f17392d82945895374a07948c4d3997d2682001c2327a0215e054f88405c8348a01809220c9254952780425264292a86b4410d7b800544801de15424710384f3904b20980104140157f89c17224001317c061491c0334ae0c4a6055f8414b834606284ce130012c5f13052c6f6fda411ce409da19ace15521e172211909206a2345e19245a37e8955606c04c1a0191e1bc691ac6b4401d23e1418ce319d3541c1f234111f5b4121b779897571ed8ac0042551348801d86375cff1c8af6018610a35a458594622172211915b18e3219a1f45619449834306804c6b1c46d1c15d5813541c111f5b4121b77980042551348801da1418e1c8885c4e03587e5a4de18569d7565623fc728d6522bd806184260c71885166150d4d5070447d6d0486dde600109544d2200768506b1c45d89d528a5f2238194502f445c32354b44d7c398c72b01e09c62895de2ad780447d24550001b5544d220076850ae3fc728ce3217d5a75e355ccff77a24176297c8af5f5143ae27548e9531da3a48e065d77248d52ce631e319402728d0f78c11,
  0x196d420dd41718e60a0eb714e9531140bc8e065117c08d5462417627740ee0a4ed4006204a2978067415020b1135f1015e4ff2bcac0782c024af4bc312b87e0f5578b891540f17392d829458940054548098148c0aa5695d2cc7c074928ec968685b07a4a86668680c825d5c8751447cb0001518506d38c967e5a091d1c1e4e31f01d24a3b25a1a16c1e92a1d45000546141b538886182c8968e86007a4a8de7a866778e64e6e04b5e0406f4d55ecd2108730fcca158106edfd164ef16cf346df5001518506d47cb0048634006703cec0a47b4b4ef740aa07a26174af5f625545140be290348c065137108f530e80a0e7719400dd4383d3025d33858eb72dda140ad5fdd72991128184108267cd8343091540f1739458940061951521d8852001306926c5780c9e8149b088070849a5f06f528386065751e114a6054b834094994b60a0015152200131324c09725e27548271a08e064e971da02b48d52dda141420dce319ce62d1d7851418393541d2e3091e1a811770d32b1554c47f4d4915409757145895ed8ad497a1d97ac008d5511d90d20068119217ece1551a411c92069a37e89556000259a03891f2b53a569a02081755db021538000808d4d32b05a85c6a84ca90989789d52238193a5c72354b7685050837398b475e145060e4b8c2045dc2455051625525e8765eb855ee555311fd35001511d90d20235478d21a9de3f9738905d614a48a5f22bd7d0a008450eb0aca80023576ce88982625d3a569a08d22f2081755db021538205210021e4d87534c7f11da17e5a39a51c1e61a16e19981a56fd396f21f868e409d342d8e31f21d24c1e01a3b9746b4401d23ce1701e814deb4aded8ac004201a544778547e1cc433543f329bc12c56041bb7f459,
  0x183d3368d420dd41718e60a0eb714e9531140bc8e065117c08d544915414589400545d84b912894bd1acff02caf601867cc27281100bd157c8001a6141e9128a4bc0dd4383d41719300d0e60a133858eb72dda141d729826020e97102928400511d80a92e44cbb17625546290348c0648f530e80a0e7719400dd4383d3025d33858eb72dda141d729911280261a6271fcff02c7b4ce3017e35948af6018626c91540f173945895497a1d97ac2b2ae1616a157ba1343c00546321a6004344c26c974c60f4ce5b50837505c6398694502f23819445f0235518905d8a46b44ca10a008245505162589c7f3fc0b2bd803c5ce00151801480a84c61c7a098690486741463401020b0ec0a50177cef740003c0fe89c7f078ab5ecad5e5100bd000b1157c903780002b8fe44a291ac2c4057940de02b01e8a05d2ad7b895514402f231dd455c53a82889d523a54c3fc0b2bd80001871e826448e623c691a55a6e51f2b6351a216169a16f50c1b6151ace009c11428e319d09198d31fde94a93549c81484740549757127805ed8ac794a4e56f15d8653786da39b233a4220172238721343e19448005461e4e4691d86617e33a423594a20171867ce1f4546804c6b2e2238706d259380d4e22d9374a1ed8ad3585e318c80054614564261dcba3283e1cc5604043354593bdbc00d1e321a19ae1e1722145a1b44c5b3cc975711b7d400544e38886b2e1de8905d3f9d789d528a5f22bd7d0447734ce123819450eb059a71380e2354b76a536065712ce5398b44a605800974b8342455051625525e8765eb855ee09ca942ded3a5c74c60f0015143613422345688050c4c4c8b7580814f0d33860025c4e0384d20c111dc4b388160157c1bc192294a0e1478452e0d13183d33,
  0x18651284d0f60d0c1a0138ce901ad168805c88e1c57619395bc25d5c49e01516257b62b001511b21e4e4657bd0e0ba161690b786151f90430c005446c84a181dd1c431081f8385247052c6f5f49a0809e51de74282e134c443de306487094994b60a0015120a0043130424c715e0327a056942201c00092000604c518202788b0687e410c3001511b212860774710c855081f88b0687e410c3425e34382e42dea8505a7585085cab76ca80a8c620d2280602488324952549e01001511b23260a12860774710c8a1d8318c68905d44cbb89cc03c5ce516254bc65001511b23260a12860828011c432287602a3185780c9e815a5088070849a5f04160465134c406487420c3415e14282e4ce1643dec5fe0c768504a83375e1451e114a605094994b60a001511b212860828011c431d84bc6515e0327a056942201c212697c105811944d3101921d0830d057850a0b90f7b17f831da1413368d2a0cceb715d7851478454183929815140bd2e2f4252652d829117c0005446c84a1820a004710c76225448c61ec12950d23041720c0020a004244d3107515cca8ee5d0f8730748c10c744182d16cf346df5001511b2128611c43104420c305c854f8814da0415cce09203398d13800020a003484d304a04401c098082b57f0a4a46104261cbf1981218d033f87f3bdd0000f08c9828a02a89cc04ce3017c7a02e35948af600008c8ff61cbf280267cd1003d8760066048ae02c6340cfe1fcef74226176252f6292f1132ed2f845460e14b22818014152147b4c1040b5520e909951558b5576c0131ed5a0ecd2091594e4cf4d88005c854fa0415e03398d13801720c4c26c2b2ae1616a157b9d97ad497a107788f1739458961343c005455c8c86920a00434be0d131,
  0x1121b77981921d0f78c005446c87a004244c448cd819301392a0cdd785147845298152e2f6241f8ff199571c8af60186109832e5859455b8cc7d4d0f17392d828111f507795b4121b7798005453880109131487621444a331c9284d8351d8724d617205395603b3f9615762e34db01fd32001514e1b58507c568ae55c722e4d36c0772e8814e556325580ee252f55d2cd7d8992f8441587d460e1db8594b84d3225d318192a0cd2933631940ab5f82728cf17392d82800546001301041948762144495a60cb92e4772e8814e5580ed5d8b8d36c156326252f57d82d2f814f17382728e319400054410521d885112569834a4cd198fe1f8af4bc7e0f4003c11256a3089156324663f87e55d322bd2f1f8c556e338c85f8d6918885c88516854aa1a8138583c0a0088c6501a50c09ca3608c3894bd44dc423d4c0aca83a02839dc64be05768503ac1d500374a0337661550e0f4ae064c06f4ce1352838524705f49a0809e75dea51de7094993c5ce4b60a516254e465001511b21e800181301042cc5314772e8814e4d36c158875560f5554c55b8cc0054410398268c217852331f8c51762730229035112802602029291841098731a3330cf173800545380417c520ea0a88e44a24608c31f8ff2fcaf600003c1128923261cc64a1360d4762e53585c814e5580ed5d8b8d36c156198fe1f8af60186109859455b8ccf173800545380417c52112891828ccc3176291ae271fc003c112890ae3f87e0f47f2ba314cc300247a02c2d2bc00568ae558ff1986b3fcbf2bd8061842614a40a00809ca04402f44cbb0aca8455f2768508a0c64bc6575dea766154282e4c0c743de34207e434be475572481a2555538827385c0806027a053488327ad2b4952520d221d866,
  0x14bd580ecae0795d2ce31940ab5f95b8cd8210a322bd854346a04c6943c2729a12169d6142172addb2a02a2ecad5f11202d870252f1a415215040b6157b9d97ad497a107789458953919509138005446c87a002090d02c7e3fc0b2bd7d1ed334502f8c05f444a08d634099f3570be1a0131acaf8ccae894bd3c5ce855ee61c094bc69054854102d41de24244e765eb525e84e465001511b21e800824351202c5f8d6918c6508885c60842885166150d0021e61a321acaf30811771554c4772e8814e4d36c07f4c9580ed563255d2ce31940ab5f82728d82109859455b8ccf17380054548850144b98644a248ccae4a1360d4763093585c814e5580ec11771554c55d8b8d36c07f2b956198300255b8cc2d2be32318fe1fa252f5132ecaf6002b294f1739458940054538521d84b9870248313097058054ce130648a4c606528384a83351e114a6054b60a00151801480512f1a5782a81e3f84e2bd806184260c9b616518c8692b57c448cd855ee765eb4302e42cc50447d6d048134c46dde643de306487001511b21e800824244e18c772e8814e4d36c158875560f5554c47f4bcae07a31940ab5f82728d5b8cc0054509850ac8cd8326e064c04e4a83375e1451e114a6054b8bb0aca54b60a5162500151425d844cfe61c4e819301392a0cd4784529815d72992e2ec261a4ff2fc2b29586109839407b4ce3017e35a462217221459854346a04c6926d2d82945895497a1d97ad0c0b90b314111f5b4121b77981921d0f78d12334005446c87a004244c8c869819301392a0cd4784529815d72992e2f4261a624318ff2fc2b29586109839407b4ce3017e35a462217221459854346a04c6926e331c8f17392d82939195497a1d97ae157b90c0b90b314111f5b4,
  0x105c834202d1300e4148512c82050cd13ce78105780d3d56d3a345371dd222080b855ee765eb525e841de24304e4e465001511b21e8000b17627302297c9140be252f5132ec2b2a233945da14184109d72998328d11280262cd870252f1a4f173945894005446c4e200521d88507656814334bd890c944d7c2b01e55d322bd2f1f931550c55603b574b38c6502ad7e608426150d1a8131a5f33c5ce001511b148762141d95a0512e618262cddc040c234db05583a2053954e2c00151520764b959550c51d509138001b21e546004304e6c0d22e9580ed554c55d8b87f4c9562f95b8ce32315db7b215441854350e0b86a04d0b7b46943c272a6121d4008786c5450c420752e811770005450c4202685154564d22e8bd8907e4be14764a744ca175a5e0a00860e503fcbf2bd800aca58c05f618af3c5ce855108d6918885c88516001511b21e0986b43e323146d1dcba20539001514310809a1434810564ba7c224325100bd135f0ac078af4bc7e0f631940ab5f98210987295152882a020292f8f17380054426611da569562f87e3fc662bd806184260e508c0c9894bd4be1475850764a744ca13c5ce00151611da569560a4be4d8ce0908018cd31ec129501720c4c314111f4d14dc77489b41210a0b882139b77990f78c1921c005446c87a0043109138448585a8e4958548f070750006c8790c5461242075151bd9e6399ee1c16dba9561b9a5a211da59b6221722191ce3321a17e52132d1c1d63b97497571391951f3bc58040573285b3ce194486804c6b2b9b934c3e1cc431d11b7d4005446c8790c849080707516e1d9e619245bc12c1a019bb9ec1d256381101f2421616a1b44e154400043212421b81acae30811770d36c1560f5554c4772e8814e47f,
  0x14f1394a478054754863217e358d15c0ed594e48019631a3e1e024005446c56876431091ca154c0344ce13760cd4bc69528385248905805855101a8131a515878098053c4e5291e0151d521001511b15a1d8810614605073326252f5132edd98552f1a53025d3384e013394a0e0151d82b2ad492244d20c0e0121616816950111f6137b54779d576c0131edb41210a0b8d218db77990f78d08194f17394589631a3e154406a04c694561e024005446c5687643080195dc0406d5553134db01fd32558be76dec4382e42ded09ca98480b46df56150d1a8131a51587809001511b15a1d90c20108194d30f8736e0ae10c740011a1b06b431088480b79506139b412014339b7799081d50d0255b2f077495240c923808814f20002d3919527804005446c878090547549c7948d340d48405d37860834e8004e0801d95b2f1f2450eb8a05d09c62895de3f9d72bcb3616518c85f8c6325603b5756034ce10447789d52138f105805238194ce130648a3a5c72354b768505283850837398b475e1451e115060e4a6054b809245505162512ce5525e8765eb8d4681dd254903248e0249e012053c42de14102d424ce0544e8000b41de2001511b21e4355a024a360842098eb61d804557d001db3a1842bcb317627302292f2252f47b4cd132ee3017c6804c2b2a2339446b435da14184109d72998328c262cd87024f17394589539195497a1d97ae157ba351a077495240c92380927804814f0151390778a0002c005446c8790d5692e0240e1348313ce105805348630648712ce52053c1dd254903248e0249e010015180414424ce010111f4131edb4120d218db7799080b5052140f1d8814f077495240c9238092780400546014181513936338242006334c7b04a54,
  0x14561e024005446c1dc0b20c4c038169504f384131ecd218c810104b3897c1bd318194a0e12a0cd47845298152e1d5571cd08189d97ad497a10c02d2d828005446c568760107b3482404804344e003c7613097050658053c33c810447d6d0486dde64c6064a8334a6054b60a4ce135283851e114b87555c7342062765eb525e84300b001511b15a1d881011395603b200635762e34db00015156876425571cdf2450eb8a05d09c62895de3f96189d522bcb3238193a5c72354b7685050837398b475e145060e4b8c5045dc5603b555315762e34db01fd32558bc12ce5800731f5348c85f8d46820465054854102d24550516258c68f6150d1a8131a5158780941de2525e8765eb4300b001511b15a1d908189d734ce104477138f1058054ce130648a5283851e114a6054b8753fc662bd2f1f83d8c68f87809525e8765eb0548542de14102d41de2001511b15a4350820234129562f04260d7e61ca52a81e0a8bb2b57c44872516256150d1a8131a5152bd2f1f83d8c68f87809001511b15a761564b875109835f987294aa0782a2ecad5f1121c9574c8af4bc7e4c554315580ed5d8652f1a5383354589631a3d85436154406a04c694561e025497a1d97ad0c02c005446c56876052001ccbd890c93c5ce001518c15a7612e559121c9294e0cd1e0158053c1d521855101a8131a51587809525e8765eb4300b001511b15a1d814204657b10e0b9da2f90b7b4272a61202d091c9578b95c0ed594e4801951b7d5854346a04c694561e024005446c568764300b2ed2f815121c9280cdd9855498492b8193031c834dc4d380d0090d31ec120100f1d8141cc2b2ae16168111f6137b54779db41210a0b9b77990f78c1921d2d82945896154406a04c69454cf4da01,
  0x10aca839dc64be0576850500374a0337661550e0f4ae063c5ce4b60a51625001518c828759311945d89cc08a40d23d4c60ca3444a0894bd3a0280980844cbb3adcb0aca839dc64be0576850500374a03375dea7661550e0f4ae064282e4c0c743de34225d8e87c80602435ee0a4aa0748f488328509649525388271d815385ba1d5273c5ce49e014b60a51625875141b00420d3a8ce331e463395bc4e0580015156d35160c323d4c60ca3894bd3a0280980844cbb3adcb0aca839dc65f60b4be0576850500374a03375dea766155261250e0f4ae064282e0447d4c0c743de36d048806024225d6de76435ee0a4aa0748f488328e8628500b495251acaf1d81587e1a1d5274d03549e014b60a5162561d0e1b00420d3a4de188ce331e4630015156d38160588240100206828011f41030c8f5318328e252f4e80a026021132eceb72c2b2a0e77197d82d2f815da141400dd280cdd77a9d9855498494383d2b8190a0b93031d0f78db412108975b79da3a1890d7b8292a81d23e1402c6b2be1f86a014f1340d48005d394a48548d2d82945895874386c010834e937862338cc005455b1e4637e51c1e5a091e19980e31f21d452201722345c6c0101d23e1402c00545388786a8e862982182c8e325a201722345c6c01000545388786a8500b020292902b2a184109da14183940272a5d78523017e121692e30a351a2157b9d97ad49370212750c1b4159360015c117710918e0380e054f8d34e1240c88405d2349081485278058743a174446c010834e9558b6338cc005455b1d875025dc0406d4246334cac43468205211d0151e5298d05f4e0358ce335562d4de18568041dc0b8c68f4d61a87809001511b004872222e1380d4e22d9374a1ed8ad358686a04c69,
  0x11ad108ee5d0748f8506842463001514d2348786920c4c2dc16014814f01922a001a54a0e1420dc152154784541839040b52e1c9497a107789d929d135f10c0b828020ac079338590f7b02b2a0af4bdda2f87e0f5571b1859463217e31940ab5f9821a2351a90b7b4272a61216945896174446c0115b0250918c00545348506820c4c2dc16015420dd3384c19229418394a1b12e315497a0159350c2e8814e41177158875554c4d36c07f4c9458955b024771610918c272a61216a174446c0123217e31941821a2351a80054534851571b0ba4346a2053934db05603b55531559a0576341fd3556c091dc584246347cb009ca98485a85d111b004001514d2148d46a02d396e61f7655b0246b43584109874386c010005461460a341a00b4e5b987dd91ad0d6104260c68134648548f0700606c918606333c810447d8d5a06d04855c736dde607c8d61d0e1b00456c091dc58001514d10918c9b2b57c8c85f448b98c65056c098044e0447d41de56d0486dde6525e8765eb4302e42ded8485a85d111b00443de300151426348504c60c681ecd209012950d13801720c00424ce134641b91f2b5a19ae1e171a39a6211921a16c975721d4522345c6c010e319c77161ed8ac1f236399d5b4121b779800545344261818c714225d205398e87c5603b0748f57619850964e035388b64dd287b62b875141b00456c09001514d0771625d424688e87c435ee0748f85096388b61d8094d4587b62b875141b0040015156c09054750247918c005455b1d8092aa1416828196137b5d77a93031d0a0ba174446c010834ea338cd0f78e01138005455b4250c1a04e050ce41de56d0486dde600151426011385d89cc08a40d23d4c60ca3444a0894bd3a0280980844cbb3adcb,
  0x175ca608c0923c3950c690015a4d50c420274c9491cc344c6124be05520384a03352e284b60d4ac6500132519811c8201e1b82053c80057494630015a4d602810712294a15818014151b14e00000569354310809e280584c1bc201e1b82053633824814e734ce13447a1380e0424d12c82494630015a4d508130151b03d8c5331fc521e80f8a40d444a00986d3ac1d4cc6e895cf3b0293c5021981218d064e8364fe228280181df64583046ccf1086c104d15e0405ee4f134648e86033c818e6750447d75dea51de78dc94864916d0484282e068066dde643de307c8d064870748f0a4aa435ee3bc5823c3950c694f468464620015a558e08550903dca3a06d7605085cab76ca80a80875dea0002842e244c8261b4705f60b520384a03352e134b6074ac65000185184c4cc6e036281751170e277c4e60a1120f0eb075d77a88f0e5431a40042e2409a163a1321b54068c2215cca484110f80c2544e1640b000e007a188e0401086c8a94e000007ac6a8914e0000050c698794e000004f4688254e000004ac658014e00000494637d14e00000464627354e000003bc5856d4e000002544e53d4e0000023c393c94e000001640b2614e0000008c090e5510114d00000538000015101000534000e14b1bd491c17d2693119420279d77a94779c4d1910a0b8cf206011390f78c1921c111f508975b41210d7b8292a81d23db79da1402e3a18a33a406b459578b939866201715c0ee1f8695985d341615b0262345c6c0112d8282526400544044e4801b5580ec11771554c55d8b8d36c07f4c9561a50d7ba141a10918c771615b0240054534160a8768be0a8086165109ca38c85f609d98c68f878698d5a056c090a4aa1ad1085068001514d1561a4624e5b956c09,
  0x18605b6f4d51083e474ee159045e0405ee4c8280181e2054404464620013b871a28687c724e6131d63a5120b1db2a1152882a020272a61216a174446c13c4333d1a0c1177da060060b8893e0d93b418ff40c6204a2974467408292906b434ad5fc8f0e5191893d1a000382144210e0510d614f11ec4f86c4d1a01353800000e0420144346a1086c13c2612c82810710500580ce605c8308c090015a4d5800604d1c47180ce6814261306c12c820500505c77040800648a528385242f6047251de44ce105103775dc9505c63984c4482c2b57f610763fd03188128a5d119d023c0d04ec75454a20a80809c738ee5d4240f435ee1ad100a4aa0748f385ba4e5b987e1a8d5a008c0950c6923c39538000015a55935854791b014a304d39a021c6050984b388212697c1057f89c230240056935421805242f5e9020b0ae07901404ab5ed100bc00452283f8ac4482c42220170694322345d821086c185872942a020292a8008d21e8542661076320e2981a19a0975661816d200c61b9e11f7f61d24dba12c1e019b99e81b2511d3ba361805641239939bd35578100420f97b9320a00607881510111918800879380706a8e93b1d44768668695fb8605b4803186e7847dfd6e84b68e6c6e67a8805c474ee8d86088d1787514159048e64e1b0746f4d55e0401083e5ee4c8280181e204e8d03c5d18a0553a5ca39dc6760505003776e16516104c86f84ca975ca6444a087e1a54404464625380023c3950c690015a4d50c4223a09c7309a041c44b20a03398140144c1bc171dc10200192294a0e1491cd811ca29034eb0754779111281d7298230248f0e5431a400569354310809d321bc268107112ce280ce65f0411306f5fe2705c898a40d3ac1d444a06047251de4,
  0x118d064e8364fe228280181df64583046ccf1089b1b49e06c8b4102d41de2385ba4e5b987e1a8d5a085479054884f468464620015a559354213251d0d25c9207075868964e8d03c47139dc975850454a276dec0a808438972b57f0a4a4611081ad161a50f09ca98805c8485a88d1785d1105488766154c0344be1153800002343821e4e2144213251d0d1b49e0b0ff40d131306204a29744674088f0e4002b114398f11c5088805c1a5f388d1761d0e1b09b09c9810ccf4683045df68180182e224f8364ed061881219d023c07f6149706c8b4102d4308041c8604477058050546c1347143de90648a385ba4e5b987e1a8d5a0854795242f464624f4680015a55935421326014b1b1fe480226f04b688476e677686688605b87493078066ee7b074958e0996966d8885c885161a84f86c4d385ba87e1a2544e00135420144341a1086c26c146f6796edfd8705b4783186668475f96804768c22484112544e1640b000e010a1a69238264146f6796edfd8705b4783186668475f9680476966d68c228885c48411885168e4951a84f86c4d0718e1b50e8585a6184284ca960ca32544e1640b000e087a14421480510d6104209c98078ad5f0af4bd123247e0f631940ab5f982109871762573cec0a4ef16000569564c9843c07f074ea035d729911280260202928628175121fa271fcff198af6002b2962573cec0a5431a48f0e4ef16000569564c8f061c5d034eb07628071d729911280260202b2ae1616a1343c6804c6d25a1b2481c1d466048634193a340f11ecad5fc6b434292908f0e5431a4ef1614e000003821e4e21442132438144358525e6c8805c6887c88d17875140021e4ee1a1b4961d63b97400879384206a4ec1c1d431485fb47c036904768668,
  0x12a50d7ac26021d82ec29285121f8ff198af6002b29586109831be2573cec0a4f140866048634193a0d93f88a0a006077d9160c11b33c4216635682151e545841db8592f815280cd2d81d320bcef1613d1a1191892b19400569564d50861059078ad5f0af4bd123247e0f631940ab5fa2573cec0a4ef16000569563c1831bd088805c1a5f388d1761d0e1b09b09ca606c8b05485758504102d765eb41de24305987e1a0015a8d13585108769841085945e221706c166214206943e121b21f8680056a344d614421da61042430599741d2563a1ce381102617a161680056935851087690c8486c7f920089bc12da211db99dda19a21816e1d24c1e0181b23a12178271ce3b975bb9ec1d25638265a59b61b44e221706a04e21420e16ea1f868951380056a344d614421da610424306c1a0597f920089bc12da211db99dda19a21816e1d24c1e019bb9ec1d256382644333d1a0c1177da060060b88a1b44d3e0d86a04d3b419a59b46d45c6204a221706740a21420f01fd852786943c1b23a12179db7b0e77250e0b8271bdd67910d25d0b79d461c9800bce16e9396e61f86a35682151e495139191893d1a000569564d5084c82f7f920089bc12da211db99dda19a21816e1d24c1e019bb9ec1d256382644333d1a0c1177da060060b8893e0da1b1653b419a59b46d45c6204a221706740a21420f01fd852786943c1b23a12179db7b0e77250e0b8271bdd67910d25c4d38d7e1057d8990b79c15221460e14b1b1490bce16e9396e61f86a35682151e495139191893d1a12b19400569564d5084c9800bc9207075868964e8d03c471454a21b0130a8082b57f1ad0d0a4a4538000021e4e108098e61a1852785a84d0f85def1a013438971ad0d6107f3c50219812,
  0x18582b2a1da166399d5b4121b77981f235080be1f868e16ea35680951385902d191893d1a000569564d422006077da0b889160c13e0d91b33d3b41842094620486d444671b21616a29036132a511282151e4eb72d33859da166011f84d190cf204111f5b4121b7799080bd5c0ed5985d191893d1a1510108f0e400569564d4271e4e1349601380e2053c12ce50015d0404c8047e5fd841fcac070f1408ef16000569564c9108a0671b06e51de74c8344282e4c615435eb4be05760504a02175ca6098590648743de31346433c810447d6d0486dde64202f544040015a559357685916e1944a1b248684201c01a201701b0fe239b61d9a9a411da3089a108d210444333d1a0c1177da060060b8893e0d93b4186204867408f01ccff198af601861b18529113284280202b164e7725d63a635680e16ea1f86a151e41f2350f78e399d5b4121b7799080bc951385902d191893d1a000569564d5da0985973e241f8ec0a4ef16000448ae3f8f01cdf6458308180146ccf82e22108994f83686d134ed061a813188126966d1b51719d028885c3c06f88508608421a5f38d5a0385ba87e1a854798e6756d0486dde64202f464624f4680015a55935099846186c006077da0b889160c13e0d91b33d3b4184226462049a59b46740a22170f01be2142182109851661b2481c0181b23a12168697ce172ad872951528a35680e16ea1f86a151e41f236399d5b4121b7799080bd191893d1a000569564d4263982b164d04ec963c4711b0132b57f1ad0d538000021e399141a21a614597cd87294682782a020271b02929184164e7719400dddb85945841320bd396e61f86a35682151e5431a400569564d5080bdeb4306c7605084ca975ca60015a4d614421da09c6c1b213,
  0x14583082e2246ccf4f836108994ed0686c92188120700619d0206c8e3c06f8485a6084285cab61ca507c8d8e6756d0486dde68540f695bf3902738c677b52c4d422384514e5291e0151d47e464624f4687ac6a0015a559091d9840ac670e9538b1556bd580ecd00915d580cf2040056956040803487f0e9538b1556bd580ecd00915d580d31e4814844d190cf204111f5b4121b77980056956424751f85780d3d804e5208171280e2153813ce120521816044983248d24494630004c1d4d31e43249e0448d24810571d01580d3d1dd2220817205391e5295625a4e0354dc49804e51280e2153813ce1348431f83d8c68f8d5a04d4221346433c810447d68423484118e6756d0486dde649463538001640b0015a5590910a1f1645780d3d804e5208171280e2153813ce13485981604498321e52c48d24205217b0531d0517a5c086d13380461a81338dbb1b5174d8358885c4e5b94d4221346433c810447d68423484118e6756d0486dde64ee208180182c3e885081a42f854aa614a48d5a0494637ac6a2544e464621640b0015a55826424420a61e0bd7e2a8456080a2b9d743de30447d6d0486dde68a5d13fd031881219d023c0d053800544040015a8d0264253a8521a200783485915e034f6013948205c4a03a05810854e04f385260c8d275d234908148474144e0118e36ed360d4af601396e5867ce1f45635681350884d190cf204111f5a108d21046399d5b4121b7798ff40c6204867408f03413b882060060b0f92518deb1a8951394e001191885902c00569560990910a141a42f16e1944a1b248684201c01a201701b0fe239b61d9a9a411da3089a108d210444333d1a0c1177da060060b8893e0d93b4186204867408f01fd8529028020271e533,
  0x12b44260d7e61ca52a81e0a8082b57c0a4a100026610ae44cb02b1060b6160f1057850a2b53381d2c0cd2982d7c1057f27a31a3d811c1431a52b1940055a340990887c82390d20584a448ad8848d52dd869ce619d3381d2c0cd2b1940055a34099088c0823481612928428ad0689355097564e009d20954e36f9a211da59aa1c16e1b44e19245bb9ec6a04c1a01a381106d4441f24069455a19ac1d2310d78895138004221f3910785cac0689355097564e009d20954e36f9a211da59aa1c16e1b44e19245bb9ec6a04c1a01a381106d4441f242160f10a0b90f7a50d7881d231331b94a0e1060b5472210521414014192104e0394989c4d38c69455a19ac95139431a4000990887ce40584a4497f278c18049d1300e0800713ce40949c08c09000823484a6047001c212742527200305801044c1c17d82d2825d7f89d31849480e14b7a50e0b90d789060b54722105214140141919c2302400208d20584a420e642867074ea0a1d7850e97292e0d1d869d3381d2c0cd431a52b1940042016128e6429304a097074ea0a1d7850e97292e0d1d869d318493381d480e12c0cd478992982d7c105812702401c21276003057f38c4c0394b2284f211431a52b19423024004208234816128e64281919d38210173487f2068a879b91e5294e0354dd2820d221d82f0447d6d0486dde68d5a04d4220015a558264242f1721fa3e2345e3017c6c04e339446b434697cd8419e1503e2186ce1145360d5394a4780563568135088751f9872942a020290bdeb1a80056956099091d82f1ccff198af60186109831bcf140866048634193a0d93f88a0a006077d9160c11b33c420bd85291132853d1a1191880056956099090a42f0be1f1640056956099090a4420bdf681801,
  0x18c68f1640b5380008c094ac65002340990887d12108768084a2117e4dd0b2e4151d52a1e4207a0532053c7b5c280057390ac814268583c6047251de74182d415e1494637ac6a08c0950c69000264221f448768084a42d322e0ac4182d8583c415e1428b44ce074b0334a60b5f0416049c090070849d80057816044983248d241d015395bc1e5298c68f05c835fce350c694ac6508c0949463001568d0264221f448768084a135392dd4b39897232214c612761a7521a64ce074b0334ac65001568d02642230128164a10a2d0151e5291d5244e035488324dc4949e042153881057348b3484b2804e533cdf6866b616518c85f8c68f4946353800002344d0264221f1fc421da0212cb2969594e5371248005c854e0d22cd212ca01394cf37c4a2b5a19ad859463217e31a3d4e0000055a344d0264221f1fc42208ad1e8d00901010d4e000008c07f338d22cc726004151de74ce165fe274282e7685e5218e43def435e28585a4182d84c8e4148b85461068061b51407c938705b866776e04b86e696ee7b07495688478e0116f5fe695fb054825f4e21640b00026421a06104212d212c877058ad0404334cb28c68f53800001568d1340990887c7f10882128ad1c94779d338590a0b9da1790f7bd0d78a16169060b6132390522e151841a0186d4501f24e1c16e199ddb812e1b9a5bb9ec1d255a211e38045bd7f9a57ed80099201260415d3696a014f1594e6033988005c4c038854e04f385a19ad859463217e31a3c5902c230254e000008d0264221f10882128d32c8151e4201d52a1dd28205367a0534d835338247b5c24e5bc814263447a390ad604700404344cb02bd2f616518c85f8c68f494637ac6a08c0953800001568d1340990887c7f2084a058d2,
  0x14646200234099088786c690fe108e0849332b9fe6f04b480466e677686688605b87493078066ee7b074958e09986d131a8131a50f06c8e2544e000e21b1a4108e084c46289140b02a020ad5fc2929000098fe8a112614ad078ab5ecad5fd10154e9729841d8e7719d81421435d400dddb85945841321c98009a0415e01809220c927498780091d149d77a94779d090bce36ec6d45da59b6221722186d360d5396e6356813508a1f1248f0e5431a4230252518d4e00000569560984a2ba288090b278548e67b6f6796ea558705b8666086e69484f01acae68847168106e5fc685f915cee84ded435e24182d415e11640b00108879383886c6910b474522e13381d0a2d12c0cd2982d7c105812702401c212760015e054f8841257f38c1720c4c2784b2ca034f4d14dc77488822b44333d1a0c1177da060060b8893e0d93b418620486714a291ad132c0ff198af4bd859447e0f63217e31a3e3568135089090bd2b19423025191893d1a0ef160005695609a1f124415fc9e5f60b395c24a0b47b05342cb87a52a4cc6e1d01551c881e420050052053605c773382404043814e7604e434ce1064841380e44cb02bd2f616518c85f8c68f7ac6a4946353800001568d0264221f1fc76342021284c2782e435e243def4182d8585a84c8e4148b85461068061b51407c938705b866776e04b86e696ee7b07495688478e0116f5fe695fb480498049d080070949c600415f60b4a0b442cb94d8354e4b75fce305c836866b616518c85f8c68f1640b5380008c09001568d1340990887d12108768084a2104d126778605b6e04b86e696ee7b688478e0116f5fe695fb480498049d080070949c87514600411b0615f60b850d74a03376e164b6074c8b86866b616518c85f,
  0x186d360d5396e6356813508a1f124ff1988f0e5eb1a94e0011918800569560984a2b84225c507662176dec75dc92354b8c6324382e398675603b42c525753b47002210171e4202053633824435e23447a05c774182d0424d414854242f38dbb1b5176966d8885c8861b4d8354e5b98d5a04d42287c4920d3d34ce1814e71380e134e653800494630015a5582612a0305467979d772583940e625e302d12982d7c1057f89d31849480e14b7a50e0b90d788171dd060b4109354722105214142e6152dd812702401c212760015e05811213c1260c9a211c5a04123491a17e4573b8740551c008792c90b279090bc774a0e36ec6d45da59b6221722186d360d5396e6356813508a1f124ff19a29744f03413b882060060b0f8230252518c5902d4e0011918800569560984a2b84280897725d6978e625d0e0b983941318490d7a2302d1480e1478992982d4b2297c104180157f38c1720c4c2e1090bc6d45e221722186d360d5396e6356813508a1f124ff19800569560984a2b90a1d580850142e47705805041d70648434c791380e205210015a8d04a2b8fe1d414130b8151bd9e6399ee1c16dba9561343e199806804d0d7b86b4421b9a4004221e4e0e21b1a3482152dc7139dc9454a22b57f759e40a80861076435ee0a4aa8505a85d8e0749952612054884c034518724ccae84c464be054a0334b60d6002681057385c0806027a053488327b52c49d263c0d04ee208180182c3e4ac6508c097ac6a4946353800464620023409908878e21b1a4128fe10a021e4b2266392561b24800690423801d264998e49586c4d0718e054854102d525e841de28585a4305e85476614ad44c4c39dc65003776e16516108a5d13c0d04ee208180182c3e23c3950c6953800,
  0x1408f01cd132c0ff198af60186109830f5854346a04c6943ce36ec6d45da59b6221722186d360d5396e6356813508a1f124cf37e013944a19d2518deb1a9191893d1a0005695609a130f4578160480ce6498321307948d241d0513804610ccf4683045df68180182e224f8364ed061881219d02348b31f83d3c06f8c65038dbb1b5176966d8885c8861b4d8354e5b98d5a04d42287c4933cdf804e512867494637ac6a464624f4680015a5582684d830f47251de74ce16600414282e7685e5fe27435e85218e43def8585a00026420145f2140721225c3852c8a52627060055f84105c9e6047251de44ce105103775dc9505c639871454a23c0d02b57f0a8084ec7561076435ee1ad100a4aa0748f50c69538000023409908879380517c85476210180144e0381519c4d39a022c8780091d2d0172794779133841440dcff40dd77254171862048e61c467408f0340431d13b1d50d7b81d23e147ce1343e199806804c6b2bcad4ba338747c059598c87b4ce300f5554c587601155f47f4bcae25d090bce36ec6d45da59b6221722186d360d5396e6356813508a1f1254e001431a400569560984a19cb768847484cb685f915cee8ee5d0748f00108879383886c692188551d2d03852c805248904477001084314605c9e23e147cc1c1d46804d872946b4342a021842c029285121ccf140866048634193a0d93f88a0a006077d9160c11b33c4225cff199090bc6d45e221722186d360d5396e6356813508a1f1253d1a11918800569560984a2b897725d6790e6131460e1122b54b201841d90d7ba14169332ba176381d2661311949224111dce114416014752e01519c192104e0384d39a0225e29744f03413b882060060b0f9090bce36ec6d45da59b62217221,
  0x1190cf2044c1b8111f54779db41210a0b9b77990f78c1921c0055933431091982e435eb42de7760505186e76e164c8551b5118585a134648540f43de3064874203d33cdf75ca684ca90982f38451806024883249d261e0151dd284d8354d422494637ac6a0015a559381d04b0f40182e2281df64f836458304ed0646ccf188121082519c6c8a40d3ac1d444a075ca60982f4f468464625440423c3950c690015a55a004246c4c8551584d38d4b2297e10418015811c817279477913312629744f03413b1d61f7650d7b86b4401d23e1416a170f6356818328dd729a132a4260bda56fce409ce36ed360d535088152097d3894e00000569564e0e012d080f4553a5ca39dc6760505003776e1651610444a075ca623c3950c69000278a133124553a5ca39dc68a5d176050500373c0d076e16516104ee204c8728180151de782c3e600414282e10c745fe27435e85218e0743d43def1b511444a075ca684ca90982f054825f4e223c3950c6953800464620015a558e06904b422170f506188124e83619c6c4fe228a40d828014ce163adcb81df67685045830765eb46ccf43044108998e495444a075ca60982f4f46823c39464620015a558e06910885c1d0f4733fc662bd806184260c6f3c5021981218d064e8364fe228280181df64583046ccf10899384511d4b2614a444ca10a0080acab070978585a84c3d854765f4e205482128676966d8885c8861b4d8354e5b987c494242f8d5a04d4224f468464627ac6a0015a558260bc7a0407f3402434c79134e680857816044983248d242052133cdf804e5494630015a5584b1d4b21e81075cd0090d31e44d39a0215e05811260c9234908148474144e01184333d1a0c1177da060060b8893e0d93b4186204867,
  0x13997f38c1720d260c84c1484b2c92349015215d97ad0c0b90b785040b5072b0e56f1091644333d1a0c1177da060060b8893e0d93b4186204867408f017586109854353319e214590f7be1616a154406a7661e6e53800a356818328e132a4260bc230252518d191893d1a000569561d40f2d1a59b46d45d1c00a22172199821f7646b4421416a170f479499260c9091f9234907403e2186ce36ed360d635681350898328e132a4260bd4e0012518c00569564e0022702401d80104212757d82e0015d2869e033997f38c1720c4c149d97ad0c0b90b78415215040b5070f50f7bd3319e2186d360d535088260be35681091f84b2ca05811260c9234907403c230252518c00569564e2170f477058050407f0648434c791380e2052112cb20015a558750504c148526966d470028885c4282e87cac435e28d5a038dbb8861b4d8354d4224247e1e5264983248d24395c27b0537a52a1d00f1b51143def538007ac6a494630015a5593885d070f5118585a1b0558540f4206f0749912c3d80602695bf488323902749d26384511e01584ca91dd2838dbb10ccf4683045df68180182e224f8364ed061881219c6c8a40d3ac1d75ca6444a04cc678861b4d8354d4220982f8d5a0494637ac6a464624f46823c3950c690015a559381d00f6381521616169040b6157b9497a1077890c1bdd729a132a40009d321e44a071081bc7a0424d340240500534ce1064841380e33d36134e62002080857814266047205c9e51de4806024883249d264946308c09001d64c879129084306f7661e1706b4422345e141686c152171110919a39939bd35578100420f97b9320a006078813a3410d7acf1745d814228125db8598328dd729a132a5191894e0000055a3409e204cc67,
  0x1785040b507219510100056908600171e2223c42f8152894d2e0d13137941719db2a115288e6130e97102a021122b429291845ce3475caf16411771554c4d36c0814e5580ed5d8ba29744ad2c4ff40c62048674087f4c956009331548f0e40056980520f185026166054b8344a2534c4de76e3f3a5c4505c62354b4482c398714557d8a5d13fd031881219d0200180520f12b132850262bc5975e355ccaf5f5852b5141c513130e7719400dc271254584011771554c4d36c0814e5580ed5d8ba29744ad2c4ff40c62048674087f4c9560088f0e5431a400568f14cc55141d97add72990c150267ce1343c6804c6b45a201721f9ae1523da011c1c019a59a86d4501f24e1c0f5a30691d3b856411bd35578100420f97b9320a006078815101119188004201a392228e1867693b148608ee5d8de7a074926e0228687c001088e13b68a1c0f41a25d5924d54480313802747dfa38dbe2544e000e4471a3069538a01c24019445c32354b3bc5823c39000672b0e706471454a239dc90a808759e409c565189e52c80435ee0a4aa0564d8a5d153800000104204c05d323c4ac8542f355bc12c420f9bb9e20a0061a1f207881191880068a1c6e13b0887813c843382406005344e005c83045dc555311fd3234db0001570504d03ce31300e5f84113c84604705f60b0600512cdf4a1b705c77338240407f34d382101720d221d8151d40f525e84302e42de1054854102d41cac4245910ccf4683045df68180182e224f8364ed061881219d0243def3c05d345af4cc678585a618425503a88516855106150d54e2c1a9d95603b2068a879b957619395bc1e5294e00284ca960ca30982f8d5a04f468464620015a558022702401d80104212757d82e0015d2869e0581203,
  0x1048674087f4c9560088f0e400568f1098e61be275f84152038604720017c4c94a5186c109835f985434aa1746a04c697ce157b8004e8ac099861b10d19c5075dc976dec39871438454557d2b81e8a5d13c0d0765eb855ee538000013a2b026434aa175d78d6522bd80045dc555311fd3234db0205395603b5762e558020015a3f9871500a8d65286c4d618421b511614598585a855ee4305484ca960ca3205395603b5762e1340f0564d045dc555311fd3234db0558028a5d1544040015a42078888f109c0a11da59a9a16f61c16ce01ee1b135a39b2201721f456194486804d0f7bc6d446161686b4340042014888f18490d616141645652c800564d53800000104204c8a02743054034eb72e28071da149112801b22c267cd040b6157b907788ad5fd0c1518410a1343d834306804c6b4598794a20172346e61f9ada011da59a86d4521c0f5a30691d3b85641239939bd35578100420f97b9320a0046604a0788063418e56f2238708f0e4ef161510111918800569084e53b1480d8a01c2b57f444a061042099f360d0c3adcb1a013768521ad1661e528805c8d1b987e6b8548f68047070066966a1b51407c938703d68c1a474ee159048e64e5e0405ee4c828011981281e2018d064e8d03c42f88e1c395bc4e03506c8b4dd284102d1d81541c861e42005805814e7604e406484205394d6175603b5762e0564d045dc555311fd3234db05580223c393bc585440453800494630015a1d10813c2f11da39b1a59aa201721c16e1f45619449a16f46804ce01ec6b435841098794a3402a1b2490c0b81c6390f7bc6d4461616a132a58328c26166150bd33154ad2c4ff40c6204867408814e5580ed5d8b84d03c1593411771554c47f4c8d36c156009492250b,
  0x15ee4c8280181e204e8d03c41642024525e8855ee4946354404538000015a1d10d1b41e725d6058e61bc2707800569093c4160181d23c1b0fe1416a1d452174446c06c79082052d549849300d17d82d2f81528086132a411771554c47f4c8d36c0814e5580ed5d8b9560081f236399d5b4121b779a29745331544333d1a0c1177da060060b8893e0d93b4186204867409510112518d191893d1a000569093c42707a918885c8d05f8866c87d158ce51688471a013610616966a1b5148703f068061ad100748f850452b81e2ac168c6325603b5762e07c8d43de38a5d12b4b13fd031fd325580268423484118e6756d0486dde610ccf4683045df68180182e224f8364ed061881219d0253800464624f4681640b0015a424f17582605a6c8805c6884787d156966a1a0138703f1b42b068064a6050748f4b834850e94c4de85cab76ca8454a288e913a5c40a8088d05f448ad1ad0d0a4a48cd34610421f01660d7e1ed2d1fd328c6325603b5762e5580207c8d43de38a5d14cc5561c543fd0368423484118e6756d0486dde610ccf4683045df68180182e224f8364ed061881219d02505c63986f54404464624f4681640b0015a424f1758262ac1629028021841082b2a1835f9da140aa175d97ac004e8ac619d60990d0bca40a008610420aca860d7e768502a85d765eb4307575dc93986f61c5409c0a2b4b13fd03188124cc5519d023c0d04ec5288e1c4e0354dd281d8151e5232101720d37340245f4e233c781280e13c2f1340f0564d045dc555311fd3234db0205394d6175603b5762e55802538000015a1d1080906c51de452c80000104217c4c9d6430755ce3475d852b4af5f513131141c411771554c4d36c0814e5580ed5d8ba29744ad2c4ff40c62,
  0x11b01f0202707c2929dd8141db8582b295321c986109801057d269859457f89c2001e3217d4808c2527e35a460408222170780562186c774a1360d5391ee1f45583430814e53585e318c9580ed5d8b956009d71e54779d0a0b90d0790f78d080914e000230252518c00568741b0691ec7012ce5600415f60b800c45fce34a0331306e4b6074c86d09c7b0a4a46104220d2261e521d8158d1b91e52934db05580206487895cf3b0293c41651de74282e4341e43de34202460d0c87d154ac653bc580015a1d06c1a5391ec7012ce560041800c45fce31306e4c81d3a80d5f60b8a01b4a021444a034db0205395603b5762e558020648775c7951de74282e4341e43de34202420d221d81550c6923c39544040015a1d06c1e0271ec0d8a01b444a0098781a0131ac7a4e0354dd281d8153adcb1e42076850814231b41e855ee765eb525e834db0205394d6175603b5762e558024e8d03c4164202475c7923c395440449463538000015a1d10d078476866b6966a8785c8707c8851686d1388e1c68c1a395bc474ee159045e0405ee4c8280181e20544040013b4e46b1e8476866b6966a8785c8707c8851686d131a8131a47868c1a88e1c395bc4e0354dd281d8151e420814231b41e855ee525e84302e42dea09ca6205394d6175603b5762e5580243de3474ee159045e0405ee4c8280181e204e8d03c416420244946353800544040015a1d1d71e6528d1b9619f387d150015a09a144e4691e09a080075f0b50949f045dc555311fd3234db0205395603b5762e5580208c090015a5220508dc27b0b61d8153901a38dbe1e42068822814b56e6775f60b8624a4a02a8751485d11045dc555311fd3234db0205394d6175603b5762e5580207c8d474ee159045e040,
  0x124d54380278861b38dbb4d8354e41f1b41e4d6175603b5762e5580207c8d43de3895cf3b0296f4d51083e68c1a474ee159045e0405ee4c8280181e204e8d03c416395c27b0537a52a1d0157ac6a5380054404464623bc580015a4253207c2e435ee42c6d850780a4a46104261e528d1b987d1560d0c1a0131ac7a1b41e68c1a474ee159045e0405ee4c8280181e20395c27b0537a52a1d015895cf3b0294e8d03c41643de307c8d09c1f538003bc587ac6a544040015a425324e41f034eb0762806dd729911280d36c0814e5580ed5d8b95600879499260c9234906d079a30691d3b856411781017b9320a00607880e5709ec14de94a8740562573cec0a53a340f10590f78c1f2348f0e5431a5510114e000ef161eb1a92518c00569094c82707d7f2b01c610428a40d60ca3444a03ac1d0986d75dea4282e435ee0a4aa8524a866776e0228751461d0e1981218d063bc5823c3950c690001e4393b891a24c86d0797f2b01c610428a40d60ca3444a00986d3ac1d4cc6e1342320d221d8151e5294e02068e698685b86491068060a4aa0748f5f60b8505a4a02a88d178751485d1161d0e1b01f84ded51de74282e4341e75c7919812895cf18d063b0294e8d03c41643de307c8d064874202434db04d6175603b5762e558023bc5823c3950c6954404538000015a1d0151c04b39580106003117f38c00349095f0821342311da19ada56fe1e170e409e2186ce36ece1145360d5eb1a8004d074889a24e0201098707d8328c263a5d8141db859321c9801057d2697f89c2001d4808c2527e0408078054774a1360d5391ea15441854346a04c691ec814e53585d580ed5d8b9560093a340f1059d71e54779d0a0b90d0790f78d080914e000230252518c0056874,
  0x18cc024dc0a464624f468001083c42688d860553c800572001780cda2153813ce120c0300108431d64a020810d30580e13ce1134e312c82349dc5f84105076040758d69187e1a4d0354e61c6047251de45540f4dc0a0010809a238550c4c9d65f0158cd5a008008cc028b55a008005540f8615a008004dc0a4e95a0080020c03725d60bce61bc270290c03d87150ad2c4ff40c6204867408f03413b00c7f4c9560094e000005680217e3394635a458410a220298328e318c9580ed5d8b95600879499260c923490740550905987150ff40c6204867408f03413b00d4e0012518c005682702a30520380849a51de45f07575dc93986f09c5652c80205395603b5762e1340f0564d42416045dc555311fd3234db0558028a5d14cc553c0d04ec03538000015a4300f0691d3b9a20f4564123993a1d451781006c00d7b931360d60a0053914a078813585d580ed5d8b956008e5709ec14de94a8740550905951011eb1a8005693b00c6e51de7134204282e5f60b434164a0334b6074c81f43de306487816044983248d241d0154ac65494630015a424169ddb808a1892a1d4506c09027299d6142157b9d97ac1f235a30691d3b856411781017b9320a006078813a340f1058e5709ec14de94a874055db8593207deb1a94e0015101000569094341604c691e06b1e9380d53700d3585d580ed5d8b956008e5709ec14de94a874055eb1a8005693b850261b02401c21274252720015d80106033997f38c23024008117c1342004c694546b44e1e1721a00e239b51e0c5a411d2176da16f493550e009e2186ce36edbd354420f9a30691d3b856411781017b9320a006078815101119188003913b1b13700c131a5151ad138785c8680388e6d4783169047485db685bd,
  0x11300e2153813ce112ce28149f090070849a20c0308c090017d34c0715e014f203a30808c1480e14b20015934117714789a0527c2401c212695503c23024004217d430d207c578053c80e8c202305203852c800564d045dc34c1675dc93984c448ad61061435ee8505a84c248a5d13fd0388c154a60b51e268149f090070849a85c1f0749910ccf4683045df68180182e224f8364ed061881219d025540f23c39464624f46808c09001083c4265f5a43806c05a6b8785c680478851668dbe1a813388461a50f00042889a43806c84c247890c07d060b5d929d132850522c280201a0182b2ac1f24000420265f41c85c1f789060b50c07d0522d7c0801a0181f241332ba1616a13092152a9d929d13284280202b295860541d2661f868e16e9340d635a45a59b5398706d45cff40c4333d1a0c1177da060060b8893e0d93b418620486740937029191893d1a000420f109a230540e1342013ce181426349dc604720424d51c8812c820509708c095540f001080981c852124c97c082688605b6804786d138749368dbe1a81307806388461a50f06c8e1b51707499385ba4d0354e61c6966d4dc0a0004288e13090578053c80e8c202305218e0564d045dc34c168583c75dea429a74ce078149f05c9e4b0330900751e264a60b12ce20849a5540f50c694ac6508c09001080981c449d84317d07c578053c80e8c202305203852c800564d045dc34c168142612ce20849a5f0154a605604724b83451de44c4de75dc9505c6454a24ccae3984c3a5c4434670a808851f384d0f448ad2b57f0a4a41a013610421acaf8a5d13fd0310ccf4683045df68180182e224f8364ed061881219d021b5176966d385ba87e1a4d0354e61c60e508c05f8d6915540f08c0923c39,
  0x14683045df68180182e224f8364ed061881219d024dc0a8cc02464624f468001083c4260540e12c82134e3050055f8410648a604725286c05c7751de4040754ce105103775dc9505c6398714345d4557d2b4b12b9731fd358d05f8c6502ad7e3fd034ed061881219d025f41613ce1348266142750c698cc02001083c42660c2f0384b2084d38c140157e10419229811c94a1b0171dd47790101d5338410d0bd440ddd77254171987294e61302a021122b4ad5fc2929229744ff40d3b41862048674097d0584f384d2099431a48f0e400420f10998509e104c8754342f5103775dc9505c661ca53984c0a808448ad2b57f0a4a461026045dc8a5d13fd034ed061881219d025f41650c6923c395540f001083c42634826841321d5440ddd772541718e61c5155f4ae5ccad2c63417c7f10d0d026319418210987090ff40c4333d1a0c1177da060060b8893e0d93b418620486740a230557d0581593411771431a6330094e0015503d191893d1a000420f1098d2610266f5a011ce013da59a90c1121c16e392561b2481c25e1616a1944a1343c68421a39b06b45a201721fa3e3017e15186359486d43a33008004204209a225f01461187091081a5128805c8605b87e8f614a48766a8c05f86c4d0a008690168d6521b50e0aca56182460c090564d4301f045dc34c071881219d0288c158cc025540f001083c4265f416724e6131d60bd122b4ad5fd8410a29744ff40d3b41862048674088f0e4003c42643582618249b1a211e20171a16f61f96959588e005a35948af6006d438ff40c620486740a2305411770d301d370295503c00420f10997d69187058b11fc432b05d8c6502ad7e3fd034ed06045dc538005540f00063098d243583024578053c80ce620017,
  0x10acab8585a84d0f1a0131ac16855ee765eb430071b4151981218d064e8d03c40523c393bc5853800001080145076dcb75ca63a82839c19098b03a5c42b57c448c62bd8061842895cf3b0291981218d064e8d03c405765eb4300760d0c1a0131ac161b4158cc02538003bc580010861019141db72dd7298ea0a0e7064262c0e9710ad5f112318af601862be1f869340d5391e9854362573cec0a466048634193a340f1015d97ad0c01e33009370294e000ef160004206b058b0448c62bd80618af87e1a4d0354e47a6150d09ca91a80784874895cf3b0291083e8280181e204e8d03c4051b4158cc024dc0a46462538003bc5800108430070d535869396f21e258e406a1b9a5a20f61d452399391d3b856411781017b9320a006078813a340f1015370294e00151010004206d0550f1a013848741083e8280181e204e8d03c4054646253800001084306a1b0070150d05933125d7298260562974400420f10141f34c075f00500132421d643005871380d6221653526c6d445840581b22c1521616169040b6157b9077884333d1a0c1177da060060b8893e0d93b418620486740a132a42605537029191893d1a000420f14341616e1d9aa19449a411c68421a39b22017223871380d5a16f53526e1b134e02621fa3e3017e359486d439861084333d1a0c1177da060060b8893e0d93b41862048674098328c26055497a2157b8152141b22d040b5077893702a33009191893d1a000420f1435840580e12c82134e3050055f8410648a13ce1604725286c349dc05c7751de4040755540f001084c9d65f10c016167685e4c82084d0f435e20748c1a1084182d8805c4148587e5a85461050248d6521b50e6184260c2f614275644a55db0348265f41688c1510ccf,
  0x10621b9e0f0341213c043331ba12d3b4105a041b934c57329bd9f1781017b93d850713702895139080154e001510105902c005623b4486c3f83f040146f6796ec188705b87d15865121a0131b5118585a86c928548f0700606c2084ca90981d4841110ccf4683045df68180182e224f8364ed061881219d023c01c1ad0d8e4192544e420054dc0a07c151640b464624f46800185071158781886e781a0136e9191b5148e8608703f8dc941ad0d4841110ccf4683045df68180182e224f8364ed061881219d023c01c2544e420054dc0a8e4191640b464624f4680018506c200621b9e21f455ba4646804e3a1806d0ae37251298141a0192e0d01d23d33842143a531379440ddd772541718e6130e9712172addb2a115289122b42a020292906b43629744ff40d210444333d1a0c1177da060060b8893e0d93b4186204867408f007095139080153702a39065510101f0550f059431a48f0e45902d191893d1a00061426074354e5bc4d61a3901a878966887c86c9287514070061b01306c8e1a5f38485a855ee4301c85cab61ca50a80809c0d474ee159045e0405ee4c8280119812895cf81e2018d063b0294e8d00a4a41ad0d2b57f4dc0a07c15544043bc5853800001853c01c08d7d82cd36c1280cd561992d81c4c1b9321b54779d0a0b88300d080152b1941901d0f058000a2240990c0706e1342351de734db04282e55866435eb760504c81d76dcb3a80d5f60b8a01c4a02175ca6444a00640720c034200543c1650c6923c393bc5854404000ac19c27036756d019002390647d6d0190001107c486dc19001b4065e642005001b7065e3420050010f0588d420050001f05487420050001901c0d3adcb8a01c7685075ca6444a0098082b57f0a4a461019,
  0x14841110ccf4683045df68180182e224f8364ed061881219d025662c86c920700606c1009c0d1346433dae4dc0a6141c8e4192544e420051640b464624f46807c15001531b0f106d738d05f2bc458c6502ad7e8548f0700606c1009c0d1346433dae8a5d13fd034ed061881219d026141c8cc0243c165380007c1542005001533c58305df74e47a885168d05f1a8138c6501a5f36084261cc6895cf3b0294e8d05662c8548f0700606c1009c0d1346433dae8cc026141c3bc585380007c1542005001531b1123c00e0486703463418ad5f13a341121acf17462806c7948cd33848405c4e038814f04b39600074ff2fcaf6006d439861098328d4e00108015510108300e330098507000130270343045df646ccf818011082582e228a5d14f8363c0294ed063b5001881219c0d2b57c4481d1b50e6184260ca34646242005544044f4683bc586141c000278001d0060b88a077d93e0d9160c13b4191b33c62048420946740a291acf01cc6d438af600ff2fd861098328d3d1a119189080155101233009850700009e004481d855300d1d8141331b92f815d77a94779d280a90a0b86c1850d7ba1416a172addb2a02a02029031598b04d190cf6ba132381901d08015510110f059850700054c1b098100306d92a152a913286192463a182372501f05639064005601b09829031f74e47a885168d05f4e8d01a8138c6503c5021a5f3608421981261cbf18d033f80c6141c538008cc020023b09912562141b00c7dd391ea2145a3417c6a04e31940697cd8210987600ae1ccf140866048634193a0d93f88a0a006077d9160c11b33c420303f04041345781017b93e33009850713d1a119188005623b099128506c3f80c0b1155f4ad2c4ae5cc7f4d63496a297461e,
  0x1474ee159045e0405ee4c82801895cf81e203b0294e8d04dc0a1b006544043bc5853800000f0001ee4302e8524a42de7866775186e6e0224c81e8740c134030640707c151b00643c160013b891a20145f8cc028c411002340082334c0e4200520c035f40b0004d00e5060808002310460b4a00b0017d02e054a00b0012f040426141c61c08001820202a544044200585c0b1b0060012802d141b0060021d031111b0060021702d0e1b00600187020e976e3f2b8b075dc92354b4482c39871454062b4b13fd03188128a5d119d023c0108546109c0d43c166141c1fc0f0006c019ba380994d0356966d4e61c8885c885081a5128605b876796f0146ec1886c920700606c0c87e5a565628d5730a0082bd7d0aca23fd034841110ccf4683045df68180182e224f8364ed061881219d023c0104dc0a6141c8e4192544e4200507c1509c0d0441f34c0e1640b464624f4680006c4540608d7d82c4c035280848300d08014d3039510100009c0d2c112318af601860413a3422573cec0a58507233008ef1614e000001b0f009810869340d61e2bd391e86a04c697ce151853702a3300985070001b13b09986041b05580e000d3039325580e0007f03c3a5540f54c0e001560380e09c0d1346433dae4200500153038ee4701a15904395bc5e0404e0355ee4c4d61a828016887c8789681e204e8d03c417608428751461d0e1b00e86c920700606c1007c156141c538004dc0a54404001530980e7dd391ea2145a3417c6a04e31940697cd8210987600ae2c1120393a340f106d598b21523c1c0181b040270344d190cf6ba33009850714e0001f055080140054c6c039ba380994d0356966d4e61c8885c885081a5128605b876796f0146ec1887e5a8d6526184260c17,
  0x1378e900d1500827035300054100000000344bc104cc0100130005c444804000e900dc639800001410006e134030640751c01001330042c8a4043fc052b4064540200112010712b4063c00045402000e6001e742801001470057d2b802001150082e43c16434010010a005736141c8d0023fc05000ae008b11fc0f3fc05000ad0180934c0e09c0d60808188010010d0050318801000ff0141219c0100062005d13c00000229011023c00000067004354d61a4e5bc878963901a86e6968805
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cert_ok : checkW (cnf V0 E0 66 76) ((List.range 658).map (fun i => i + 1)) 10 cert = true := by
  decide +kernel

theorem edge_ok : (66, 76) ∈ E0 ∨ (76, 66) ∈ E0 := by decide

end PEqualNP.Outside.L_lib_28028

open PEqualNP.Outside.L_lib_28028

theorem PEqualNP.Outside.L_lib_28028 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 41), (0, 65), (0, 79), (0, 80), (1, 8), (1, 33), (1, 76), (2, 3), (2, 34), (2, 72), (2, 87), (3, 12), (3, 43), (3, 54), (4, 43), (4, 88), (4, 89), (4, 94), (5, 55), (5, 63), (5, 85), (6, 45), (6, 64), (6, 78), (6, 88), (7, 20), (7, 42), (7, 76), (7, 87), (8, 13), (8, 58), (8, 71), (9, 18), (9, 27), (9, 76), (10, 14), (10, 46), (10, 62), (10, 73), (11, 33), (11, 35), (11, 76), (12, 34), (12, 63), (12, 85), (13, 30), (13, 76), (14, 47), (14, 55), (15, 60), (15, 67), (15, 75), (15, 84), (16, 39), (16, 42), (16, 52), (16, 76), (17, 64), (17, 88), (17, 89), (17, 90), (18, 25), (18, 31), (18, 68), (19, 21), (19, 48), (19, 51), (19, 81), (20, 28), (20, 56), (20, 93), (21, 34), (21, 57), (21, 85), (22, 36), (22, 67), (22, 70), (22, 75), (23, 38), (23, 55), (23, 91), (24, 37), (24, 47), (24, 55), (25, 60), (25, 76), (26, 41), (26, 74), (26, 79), (26, 83), (27, 68), (27, 74), (27, 83), (28, 42), (28, 45), (28, 64), (29, 59), (29, 67), (29, 80), (29, 84), (30, 36), (30, 71), (30, 75), (31, 60), (31, 71), (31, 75), (32, 35), (32, 59), (32, 76), (33, 58), (33, 77), (34, 56), (35, 61), (35, 77), (36, 76), (37, 51), (37, 69), (37, 81), (38, 45), (38, 53), (38, 78), (39, 55), (39, 91), (40, 60), (40, 76), (40, 84), (41, 76), (42, 91), (43, 44), (43, 72), (44, 54), (44, 78), (44, 88), (45, 91), (46, 55), (46, 86), (47, 69), (47, 73), (48, 55), (48, 85), (49, 50), (49, 55), (49, 63), (50, 53), (50, 54), (50, 78), (51, 57), (51, 90), (52, 55), (52, 86), (53, 55), (54, 63), (55, 81), (56, 57), (56, 87), (57, 93), (58, 68), (58, 83), (59, 61), (59, 92), (61, 79), (61, 80), (62, 66), (62, 86), (62, 94), (64, 93), (65, 76), (65, 82), (66, 72), (66, 76), (66, 87), (67, 82), (68, 71), (69, 89), (69, 90), (70, 76), (70, 82), (72, 94), (73, 89), (73, 94), (74, 76), (77, 79), (77, 83), (80, 82), (84, 92), (86, 92), (90, 93)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  exact main E0 V0 66 76 edge_ok _ 10 cert cert_ok
