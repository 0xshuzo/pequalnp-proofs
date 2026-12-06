import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27887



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

end PEqualNP.Outside.L_lib_27887

namespace PEqualNP.Outside.L_lib_27887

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

end PEqualNP.Outside.L_lib_27887

namespace PEqualNP.Outside.L_lib_27887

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
  [(0, 14), (0, 26), (0, 65), (0, 68), (1, 10), (1, 28), (1, 35), (1, 61), (2, 17), (2, 18),
   (2, 34), (2, 40), (2, 45), (2, 53), (2, 70), (3, 5), (3, 10), (3, 16), (3, 35), (4, 12),
   (4, 13), (4, 15), (4, 68), (5, 7), (5, 24), (6, 21), (6, 31), (6, 39), (6, 64), (7, 8),
   (7, 16), (7, 56), (8, 29), (8, 39), (8, 64), (9, 18), (9, 30), (9, 45), (9, 54), (10, 24),
   (11, 12), (11, 15), (11, 30), (11, 38), (12, 21), (12, 22), (13, 21), (13, 23), (13, 35), (13, 41),
   (14, 19), (14, 54), (14, 67), (15, 49), (15, 67), (16, 39), (16, 46), (17, 21), (17, 23), (18, 66),
   (19, 20), (19, 57), (19, 66), (20, 34), (20, 53), (20, 63), (22, 30), (22, 40), (22, 45), (23, 58),
   (23, 70), (24, 32), (24, 43), (24, 55), (24, 56), (24, 61), (25, 28), (25, 32), (25, 52), (25, 61),
   (26, 30), (26, 38), (26, 54), (27, 28), (27, 31), (27, 40), (27, 52), (28, 48), (29, 43), (29, 47),
   (29, 56), (31, 36), (31, 51), (32, 44), (33, 49), (33, 58), (33, 63), (33, 65), (34, 66), (35, 44),
   (35, 46), (35, 48), (36, 37), (36, 50), (36, 52), (37, 42), (37, 51), (37, 62), (38, 49), (38, 65),
   (39, 51), (40, 48), (40, 59), (41, 58), (41, 65), (41, 68), (42, 47), (42, 50), (42, 59), (43, 60),
   (44, 50), (44, 52), (44, 55), (46, 51), (46, 62), (47, 60), (47, 64), (48, 62), (49, 57), (50, 53),
   (50, 60), (50, 68), (53, 69), (54, 66), (55, 60), (57, 63), (57, 67), (58, 69), (59, 62), (59, 64),
   (63, 69), (67, 68), (69, 70)]

def V0 : List ℕ :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24,
   25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49,
   50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70]

def cert : List ℕ := [
  0x12201a0181d2185203d5f67051370001e1983301e1f0544a8f983c1117cec184ea658454b033655e14a563562043202368dee32d6a5f841001983312a5785c5f180839d668a03508376050e5150b328231f816325691ed0c505fc000cc1f15e5f60d111935c58f40cd209074054d141c773f8cf7e0001e1901f60c02c392ec3d2d1460e07205149764713ec6f7dc005283a6460b0608b45c8743d140bcb6081132e4b92d8897f9117ec002e83b8282839d8d3a4cb4a0331180d4b4ea124c61801117608565de5f041605ef5fd6a4ad646904732823685e432566114c15783c1280e5859d58d1a13ccf3e82b24019210173e4dc234d6204d31400f17c8914c86134830700606e0768dd623cf820cf5508371a813514721b463505fc1a5f600078660ba3a8cc3f01e150138243b56de2575cb658454b033654eb4a4e8001984a958176080608743c8b348b60804e038b93204d308460344532849318e60a060044e96385f3a52a8195f670f80acfb3745203c5d220512144b208897f8001e1982e8ea330fc1501306e070445f3b0613a9961152c0cd957852972558814001e198330131715e4aa0605477404753f55a0ec7a0595d7807f439808107d41cd0090d31a5a3759420dd451c9417f0cf7e0001e0cc04d5e4a9588143b56ddf575cb5f8414b0335f5694a5633202332e03000cc6895e4a9586020411da17b5a57997c105620f17f5a96159c006895e600cb80c405e5be5ed8c460303902745dba385870011a5d8e24d602668f40040059e0165cf40040049600524f40040029dff44cf400400225fe1cc0e0000069dfd1c00e00000505fc1b40e00000445fb1acf400400045fa1a80e000003cdf919c0e0000033df81900e000001bdf71840e000001a5f6,
  0x1531200d82f8641a24d27255225483a4182d55d59425532d01f2cd5547831475c0415ae00096481542c16b8601a2552524d21538394102d545dd425b041d525b83e2c81f5adc02c5544703147dc46104261cb12d4ab000965b14c609200de17014151f0171dc620482201c653bc6729425240ee0a4300242f29ced2b02d281540e83202957564372acb407cb3549060b55349d054842124492068954954e0e551775096c16e0f96b700b15511c0c52169d020b0ff8551f710352c13757984108be0858727cf1270c12640006096468bc5d9005b14c6082b859894e035390274d60238d8b5e0405ede95a03d595ab3858459e010011a5d9363fe150d53962535808e409ce362ce16113757978100fe0b0be0857b7a5036b4c1265680f42a021657a8272756780400468bc5d828401838521208476050050bca405c7d1901219cf00dcae18cf13c0294583060c9d3b49a465bb3bd94098084d8354e55f0ac994d6023002138d7c2fd5b3702637d834f83653db84f5b54302e5adcf42db136d7e000182590e468bc4e9760a12f84c3a55d5954ca62d01f0b0092c5510c4904102d090075552841d2208c922501a24d2453039545dd425b05b83e5b5c12cd5547a110016a539820d8960b8208484261dc5614b0480310d00a475540cca92c01f2d5534202d41daf5b03e2cd585bddd5503a5403954d2753524415212481a254920880755ca8094900c0090b610000965a94e608360b82047a110f96f7756d6bd500e5060b54d4910548492068954a1540e9575650954cb407cb15511c0c52171586109852c0b32a8340295329833280002596a539820d91e0b6100445f3b0613a9961152c0cd9578529725580ed5b40476054753f47a0595d7807f439808397d8345d,
  0x15859d1b4f63e82b210173e4dc234d6204d31400f14c860700606e21114ca57d6639828320233a58e32d6417ce94aa2020c950a21f5ddc64ed4b2f545488322901d46d7743d74154db49d502a54425cc00647b360252b81e1080c35c5c2b459104560fc552ac583545b1a5f64960029dff00078660ba3a8cc3f01e4c87c0240b8881821d0f22cd22d8201380e2e4c8134c21180d124c6180111748812c82225fe000ba1784406e210a0e7634e932d280cc460352d3a849318600445d821597797c105817bd7f5a9a411cca08da37d1a1790c9599a81215e0f1ab47563468900648f3e0453046a04c4a0386d3d84f33c8405c5f2244d20c1c0188d3588134c1b2145003d6167453374fa0acf983da77f4697d8001e1983a8cc3f01e1f0542092a8801a24d27254925483a088075555855ca809490084762c81f0c009050052d5562c4a90b4a00bca405c7d480310c80a1901247dc40d4b018cf119cf00dcae61042458303c02961dec465bb3bd945a03d4da15595ab475a53f82c40e1e3b49a098080ae1660e14535b74282e5b5d0435b2405a93757f4c0344be1359e0100132060964391a2f13a5d82887e185a83e2c5575bddd5483a540395552853d252501a55ca824c910c0090821a0b4a318a1d4de1b0be190de17485a739586000182591a2f0dc5b14c608ec40e1e0c1176e9193c9340d46404939654673c0f00a4ef87000468ec0d82e4d862874090c4a50b4a0198120c80a194ef0d4ad000360b8623be1c098db5ecdf570e009cc0084e3620bf578002f0dc3913786c070949008c770c009058050b4a30547c000180b82018e1a07cb5564b3549560e9060b55349d0548492068954954e0e551775096c16e0f96b860b12a4320295529c35284002596c,
  0x136d7e2ac585c45e59e0129dff00009258bc0a10c4612f8bc3d595e75a5ad5d8404082c5e58b4058538827385874d0355edbf4e5bc46a2d485c25b83e5b5dc53839535242481a2562a4de1b3758226d343957d4f03637a243fda85adcf31d624fdb6545b94382e42db159e0100170258bc0a10c4612f4ea2e26826020ec8742b27c2f865868ac3785d838b1776f4633c5160c000258bc0a1184d94c5b12046a2d6991e0c5008511d70c002f0284811a5d9838b0ac3b21d0c80a0be190d4b00de1761042000964d94c5b12046862619828ac1b27538265305d03f308225cd2b3151f001703189a2562a068954ac93479720fcc2089754e0c74c89c06c9b4b8ac078c5584af5110c0b8a80750b6d0a552c994cd3a87d77719220c9275e91b5dd0f5d019204ab16171178a77fd25800004c809258bc0a0d98a41821d0f22cd22d8201380e2e4c8134c21180d114ca124c639828180113a58e17ce94aa271762656d011d8155f50c1d4fd1e8161fd0b5103750dcd4c0344be244357312ccd3582520017364db214d5152234ed4b2901d37d5c2a547300212fc9820c95225fe505fc29dff00078660ba3a8cc3f01e4c87c350bc0a6280445f3b0613a9961152c0cd9578529725580ed5d89400660cc5f15a1712a89c202dd0f2e4c8218181180d22cd2124c31380e1348307006114c406c88225fe000ba0784a1762608ccb5a8c958d7e105280cd817812d72c003317c4a95d894364fdb64f5824382e3702642db136d7e000de4e90c4be24064914688f3e1620f06a04d616746d3d8fa0ac8405cf93708d3588134c5003c532181c0181b884453295f598e60a0c808ce9638cb5905f3a52a880697d8001e1982e8ea330fc0787c2085488c192451a23cf85883c1a813,
  0x146a3d074a552ca95113a0d8ae0793d4d0ad4b89a8a93f6d8c7588ab16171178a77fc000249543e3c0a4f13c0ed2b0668c8328d0ef6502e025368542d298fe0b1528c1877150369c002f02805900080620c11a5d9218ec3147dc4475a5610423f82c61dec40dad5a03d5963960e383b593385874d0354de37486360be325edbf4e5bc19cf346a3154d270849159e01000962f02805918371005b0938e82738d8b395865e0404082c5dde73fdab001005e8e0596390a4f1270ef8d42a020332bc27274000a0660b8ec60e38109877b185711680f51e0c583275656ad1d69426020fe0b02b26503618c0084e486cbf57967804002f02837100481378dc42614b060c9d0d00a098080dcae0ac9c3c0293be353b5934d0354de340ce3361dc52d556000bc0a152199380b9218d8090b4a30c4a2188120d80a194ef0d4ad000660b8323be35028352c0372b984108f00a583274ed268260202b264c0084ef650bf578002f028618324de340e955561572a0b207c30024b12a42d280005482e2d0338cc050547c064781881209007194a408c8f00016080660be32109877b185711680f51e0c5656ad1d694fe0b103618e486d368b5218c183851776f4633c5160c14d4915349d6780400258bc0a118371005b09346a310e955561572a0b207c300242f290b12a42d2806404832028673c0372b8f00a4ed268260202b264c0084ef650bf578352c13685584108fe0b1877150369cb555983850002f02840152468625d9218c03d595e75a5ad5d8404082c5e58b4058538827385874d0355edbf4e5bc46a2d485c25b83e5b5dc53839535243957d2481a378262562a4dd5e3755b26d2e2f8212b01e305472bd442a01d2954b4ea2e545b931d624382e5adcf42db13fda8,
  0x10d4e009d3786ce55f4de098db5f92e0d1316a4e3614004c8bc371384064a268ec87426020372c42b27d8610985911378dd83851218c10191d776f4633c5160c1195d8d6094d9914dd920004c828350bc081520b90c2c96c46a490b90b6c50f6d92e0d13e919315fc004c8bc430dd920080ac9f09c9a618423b21d616444de1b3957d37826376460dcab2d01f2c5544703160e2c485c24fdb65b83e4382e5adcf42db136d7e4b8344c5a947da6001320a0bc0b90c2c96c468625d90191c1d2954b2a5474e836300214f5822fd5b29dff000bc4f8dd9189a3b21d098080dcb10ac9f61842616444de3760e1448630405a93757f4c0345ddc64bdb1488324282e18e1a49d7a43d740648149600001320a0bc081520b90c2c91a366452b032028ec874372acb407cb15511c0c51f710352c0000b8b2468624813661644471a81208e065ab7d48d461a411d5e835a17b57c909a3759420dd814394542c7e0587b9052b900478fc5d8984b3348005c91360853545488d417f1a77f400660ba3a8cc3f01e1e07c20a4377d7e1055a89c00660cc1712a6017c9090156a271d8155f50c1d4fd00078660cc1712a1ee410344532849318e60a060044e96385f3a4003a85c1192b9001821d0f22cd22d8201380e2e4c8134c2225fe000ba128478fdec618425a03d60e38596393b59338587615c44d035478314de374863654ca60b0090be325edbf4e5bc19cf346a3d475c05a83e5bddd54039535b74edb44282e43e3c0c4900900708476050050647b1080c53d25104bf08c922501a24e3a5b5d0405a93757f4c0344be2f465764357305c8035825366290a6280fc553545b59e0100078660ba3a8cc3f01e4c87c024962f23e6f57687d160c0004c8962f028460184393a,
  0x10d4a100108559864716c0be590b5056b9075496a0f8b207d6f708b5558004216c2c121961ae4102d5a83e41d525b5d02c81f4c0342c4a94bd7e0ca343682661dc55bdc22d55637d7d482373921b001320a0bc420dc4013795e4954ca60848e0b0090c6555b5d0435b2405a94c0344be5461644486532ce4e4de5218e510be4d001320a0d42f02442156058dc46a5685182109776f58727d160c02a021193c82726864048ec8746729437288000a0bc4682e18936611000c6550b1036b501615680f4e209d6579ce1628e55f576940de0996b73cff6a0db5f967804000a0bc421563711a0b8624d92f95012194f219c7e460300600545dbd054765da3008249435b2405a95b5af4c0344182d54d574bdcf415ae2c01f5aa4f2d55618e51001320a0d42f1080591a0b8b2486530b507549056b8b207d6a0f8b155d6d741528c16f708b5559300d1208dd2f5f901928da099776f539624df5f5160c0e486d196ec004c8282f1083711a1893794881060053602535d764603045cf10547c000d40591a18e51268ec87426020372c42b27d8610985911838b12193cb3938000a0bc421564682e5a9365d8629402d41daf415515b03e2c01f5bdc22d556001085a8b24864f2b0ec8743202837288300242d299520e955560352a8005591a0b936188b3938304657645cf135825188123648119c7e060050547608007194a408c8f000d4090164682f93530308222601b3156127535432484fa46001322f0c6268dd9303147dc4475a5610423f82c61dec40dad5a03d60e38596393b593385874d0354de374064a486365edbf4e5bc19cf346a49376485b5af2cd52435610bc8f4182d310220880754d274152130d1e0849159e01001320a0d42f0243190824e4b61d34,
  0x1490000253e2689653665094d95e8d75d9260c9180c123719176f51b6f176101380d57b7a57962d37621680f4e209d656ace161125801678040035134390ff990364f5b54ed334302e2601b43d622753231a5d256625adcf42db13fda83545b000094d0f06193e268964be634cd3a0d89806d3d6d49d4c90c0b8c68a90f8f171178000253e2690a2566207cb1550b52ad1c0c4360291f710352c184109839712193cb39802f29064048633b8332b0ec0a4ef651360d5396f0673cd1a97c171e840031574a50948c433002524c96974958a8c74c89c06c994cd6b73d0b6c4ff6a13a0d92e0d13d609315fc004c83e351704d0f06193e268dd984090b4a60c4a25483a0d80a555580d4aa001560c82e2ce60028372ac332b0b407cec0a4b1550ef6511c0c5369111f710352c184109839712193cb39782f9346394400350f0618fe5a824421560591a97c0a0dca20ccac0c0093b0290b4a63bd945483a4da4e555580d4aa000f05591a1882e2ce5e6f11a945380d46287137650ee0a4ed2b032028352c02f865841083785d83971217096e0f96d770172014e0e4d6095516e4d95d10e0b90d584c40894d490c34789206800351343c1863f90a5a8c6250969742c40dad405a65a03d47831595ea475c359e01000fe481839725a3764c26d3705c7a5c83f1000c5d52c55d294252331d2010cc00949325a3e0a49520a430fc553545b5c45e00078660ba3a8cc3f01e4c87c024bc96d5754a362c2584803147dc46104260e380be595b5d04c0344bda8475a53f82c61dec40dad5a03d596393b593385874d0354de574064a5edbf4e5bc19cf346a5659e0100028350bc0910855932058dc9680a0ccaf0dcab608422d01f615c42cd5547831486582c5575483a554a7,
  0x129dff001320a008258bc350dc4010c5b0ff5311a9be48435733724a358254e5bc3657746a6d4002c3fda840da7001320a008258bc484d44be6e07cb155cb3939520e9572a0300242d2382001c251e018014151e43e031554a0412fc232493786c94974f16542f9b0e55f5356e8c758938928de0984315d160c10e0b8dd920639440c00d195d90d5cc172000b170d6094d99acb555987714db5f90b6c56b73d000b0ff6a10369c004c828020962f1213512f46a6d030412fc3f1e49497414014f13c0191e0660482493465290ff6a10b6c56b73c6394400259863512f46816108c64d02f9b01d2954b2a5444ea1f2b81e5ddc62ad4e2b459488320280349d7a43d74064810345d29dff49600001320a008258bc468d99acf0198123c02918cf13b4ac458300ca34465bb3bd94000282f186468644de6a9a0171e840031574a50948c433002524c96998ff990e55f4de098dd9849b4b8ac0793f534af5118727cf1270a80742a02135574db568a55142725cbc96d71178d516cab1603f154292548290ca77fc001e1982e8ea330fc079321f0099a6602c81f0bca42d4ab190120d80a18cee0ccac3b0293bd944d8354e5bc19cf346a5f5adc02c5544703147dc40d4b06104260e5c48667000d44d0f0618fe091084c95605a68290640482e980633b8332b0ec0a4ef651360d5396f0673ccb293d1a97d6b73d2e0d1316a5000b10369c004c8d44d0f0618fe09108558164866797d1b6f0171dd380d42201d37651572a02524021244ee0a43002492068ed2b02d28095494320282f8654e0e43785d4d99551775096c16e0f96b7011c0c51f710352c184109839712169d020b16d741016a5300d12f98cd516c004c8094d0f06193e268fe25a66988940690b6dc93,
  0x19d5199d0af541260c9235e10b5c8d49c56f70925800004c828020962f1219d87a05a321000c0ba120fcbe084912481a2552b5c83f5c5365d46010c572601b0300326d2e02c592b01e0dcae2ad423c0292901d60caf3b4ac2a54d275350ca343bd944fa464d83553ddc3724a4d5875b03e4002c382725adcf3fda840da75bdc261dc50547f2bd504983248d7819cf34e5bc468304667445d753527129dff49600001320a008258bc4852f9d4293be353c5950ce334e2363b4ee0be321881219c7e0600505c7a1000c10c570300302e7326d31310225c52a54d2730d1e0fcbe084912481a2552553839535db545b931d625a83e4382e5b5d0435b24c0344be723858a5d8405e5be194f22d5565bdc20547f42d722bd505edc84983248d783527149600001320a008258bc485199d01b275382652d5d03f2a81e5cc5f2b459000ae5c09a02e738d82f8c8671f818014171e8400315349c3f2f82124492068954ad720fd714d9751804315c9806c0c00c9b4b80b164ac078ab508a4074a95349d4d53e918dc09939624df5f4e409ce3615000b0ff6a0db5f90369ca77fc000a008258bc484142b8e04be729c14d76d6a0f8fe0b16d7410d6c9016a4dd5fd300d12f9b90369d6f708004c828020962f12135271074a9534a55093e0d8aa0793d4d0ad4b89a06c9d4c8c60893b6d0c35810a0b8994d90f6e5700fd500e5734ad4f494c547c9406975180af168938e80c00d195d8172000b170d6094d95dd1a9bca77fc000a008258bc350dc4010c5b1323fd4c9c12e2681b2b01e275322ad42318222901d30d602a5474282e300212653643db92fd5e5c03f540394da155cd2b53d253151f5ddbd2501a5d4602bc5a4583024e3a030034657605c8002c5c358253666b,
  0x19f9219d90b5c8af541376ed036b5877b1680f56579d76101796f9180c1175d57b721260c9235e0d49f56780525800004c828020962f11a102819cc0a00c9b4c40d15cc408842031714a8c34783f2f800020ae100c624e8009ce3614e55f5000b0de098ff6a0db5f8e1629036b5680f56579d67804005dcdc4be7f068954ac932f9720fc3e031714d9751804315c9806c0c00c9b4b80b164ac078ab508a4074a95349d4d4a77fc00020962b8404fe7e07cb5564b154556969040b5096c16e0f8b35556b76d1e0c54c9c11d694fe0b1036b5680f5658e4e161d340d57b6fd396f11a9f02d2382001c251e018014151e43e03107488412fc2324894068938e9378dd6d741016a5300d12f9ec4315cdd9200c00d195d90d5cc172000b170d6095219d8d99dd67804004c828020962f0d49f65a425b055ca85b83e0c0095addb0be4d5322d001320a0962f12035016460dc5b1360902c46a7c0f5658e5696b4e161d020b1340d5019297b6fd396f11a9e93786d516e4c7588e55f50e0b8de0990b6c4ff6a0db5f8dd92167804004c828258bc480d40590c460424be7b07cb155cb554cb3939520e908969572a0300242d2382001c251e018014151e43e031554a0412fc2324894068934914c9e42f9e1356e863945160c13786ce55f4de098db5f8004c828258bc480d405918370424bcc65411a9e9dc5b22d5383900028258bc48118541364694c9e5dc5b21953839535242481a254bf1000c0fc79050050dcb10647861a6c0924d00096480d4058424bcc65411a4d02f9e26b46d77001320a008258bc3667700c0d15c0b9cc420309b4c4411e8c4088168e9714a8c34783f2f892068954954e0e54d76d516e4c75896a0f90e0b96d7410d6c9016a4dd5fd300d12f,
  0x162576101380d5796f9376ec004d17a38919a1c1e2ad4e2b459488320280349d7a0345d49600000082b8d9a183e5addb5bdb0530394202d4155153d2541d222c01f2501a2d4ab24c910d80a082320d4a1545b90ba380ccaf4382e60842435b2615c45b5c12cd554c034478314bda8475a53f82c61dec40dad5a03d596393b593385874d0354de374064a3768405e834e5bc19cf346a825edc84983248d7842d723527d486764960059e010002802132258bca16353b8290ce333c4ae2d4ab0da120be3254d27084913b49a2481a60e5c09808254bf5adcf3fda80ac9953db81027e4b83430021432484fa464c57f2fd5b486762bd504983248d783527d19cf346a8205e8349600001320a008258bc376846c16e0f9080b56b76d055454c0e4b007d4f49507488b52ac940683602893a0035285516e4c75882e8e0332bd0e0b9821090d6c9857116d704b3555300d11e0c52f6a11d694fe0b1877b1036b5680f5658e4e161d340d5378dd01928ed3b8dd918620493f9f8651f4411e9219d90b5c8af5417b721260c9235e0d49f4673cd396f11aa096780525800004c828020962f017a0e7f376484b834435b84c5a953a124002c5adc03fda54703147dc4610420dca260e380c0093b4ee0b4a30be32188120849119c7e2481a06005254bf05c7a1028161dec40dad5a03d595e75d8405e5be194f246030486760547f45d755edc84983248d783527d59e0149600001320a008258bc46a82954633b830024ec0a42d298ef2b5520e82f9643402957564372acb407cb1545040b5096c16e0f96b76d4c0e5554a14f495074889406893a00f12702a020332bc272758210985710b35551e0c5516e4c75891d6950e0b8fe0b16d7410d6c9016a5300d12f9fcdd9193f,
  0x14dd0c0b9720fd0f6e575181500e40c00d4f7700b1596c85c40031714a94d490c34783f2f89206895a34b52ac36028352c1841098397121a38332b0ec0a4ef3bc2f29064a211a0c119a1d7b720431ec251e1260c818015235e1175d4151fcd4a30994cd6b73d0b6c4ff6a13a0d92e0d13d609315fce35f125800004c808259343c1864f8d8058dda3c2231d32315612701b4302e26d3743db95c83f5d4600300302c56540391000c5c52a5352430d1e0fcbe2481a2568d53ddc5b03e5bdc22d556000082590a5a898090420b8324868e07cb155cb3981520e9572a0300242d2382001d554a023248000902e0c8b42568d9a1575650954cb4a2c251e018014151e43e030412fc94974c75884315d0e0b80c00d0d5cc0b170d6094ff6a10b6c56b73c004c808259343c186360164bcd4a301f2c5572ce605483a0ccac55ca83b0290c0093bcef0bca41928846a8a555280b48e080070947806005054790f80c104bf08c922525d5adcf42db13fda8000964d0f0618164bcd4108c62d28b07cb155cb3979520e9572a0300242f9b063945554a02d2382001c251e018014151e43e030412fc23248949756b73d0b6c4ff6a000259343c1860592f35042318b446a8a04867294633b830024ec0a42d298ef2b5520e82f96434028332bd57564372ad82108b407d85710b3554b15451e0c5040b521709096c16e0f91d6956b76cfe0b14c0e5554a107489036b54f4949406893a01516e4c75890e0b96d7410d6c9300d1680f52f9fd6579d01614dd5f176100e2a1d796f9180c11ba217b721260c9235e1175d50b5c8d4094d7200651f4411e8d9a196780525800004c808259343c1862b817a24293bd943b4ee4d835188124e5bc19cf3001343c06446e8809ce1628e5,
  0x12568d10c7b09478060050547f3528c42db12d4ab0d80a0d4b06104200132020964d0f06193e360164802e0c9824be970f96b76d6f6c14c0e5080b54f495074890554494068b007c93244b52ac208c8360282e8e0332bd8210985710b35551e0c51d694fe0b1036b4352b5680f4ee0a56579ced3b976100620497b721796f8653c9516e4671f9260c9180c10e0b818015235e1175d50b5c8151fcd4a556d7410d6c9016a5300d12fa4d21a48e55f4de098dda3cdb56817a24d9a18af5113f534a8074a55158727cf12702a0202725d35574bca156780525800a77fc004c8280209646a960242d238312a02001d569a02f934251e018014151e43e030412fc2324894068934914ca51096c16e0f96b7011c0c51f7104315d841080c00d839700b17063944ff990d6094004c808259343c18636016391204696c352952b0ec0a432028ef6503785d368ac352c18410800258f0619204696c18982532941017b721796f9260c9180c1235e1175d4d4a31779fd25800004c808259343c186360163711a4be930b90f6e50d6d5500e53c0d94d4913b4cc9206898a3895a34431ec251e0180154f770151fd6c0f8d4a316b73d0b6c52e0d1316a5000b0ff610332b0e009cec0a4e3620ef3bc2f291360d464a21396f11aa456f7090369cb5558004c808259343c1864f8d8058e4486928d4338cc2f8c95349c21244ee0a492068ed3b895494620494e0e4653c9516e4671f9180c10e0b818015175d50b5c8151fd4d76cd49916a0f8fe0b16d7410d6c9016a5300d12fa40b55590369d6f708004c808259343c186360163912146a917217aa1d260c9180c0e3615235e1175d5000b0d4a30ff6a125800004c808259343c186360164091a4be904c8c60889c06cc55849b,
  0x1a78db5f8004c8c646cae2f12fa849c3c2880a8084d55d09c97000281911b2f6a0084c1a74004c8c62b8da2f8bca7c2738d8b385873957d5e0404d035378265de7f4dd5e3755b4e5bc5edbf36d7e0011b4bcbfa792e2b01e26a4c2ad42370262901d37d5c2a54729dff00132318ae368bc3069d960b12a5200c4320291f710352c184109838e0ed3b8620486729437288300242f9651d694fe0b1877b1036b5680f56579d761017b721796f9260c9180c1235e1175d4d4094d9a6d6d7410d6c9016a5300d12fa68c74810948d574a5754b0651f4d72002d2382001c231dc2524c96a616780525800004c8280201746a9c06c9b4c4994d8c4089700fcc35817317c9d4bd0a0b80a00caea190f5d00d17400020c65d10c3669b508aa078a4074ad4b8a95349a9313e918bd57534a1ce35f0dc9fd761017b720af541796f9260c9180c1235e1175d4d4094d9a64c748096a60651f4d7200a77fd25800004c828020174692fa681218cf119cf0458303c029465bb3bd943b49a4d835098084e55f0ac994d6023002138d7c2fd5b3702637d834f8364ed4b2f5452901d5ddc64f5b52a544488324302e2ba8649d7a43d7436d7e42db129dff4960000028020644692f3669900c0b1700d15cd609442030d51fc3f1e414014191e024a34412fc94068934914c85d6d741300d12fa5cb52ac36028352c18410983970ff610332b0e009cec0a4e3620ef3bc2f291360d464a21396f11aa5921a48e55f4de098dda3c17a24d9a193f534af5118727cf1270a80742a02135574db568a55142725cbca14a77fc00020284c896a601b26533275324e836318224f5b53156126d374302e5c83f43db95d460540390300353ddc02c565b2171000c5c52a5352430d1e0fcbe2481a,
  0x19712169d020b0b3980ff610332b0e009cec0a4e3620e55f58727cf1270ef3bc2f291360d4de0982a02064a8135574db5682725cbcaa57b6fd396f0673cd1aa9cd4aa16d741016a4dd5fd300d12fa98000a0243190855932058aeaa95754a362c2584803147dc46104260e380be59475a53f82c61dec40dad5a03d596393b593385874d0354de5759e01001320a108558dc4016c199385e8bcaa6643fa683957d61c9f3c49c378260a8084d55d36d5a09c972f25a0015642024370160a132352a8960b12a5200c4320291f710352c18410837289838e0300242f9651d694fe0b1877b1036b5680f56579ced3b82d28d76100620497b721796f8653c8671f9260c9180c018015235e1175d4151fd6780525800000a108558164016c468d5a9c1f2c5542d4ab470310d80a47dc40d4b06104260e5c4864f2ce600ccac3b02961c9f3c49c3bcef0bca40a808192a009c972f2a146aa55adcf3fda8001320a02431908558162b92fa997c3727f38a875d8405edc85e5be498324603048d7845d753525f61c9f3c49c0a8084d55d09c972f2a43fda85adcf49600001320a02431908558162b92f46aa51017b721796f9260c9180c1235e1175d4d4969779fcdd56cbea7cdb5f925800004c828090c642156058ae4bd1a2f2a401419204151e4d80943e030d55e0d717041159220c80a00d275400d169258000002042058afa8e582c4a9480310c80a47dc40d4b0610420dca260e380c0090be59475a53f82c61dec40dad5a03d59639385874d0354de575b5d0405a93757f4c0344bea12f6a02bd504983248d783b4ee35025188125edbf4e5bc3657719cf346a9c0b48e0800735c801947d08c770949331d204252355d2925a9859e0149600001320a00805ea2a7cbf,
  0x105c5003c8533c532184e0381c0184d3081b220460345cae045328e60a0ebae52badc571258913c1f235997c83d2dc493244b340860608b444e94f549500a0070a34ecbaacc9f130897f80000c821519f332ba08ccb5b4c958d8a10d280cd8d6492d63c00620cc4a8ebae411184ea17cc54b0331180d4a58d114ca000484a85c39eb81159578597399580ec580415d4085b38478ad97d5a4c808d5b728cb59000159980f1483312badc41605e05fd0d5703b1f0161fd08565001ecfd348241d015345701dd04642b533df8000560f1485697c1e2b60547540c773818e11058041937685b3914a0e147ad0001583c52078642b5050733f0712cd921103a02d8f760392ec6f7dc000f19051eb4080b94e8b731ca007044034a34f849330eaac8478fc5d2204b2081a0181d2185203c51370f80acfb680e96458a10d8d5b92d594ccac49f1318913c1f234fd6900000c821519f2eab30cd296352b900e60a0004b0e8170463aab20181b8841d2185f3a45203d2a83c513704531cf80acb6080fb680b94e98a10ca00718d648a34f8eaabd8913c1f234fd691997c87d83079ac0571259182d4bab89f1303b8280000c821519f2e8ccac4e3522ad1601064d0516ce1000560e94a1e6b08307c90c1f234fd691997c8002099f2e990330ea1e2af080b94e8b72d4a00703802ca35043d2f43b82800278ba52eae7618e111460e19182c000e9925214aab6ab026690a49520a431f60c6460b0ee0a4cdd407c8d3f5a13356e3ad3e2ed3b664e752ce41e4e167846630432881c168106745362c502844d1644a15c4927c4c6244f66c5200003016acaa8afa8c17a89574a50948cc7480433002524c96a6000020284caab07cb1550b52ad1c0c4360291f710352c18410983,
  0x1398283aeb90018807048128e83312ab1c2839eb83aeb9174eb4aeb76504515c496244f000036583c120e8520cc662c60547540077381580ec580415d78c5b39d5b729981152a0cd953ad293a05cb10e96458a10d8d5b92d594ccb0879ac14bab83b828571249f1318913c1d231977c40000c82674bab140607c8a06e211801117cc51180d114c72d8202e53a2801c28d3e124cc3aac30009e070ba4b0e8172c42281e018600441b8845f3144532846ac8e60a000070ba4b0e8170eab0da1630433f02b62d6d3e59c3282357a0d325695f0415fddf6050e5683b1f816565001ecfd1d0151dce016010575e316ce7662c16244f3eda31f60c6460b1e6b052eae27c4c0ee0a15c49000032099d2e8ccb0a2106806114c707c8a2d820180112e53a17ce92801c4aab928d3e3aac0174eb650456244f0748c65df11f60c6460b1e6b052eae27c4c0ee0a15c49000032099d2e8cc662c12281e018600441b8845f3a52aafc45328e60a0c808ce9644cb5b58a10d8d684fcaf81d230fb68c5d3ad94115977c40062082674ba1e07c331983aac00587f4387b905808395f5997d5a4001e07c33198170c94aabf0587f4387b905808392b3a45e0457d834612295f6701e90cf80ac00208fa2e8781f0cc6605c3a8fcaf97034024642b534d081e4ff1f8161f50a50837515d769047685ed1ed0c5f0415fddf56abc68de55803c57d9c3e02b3eda0628436356e6056b58d68332ba525402801c28d3b0f4b72eab3665f23f5a415c4927c4c6244f33df8505fc000032085467ebd1159578597399580ec580415d4085b38478aec00159980f1486895aaf10a508371f016515d71fd086904734824685ed1ed0c345705f2b6642b5505fc33df8000560f1486895a1e2bb34c80,
  0x14a5c9670465603b67df2575e3184ed662bc56ddf5f8415f6ce68de55803c57d9c3e02b3eda0628436356e6056b58d684b565332d31fecd525402801c28d3b124c90f4b72ead112ccd200173f4de214d5152cf15c4927c4c6244f66c520000320ad4b241d231973999c118580419f7c85b39d98b48571259b1484b3348005c8535454b3c3d2dc49324e94f549500a0070a34ecbab449f1300000c82332d3779588217cad85cae079384e60a05a040ebae55b788593992badd96b18571258913c3d2dc49324e94f549500a0070a34ec9f1300000cbb33198b4991628433a2b26356e4b565332af3aed0678461e6b06460b11e3f17626676c552eae0ee0a15c4927c4c6244f66c5207c8712ccd20017214d5152cf00003208bab44202e53a2dcc72801c1100d28d3e124cc0009e2e8463aed00cd297252b3a5580ec5e0455d78c613b598af15b77d7e1057db387fb35a3b308fb2d815ad635a12d594ccb245db2149500e94f44b340a007086060a34ec8b444493243d2dcbab15977c41d2319c1199faf4571249f1319b148897f80000c82152cf0dd4575d43429a411c7c059a17b47b431417f0006887e5f6ce5c0d009190ad4d3420793fccf7e0001583c5207fb34192451d235186a8485783c6a5f4585e569dfd00162239a3b3017214f6204d31b0131400f1acf814cd71a5f6000821508fb2cd7238191480f2451d23518144856a8485783c068066a5f4585e507c8468abc1380e56dca134c24aab811ab239828176c869dfd000561501c0f048128e85212c589983aaca0445f3a4613b52ab1d98b198913c5db200000c1c6583c1204a3a148332c90384d3084f210460341e018453101b22000070481285db20841380e07806134c206c881180d172b8114ca,
  0x107c841380e12cd02181822d112eadd3e4dc06c851400f154db3602535ed93545b022ab6244f66c520a495134ce14cd420ad4225fe000034cade0587b4307f42d7c105440dd7f7b943759a211da17915e0f1815ad635a0ccb707d83079ac19182d4bab83b828571249f13161465a57d5aa121a94708e0648d3585003c5536cd8094d7b64d516c08aac2925453350913e46c04c6b3d482b51417f1a77f4697d80000d322eaddb69997c99e1199d68cfa0acfdb6d8913d9b148f9371614648e0648d3585003c5536cd8094d7b64d516c08aac2925453350913e46c04c6b3d482b507d8319182c79ac14bab89f1303b82857124697d80000d322e8ccb702332d6d32566628435783c635a158d9e00188580cc3f6db10d8b6818d648fa0acea9a4fd6901f2340062132024f82e8781f0cc6619fb6a6626d2e3fe642b01e3957d4fd4d2bd4461c9f3c49c378262a01d0a8084d55d36d5a2954509c972f2d725ed83757f4c0344bed62ac583545b022ab29dff000284c8d7b66a855d2942523094933545b022ab05c803757f4c0344bed6000284c8d725ed87b186109680f5838e1658e4ed64ce161d85711340d51e0c5378dd218d9532982c0251d700312416a0f82401c2f8c96f7757b6fd396f0673cc211d9500e51a8f4140154d6dd3b6d0191ed0a0b8420310f8f14f494412fc2324894068938e83f15408aac172010d5cd195d8dd5fd016a56d741300d12fb5967804000a13235cbc25ad79a1574a50948c2524c969758727cf12702a021355742725cbcb54958f0c75890e0b96b73d0b6c4ff6a0d516c08aac172010d5cc000a13235d2fb5aa855d29425230949325a2f376483545b022ab05c804357346576000284c8d74bcbcb541117ce9176c84a8330748c,
  0x1ba4cb3a0281180d39d90114c1620431280e62c50635a113ccf010023f2432101701c4b124c607c8a204d316810180111400f164e617c8914c861348365845072e6655f066846676e71f60c6460b52eae0ee0a67ee500ee4000ba3308266054158782785c3aae84f4a0070e80a0a3138e76400600988b000514c7d8319182d4bab83b82803b90002e8cc209981e09e3a99db9c1117cec1848a6584507806655f006c8b001981701c66ee6070a1134a34f804008eaabc071519182d4bab83b82803b90002e8cc208782799fb94334a5c94ace95603b17811575e3184ed662bc56ddf5f8415f6ce1fecd176c85254012cd02801c2181828d3b22d11124c90f4b72eae36056b4b565332e20748c68dd6670465083767dd4515ce4cade66c5227c4c15c49225fe505fc00003b90151dce01d500160105603b575e316ce756dca660454a833654eb4a4e81e6b0172c452eae0ee0a15c4927c4c0748c65df16704667dd44cade66c524b5653a591628436356e332e26244f000032eae3b2549500e94f4a0070a34ec3d2dcbab844930c4e0384b2081a0181f21c5403c51b7c9f1304d3385335082b501d231977c59c1199f75132b799b1480000cccb890e602041f816565001ecfd1d0151dce01601016ce7662e04ae403aed011e3f1e6b052eae0ee0a15c4927c4c1f50a68dd650837515ce12c82174880680607c870748c57d9c3e02b3f4de1500f146df14cd420ad43eda36704667dd44cade66c52505fc00003330bab84161fd0e1ee416020e5f60d0007c3305c578784a998b82db585193f02b238193e4dc234d66244f244f91b0131acf520ad43eda36704667dd44cade66c521a5f60000333051b7c436356e62da0332d23e82b665f23f5a4678466748c07006,
  0x11055e0f17f5a96159cca08cc95b18810da3b318d685636797d778fc0ad58820f96898b6452b6399a118e80a19d7c4eb3319611448034fbba9953ac453105cbc59fbb047320b8081474fce74f0b74e49ebac8fb2c002e8cc20998150561e2f2644e80a18a10cebae589bc12badc3d2f54a0e14938c580418d1445b12c060080514d9c1199bb981dbbc8fb2c03b90003308266054158e6518466785cbc567582ee328233e59f3256c4aeb70f4bd52838524e31601016c4b018020145300ee4000cc6608e159461719d626f00384b3044f33c440348405c493188134c600445003c5f224532184d20c00208541185c076efb397c9087fb35817bc3d2f5a411d4a0e1a17914938d5e0f1a3b3058041636785b12cfc0ac06008fb68c0514c03b900033198238565185c4a8f85819dbb88a07a43180111f60c17c896460b072e652ce46684616810674531644a010023f5a101c510ee0a00ee4000ba33082660561e19e170ea636ed0384f33c4d20c8405c1c0188134c1b2145003c53374fa0acf967c4b3058810c440358d64849330eaabd9182d4b3905a0418b1405912804008fd6901f234071503b82803b90002e8cc20854158781199fbb1ef6904760041685e45f5de5783c562085fd6a585674ad64328233256c6204368ecc635a158d9e3f02b3eeea62c50010023e5a201c4b6684616810675f1164e665845654eb172e967ee523ecb00ee4000ba33082660541587827aeb7797c10558821817bd7f5a92b591a411cca08da1790c95995e0f1a3b3163468900648d3585003d616745337400331981508e174fbba84565ce6655f0160106684616c4b6748c01802072c40144d3a4cb2801c11ad04b58f28d3e3aae867ee500ee4000ba3308266054158782785c,
  0x11e2fd0344933047320ea0a0b8080e74f0b74e49ebdca313806008e9644051418a10d895b0c808ccbbd9a3b318d68563678fc0acf9becfbba8453101b2205cbe99d7c596115953954738856bcc8fb2c03b90002e8cc20998152fc0181f2341d2199e1185203d9b68851370001519c068f9bec5401802678460145066ee662843076ef6359211cc83a8282e02039d3c2dd3927af96256c57d66320233a58e32d644b4ea4aa271801123ecb51ce217cec675f15f5de5603b575021e2f856de265845654e515af300ee4000ba3308266054172fa674fa0ad600f0fd685634698c10c900658b140f93708d358040085003c0713853218a2bdc1cb1003b90002e854239461712c3a15e6209ebe40d124cc11cc83a8282e02039d3c2dd3927af728c4e018023a59101450628436256c3202332ef668ecc635a158d9e3f02b3eeea114c4172f53e5a26684667ef4645041d81523ecb1d4df51ce2675f165845654e515af300ee4000ba33082660541e2f8501480e0a00714bab8002e9462889ebddef6904760041685e45f5de5783c562085fd6a585674ad640019817562688cbbd843635a16259062c503f24339828010023ad3e01c4e2881c285405203852eae27d392d8203a4cb2e4c811aef07c8a072e61801151ce217cec1f4fe6684667ef4645041d8151d4df675f165845654e515af300ee4000ba33082660541e05cbd485068061400f076ef14cdd174c43e82b1100d3e59f11cc8620432e02062c5063592124cc2dd39010023aaaf27ae53f5a407c8d01c5400ee4000ba33082150786419fbd2f111cc8174eb67c542e020650450180251d3f39d3c2dd3965ce60144a27aae1601052ab016ce11e2f20ee0a00ee4000ba330826605415af311da57bda179180,
  0x1105817bd7f5a9a411cca08da1790c95995e0f1a3b3163468900648d3585003d616745337400330542397c3ef075a57c104c808d7f77d81438cb5b55a0ec7e0598a10d594007b3f58d1447405406008773800512803b90003315c1e07c62059c180201c540144a678461601066df015ce56504565de256b03675a34ad643e82b328233e59f3256c623003ab045750216ce11e30251d3f39d3c27afe1762611e3f12ccd200173f4de214d507c87152fc00ee4000cc2e882663050acfb68cf967d9c1198810d9f1518d1440600805128580419b7c05739594115977895ac0d8b644e80a12b90003b9000331983f046170e61695c3ab04779580ed7c89c00331981715c4a95ac0c4666df067c54650450180265ce60144a1601016ce415cdf52a0b1d0156420c1dcfe1f301675a34ad643e82b328233e59f3256c623003aaff0ee0a244d83f4de1762612ccd20017214d507c87152fc51d3f27afe00ee4000ba3308266078c09f56a848690476a51c68dd62381950837685e4235185150b57ae01f8161ee4169dfd505fc000cc66090170784a87cc04bd0f2b752838524e31601015ce56504565df16704666da267c5416c4b3e02b018023eda0014504aab9628436359200ee4000cc660fc518eb623000acfb68cf967d9c1198810d9b7c19f1518d14594114060099739805128580405b3905737d4a82c7405590830773f98b6447c90ce80a03b8281f21cfd37854bf0e74f09ebf803b90002e8cc209981e0eabfdde5603b5f22756de265845654e515ab0575021e2fd4ae403aed052eae0ee0a11e3f1762612ccd20017214d507c87152fc000ba330826609ebfa0c1f24307c873f4de3aed011e3f12ccd20017214d5152fc6460b52eae0ee0a000ba330826609e,
  0x13899182d46bdd4bab89f4f0e60a0e96458a10cebae58967d8d144a3138f80ac06008fb68c0514d9c1199b22c1a0192b3a41d2245e0445d8984b3348005cfd378853541f21c54c383b8285b39c613b55d78d9f7c998c1403b90002e8cc20878c3f086256c27d39320232d82032d642e4c84a8331180d4a4e8114c41701117f0d4b58f124cc3ab0c23ecb184ed66305000ba330821e054c3acd1face0f4bd5f04152838605ef524e36904716010685e415cdf5783c68ecc1d01558d9e1dd015fd6a585673f02b5683b328233ef0b565c93e59f3256c51d3f4a033622b927ad04ace911cc516ce7575e34b58f3ab0c000ba331991e0542385fc3438524e352dda160106484463d0315cdf645701d015340241dd0134d085683b1face565de5f041605ef69047685e45783c68ecc58d9e3f02b3ef0b5fd6a58567328233e59f3256c6204362d913a02851d3f39d3c27b0916ce7575e36370a33df8000ba331991e054238eac30bd0f2cd52838524e3160101face15cdf68ecc1d01558d1a1dd01240195683b234d6565de1400f5f30714cdd16ce7575e3000cc664781508e518fbc2dde5603b5f30756d013e82b1d8153e5a21d4df6684615810674531644a010023f5a101c5116ce7575e367df200ee4000cc664781508e6370a791a011d5e0f1a3b3163679a57bcfc0ad80104fbc1d7d779580ed5b404760547537c56040591280400807138a2070a14f57f5a96159ce80a0ca08cf967ce7640c95b188c205b39d5d78c03b90002e8cc664781508e3a89ec242b3f5a13ef073e5a266846630436745362c505f5de010025603b01c4e56d0128af71d81551ce21d4df158101670616ce7575e367df21f60c6460b52eae0ee0a00ee4000ba331991e0542389e62308,
  0x10d4e0c60df601036a8004ccd92f1344db1f0f5656ad697b186108fe0b185711016991ec751d7016ac70673c0372b8f00a583274ed268260202b264c0084bf579036a96f74567804000a1332f02e3b82025937c79c561a34480310cf1b4e55f300212fd5e000285b8bc0b820259371991c47b1d7714e8496c0f8005b82e08096608365ab1c6bd6c0f9060b56b7010954d1c0c4b48cd218d95349d0548492068952482201c25240300242d280000a16e2f02e080964e06647833c6d8538a024002c4d3183fe154df193857b368263771737d8040daa46d775ddc64883249d7a49600000284ccd92f064c68f03c029198123b49a18cf1098080ac9f4583061a6a465bb3bd9400028468bc19137c6585388274002c395893fe154e03546d775ddc64883249d7a4960000102364e04d136c601218cf119cf0458303c029465bb3bd943b49a4d835098084e55f0ac994d6023002138d7c2fd5b46d775ddc64883249d7a4960000028364bc190ddc5eab026da4cdd40a49520b15000ba330f81e1886607c67f1667cf80ad88c4cfb68d9c1199b22c1a0181d2245e0445d8984b3348005cfd378853541f21c54c519f7c8613b598c14002e8cc20b157bda411d80105a17917db395e0f1a3b31636797f5a96159cfc0acca08cf967cc95b188c4cfbc408fb2c7f3fc78c3c002e8cc20854c502b3e5a23f5a166846630436745362c500100201f1267df26630500ee4000ba330823e988c4c11174c417ce91100d4aab9124cc11cc83a8282e02039d3c2dd3927b113a591628436345128c4e184ed663051e30f000ba3308262007c48e215ab051af752eae0ee0a000ba1e4a227b114689006562b308d359a2b385003d7cc1c53374003307e1508e3ef10c18580407d83057,
  0x109cdd56ce3614be085000b0e5624c1264ff855380d42a021776f53564c27269160c0ec0a51b3ccf13c0df601036a8000a133460bc3b93619f330c521c851f7102f9658410987cc51d7016a0f96d7714e0e5574a5514990948c96cc0673c0f00a583274ed268260213957c2b264c0084bf579036a96f744000a1330f816530bc3b937cc82c3fdab405a65932d478315a5ec485c50010247187cc71e0be320872f19cf03c0293b49a098080ac99300212fd5e000284cc3e058bc3b93725b30030412fc431ec940681801493244151d8000f81625821cbc4869dfd001aa6a32e0f567804005a164cb437505fc0014450b2c0c9258000049922cac2f445fb0011444b2a090cf7e000348d0ca41d29dff000a829328060897f80022886c9c141bdf7000721c32604c697d8001b06ac940200ee400006013240c52193d1d6951f704b3978fe97d6c0f82f934639456b76c171e94c0e440031574a5514990948c433002524c9606893478c20894f6e0c5584c74c90c0b89c06c959890b6d0994cc9b4b93a0d8ac0793d6093f534af5118727cf1270dc098a80742a020db568a55142725cbcc891b5dcdf6010f6cd6f7443f154ab16171178a77fc000a0d44cc09367230f5697b1656ad86108fe0b185711016991e0c521c851d7016a0f96d7714e0e54d6dd0a0b90dc80673c0f00a53b52d83274ed2689b4dca407426021720fd3957ca951c2b265754b1514990948cc7480c008496c78bf57936c7d356e8211d9160c014015193c8ef3bc2f290171f464c69036a90f6cd6f744192051b5dd67804a77fc000a1335c0d92f32255cb0961528d8000a0bc0b9084e0665b121c841b27535265304f836308224f5b531561000c62693a4372056cbe084dc098c157cdb5ed38,
  0x15d0c24e895d071e4db3708476464f23bcef050051931a46d7706481000284ccbc0b816258d9d00253671a35c801947d00028351332f017cfc364f5344fe7e26b3b104bf2501a24c910823219cf346b374df3d25f3c535b74edb430d605d4602bc5a4282e03003465764357305c8002c5c358253671a194a443db30273a00028351332f02fcf81e2b52e2ad4226b3b293282501a2a54724cbe300210fb303bd942fd5e000284ccbc058ae5d0c225937cf65961f31475c05a83e5b5dc5383955d29545264252340daa5bdd1001330bd4c25f3c06c994d89d4c9700fcc6089734acc547c005d0c226895cec364f5824fd4d370262a32836d5a295452f3394edb44282e43573358253672337d8043db300028351330273a7111e0c58410921c85838e02f96587cc51d7016a0f96d7714e0e5574a5514990948c96ce02d28c62049396f0673cd1acdcedcd137650653bceecd9036a96f7443f15417201195d94d6dd0a0b90d5ccd6094d9c8d0f6cc000a0d44cc092f3390243128836cd42f8c821cbc000a1330f8162f0ec199380b096ce17b36826380273755b38d852f8214002c395893055f3fe154e0355ddbd4d5ba4583037d8040daa00133460bc4d91acdc3147dc448721610420be5961f31475c05a83e5b5dc5383955d29545264252360c9d25b35098084e5950dcae0ac9c3c0293b73419f334df3240daa5bdd10fc5505c8046576535b74282e43573358253672343db30002835133024bc3bb36c6c320291f710352c18410987cc51d7016ac71838e02f8c821cbd036a96f744000a1330f8162f0663b0364e096cd4273857b38d85368264002c3755b3fe642f82139589304994e0350a8084d59309c9a37d8040daa00028351332f1363b7345ecda098e0,
  0x151d3f664ed27ad0180113aa4017ce94aac7124c33a5911380e11e3f628436259f1748812c82634513e02b0680601b243eda30748c01453134ce07c873f4de1500f144d93534b0a49514cd420b15000ba3319dd312e26a612b01e4fd4d2bd4461c9f3c49c2a3280a8082954509c972f34a4d60238d7c373475ddc648b2b49d7a46d77360255c45e2ac580fc5535ed9022ab4cf45000283534b4dd720fc9a931754b0c7480968a57117808aacd8094d7b6533d14dcd1c000a0d42f34ab69997c87dd219e1185912804c90071458c10d9d68d8b680fa0acfdb6c3b828f9371614648e0648d358913e46cc946b3d408aad9b7492e0d1315fcdcd1d33d14d53642925482c54002e8cc14478623490405b3905737d4a82c7405590830773f8000e8781607dd226626d2e3fe642b01e3957d4fd4d2bd4461c9f3c49c378262a3280a8084d55d36d5a2954509c972f22925f462ac58022ab3602535ed94cf4500028350dcd1c7a05aa81000c55d294252310cc0094930fc55022ab4cf4500028350dc25f460b90d5cd0b6d0d60953a0d8d9a193d6093f534af510dc098a8ca0db568a5514bcd1009ce90f6ccdf600000a0d44cf457111e0c58410921c85838e1396f0673cd1acdcedcd1378d033d0d87cc51d7016a0f96d7714e0e54d6dd0a0b9195d90d5ccd6094d9a18afa8d514990948c4330096d0817cfc2fcf9036a90f6cd6f74409ce8000a0d44ccbcd11c447831610424865860caf2c4a9001085b11c61833d0c293be353c4ae0cca00db350b3380fcbe2481a257414e5bc19cf346b373b7344df3d4edb430d605d4602bc5a4282e03003465764357302c5c358253674043db30273a0bf3e05f3f00028351332f096d08364f5344fe7e26b3b104bf00008258ae,
  0x14302e5edc85bdd143db337d8049b2b4caab48d7845d7542d720245b3534b00028d58be0f80c2481a1075310c7b0600505c7d192a0468304668738d7c3702636d5a37d804caab0245b5edc849b2b48d784d55d45d752f3520547f3534b257540002825b550c51f7051d70d6c0f9821096b6b9852c1040b434029215590954c372acb4a35074896f7458727c2f290251e018014171f4151fc332b0ec0a4ef3bc64a811a0c119a1ce35f0dc098db568df60132aac0916d7b72126cad235e135575175d4d4d2cf12702a0202725cbcd48000a095d501b2753226d37318225c83f5c52a30d1e5d4602481a03003254bf02c5631561265334e8364fd4d2a328295452f3524f5b54302e43db34caab0245b42d723534b0002825841d4d2031b2025b5126d2e2b01e4ed4b2ad42293282a54d4fb4d2bd5049b2b48d784302e43db34caab0245b42d723534b000282f352d0d87cc56d6bd1d701060b56ac710954c372acb48cc328d4ee0a4f1d41838e0edd3c2f8c937cf55349d05484c347821244671f97518092068180140c00c952fc171e80b158409f8151fd175d5036a96f74532aac0916caf54126cad235e0d4d2d3ed34000a0bc25b51cd539654372b83f2f8edd3d37cf5751800c00c0b158c347892068952fd32aac671f818014171e8409f93ed34af54126cad235e00916c151fd175d4d4d2c000a0bc258f1d403046dbc464f24e035190124d59318cee00116199363b74f0a4ef8d4f12b83328036cd42cce0ed268260213957c2b26532aac3f2f82f8c82124492068952fc671f818014151fc171e8409f93ed34af54126cad235e00916cd4d2c000a0bc258c1d3981368264e8363764637d804f5b54302e43db34caab0245b42d723534b000282f13ed3700,
  0x1528382e02051d3f2dd39124cc27b5d3a8283a761524e31dce01601015f60575e3184ed6635f28c4e16c4b01b2465df1014536704667da43f02b3e59f39d906204362f5e3ecdd074864b5656056b6356e3331520f57000ba6899a14f62b397c1047fb357f77c3d2f55a0ed4a0e159725474fd280cc9e0712b638a14f52d595815ac00335a22895c159483a761b387f3fd7c104780557f77c774055a0ed59725280cd2b638e8d707537d2d595815acccc5483d5c002e9a22886057057d80415fddf5f6ce56abc1fecd0f4bd5283851d3f524e32781c160102853d15ce53a35b650456056b3331520f57000ba6881c6585a28998d7dc95603b4a03356ddf4ace95f841178115f6ce174c41fecd1100d0f4bd124cc11cc8528383a8282e02051d3f39d3c2dd3927b5d524e31dce01601015f5c575e3184ed6635b65df16704667c5428c4e16c4b01b243a591014504b5656056b3331520f57000ba6899a0718bd79ca5683b4a833565004a4e81d015172c41e7114b5653331520f57000ba070e82895c1d89ed76ce1fcff5f0411e0155fddf1dd015683b565c94a0334ace917811174c41100d124cc11cc83a8282e02039d3c2dd3927af751ce21d4df4b5656056b3331520f57000ba688e82886057057d70415fddf5f6ce56abc1fecd0f4bd5283851d3f524e327ac416010174eb15ce5650454b5656056b3331520f57000ba6881c3a05a65998d6c9e0a35600185d689b0a356000efd64980a356000bfd60950a35600083d5c0a0d4b00dcab610422d01f60dc32c551470314102d47dc141daf5b03e4864f5addb2ce605303955d29545264252325b550ccac3b0293bcef0bca4192a0468304668738d7c61c9f3c49c370260a8084d55d36d5a09c972f35253db8,
  0x112ccd20017214d507c8720f57000ba15531dbf6c1f016565de1ed0c0003a1f9981617ddb84666df067c546504501b2465ce60144a0019c66059db44565de2654e55683b158105750216ce11e3480003a661581f458db00606c8b07489668461781167df2184ed0001e1719c6676b04059380573887605546bdc79c44a31385b12c06c909fda005d9c453044a0384f33c8405c8134c5003ce9d8c532184d20c1cda4753f47a0595b77c7d4357e1057db387f42d44cb143735300d12f7499ad95a3b308fb2d2d595635a1815acccc5483d5c002e9321536a04059380573887605546bdc79c449fda0a31385b12c06c9005d9c453105c044e96385f3a52a0cd29d98612281e0192d594ccc541b22c83d5c002e99b56874073690344933047320ea0a0b8080e74f0b74e4002e8e81109fda0202dd392e4c82781c1180d28d3e124cc3a82839d906204362c502844d6356e3331520f57000ba3a0440176778d5c0ed98b99597245d3a00066d5a07129d99c95603b4a03356ddf4ace95f841178115f6ce174c41fecd1100d0f4bd11cc8528382e02051d3f2dd39124cc27b5d3a8283a761524e31dce01601015f6039d90575e31848a620436635f0780662f5e65df10748c6704667c5428c4e16c4b01b240176406c851400f14f624b5656056b6356e68ecc23ecb58d683331520f57000ba1519ad94202dd392e4c82781c1180d28d3e124cc3a8283a763114c11280e134830700607c8d39d9067846620436745362c502844d4b5656356e06c8513ccf21017204d31400f14f6268ecc23ecb58d683331520f57000ba1519a017643a1280cc5cbbd2b6384732c83d5c004b054074e9d8dc95603b4a03356ddf4ace95f841178115f6ce174c41fecd1100d0f4bd11cc8,
  0x111c8e065a17908d4615e0f161674fa0acf96899ade0fd3789136054ddda375942cb14573932dc5635a0ccc5483d5c002eb7967d8810cf80ad8bd78fb68c1d2319c1198d5b8ccc559f751a375942cb14573932dc4fd37854ddc83d5c002e99ade03b575e356500660451d01565ce61dce01601015ce251af71e71127f6856dca3a58e4a8334a4e8114c41737628c4e16c4b01b2401774655f066b654b5653331520f57000ba153772f43cb354a0e07eb39474fd7c1049eb117f77ce9d855ad994938d280cc580412b3a41d22457d805e0455d78c613b598dd52d595815acccc55a375942cb14573932dc59ad945b12ca313806c9005dd083d5c002e854173764e49ebdcb608147388b93205604046bbc593981cb9996115957c19ad945b12ca313806c9005dd083d5c002e85417198dd58e4a8333a3674a4e8114c4173734b5653331520f57000ba15005dd2ce1fcff5f0411e0155fddf1dd0156b691d4df1581016ce7662e6077726056b3331568dd650b2c515ce4cb7166b651644a20f57000ba15005173733044a8fc44d9c46bbce9d8d2d594ccc5483d5c002e8540145c07772d79a37958a10d600f18967d5f670f80acfb68c1d2319c1199f15006c9005dc19b7492e0d131dbcfd37854da9635a18d5b8ccc5483d5c002e932dc76e1fd0b5f0415132c5fdee50dd668847695f56ab2e6a51c23819685e4235185783c5859d3e82b3e59f6676b620436745362c501644a0ee0a58d686056b6356e33315244d83f4de1762612ccd20017214d507c8720f57000ba15405dc32401c5401450678466284366da26259f3e02b3ed9d5803c57de46804768dee5f8415f76e1676d6676b695d71fd0b5132c675d350dcd0ee0a58d686056b6356e333153f4de17626,
  0x168c1d2319c1199f1518d1445b12c06c9005e108fb2c3dde883d5c001505c66b8d644e8b1d8a10d89e2c49dec4bdfc002398c070fa4a9a43338c11da1791a3b315e0f1636796159cfc0acca08cf967cc95b000238fa690cc6278bb387f3fd7c104780557f77c774055a0ed59725a3b31280cd815ad635a12d594cce24006301c3e95c2392a1d38a644e8b1d8a10d89e2049dec4bdfc002398c070fa5712a1d0cce24151dd011e4ff5683b1face565de5f041605ef69047685e468ecc5783c58d9e5fd6a585673f02b328233e59f3256c0008e3e95c1d0cc627887bd80909a411d7db39a1791a3b315e0f1636796159cfc0acca08cf967cc95b188b1ce94f4a00709f4fd46e192badccde147fb354938c5804057395941148fb2c5b12c1d230fb68d977c59c1199f15006c9005e1049dec4bdfca3df43dde883d5c001505c66998e1ccb3a2c711af1626f00748c39eb84aeb73378523ecb524e31601015ce56504565df16704667c5416c4b01b24017841277b12f7f20f570f77a000541719a66146e18415fddf5f6ce56abc68ecc6056b58d681fecd0f77a0008e66056520cde1783665f23f5a407c8d51d3f39d3c678462781c6745362c502844d1644a28f7d000541719a017840384f33c4d20c8405c1c0188134c1b2145003c53374fa0acf9e0883d5c4bdfc0017058628e65181e150fc66383411908307c83c76054794087537d5cc10560405be052b6384732ce80a0eb648cd5b98c10d8967c001505c1618a39946078fc660f9e09d9520386420c1f20f52ce41e4e1000545181e660f93312a16f8143c86df8002df8034086df80012f7fc9c8bdf00021b7e4ecbade40028f7d444bade40022f7c324bade4001277b2dcbade4000f77acb9ab7d5a9471a4,
  0x101c5139828630433af0062da06256c3e82b320233e5a23a58e32d6466b9e4ab9d51ce215ba03f79828f7d0005c33198e86c70748c3a591628436259f3e02b634513eda34aeb701b246736d524e30144a1639f0f77a3f79812f7f1277b000cc1719815ba00405be7000170cc660561639fc01895b0ea0a0c808ce9638cb5912ae74e74f09e070a113404c90071519e1199d7c5961159539547388fde60a3df400170cc6619a15f9e3f87cc0476054794095cc0c7537d5b789961159539491e5800170cc660574ab9dc01895b0ea0a0c808ce9638cb5912ac047dd203b2f1480e1474fce74f09e070a113404c914b390793840712cfde6091e58a3df400170cc6605816f9c34c80e64001479b25080e640009f9a05c83d5c85e54002039937854e4c003f79836c54e4c003679736054e4c002479635454e4c002179521c54e4c0007f94b205ce481de3849dec4bdfc001539338d48b34580405737c74054793fc7eb397c1057f77c774055ad99a3b31280cd815ad635a12d594cce452b3a45e044613b45b39d98b999ae348fb2c1de383dde883d5c001505ce490a50b2c1f016515d71ecfd6938c1d38a3ef101fecd524e31601015f906378f23ecb16ce7575e34ace917811184ed662e60778e66b8d0f77a20f5700054170cce44ff1e30b1fb103eb8a51ce21d4df23ecb575e34ace917811184ed662e60778e66b8d6378f20f5700054170cc15f90c407f3fcfa0ac78c28fd6848fb2cf968998b981de399ae3483d5c001505c3318de3c17204d3214cf1400f1380e14c861348320f5712f7f000540778eb397c105a3b31815ad635a0cce31a575d44cb1434287c0587fb357f77d4938d5a0ec58041594007b3f45737c74e292b3a45e0455d78c613b598e1cfb,
  0x1ee800333be64188ee80039fbd5b188ee800327bc0acfde60f9ee4003ebbbedd8dee000623bae959dec58dee0003e7b90709f4f0a1134e60a004c90eb64807144a3df4e9ecc00637b8680fa0ad8a10cf9e94fde619dec4006218cedc334b58f4ad643a8283282339d903256c4a7aa3a7b3000cc627b608ccb590c95b12a0cd88c012d63cea0a1474fce74f129ea8fde60e9ecc003319827fb50384bdfc4deb80013bb432c46eb4003a7b332046eb4002e7b22301ceb000677b12241ceb00017fb02181ceb00014faf20c1ceb000137ae03449dec45ea40011badb204bdfc49dec5ce9c00073ac3ac5ce9c00657ab3a05ce9c004a7aa3105ce9c00117a92205ce9c0006fa838d48b34580407eb385737d7c10474e297f77da37948f4655a0ed600f1597255f671280ccf80ad2b3a4fb68c1d2305e0459cdad5d78c613b45b39d98e998d5b9815ad635a12d594cce883dde8fde601fe5000173a7408780555c0ec773f9597787c0587b4307f42d7c10544cb17f7b943759a211da57d5aacb9a94708e065a17908d4615e0f161674fa0acf9e959d7c55b78996115953947537c56e91635a1815ad8d5b891e58fde600033598e9b2401c5401450678466284366da26259f0018c670f9e959c5783c3e02b585193eda323b856736d524e3163a358d683f798000cd66056e936e1fd0b5f0415132c5fdee50dd668847695f56ab2e6a51c23819685e4235185783c5859d0ecbc3e82b520383e59f51d3f620432781c62c502844d0132452ce401c4b1681058d686056b6356e247963f79828f7d000cd66056163a3644e8b1d8a10d8967d8d144f80ac06c912b3a4fb68c1d2300514c5e0459cdac613b598e841fe50fde604bdfc49dec00170cce884d2801c0132427d3c,
  0x447687cf68fdc697de003df7d5aaf6800697de18c6cf640004fdd7b97ef600068fdc4357ef60001f7dbcb9a9f5c006abdac946bf58001b3d910581f117df50005fbd84708ef48006a7d73e08ef48001afd67499af44004bfd577958f40005f7d440158f40001d7d306491e588df380023bd21199dec59ff2c0066bd10ed5bf355df2800563d07915ef1c00687cf4615ef1c00237ce7292af180056fcd5912af180032fcc7c998f140067fcb78d98f1400577ca3b598f1400187c939d98f140016fc80f161efd63f0c0057bc70cd29ea92df08004abc6e98ccef800663c55acccef800607c45a0ccef80058fc3594ccef8004b7c20a0e9ecce7ef4003abc1680faeec0062fc0674faeec00587bfed988
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cert_ok : checkW (cnf V0 E0 2 40) ((List.range 502).map (fun i => i + 1)) 10 cert = true := by
  decide +kernel

theorem edge_ok : (2, 40) ∈ E0 ∨ (40, 2) ∈ E0 := by decide

end PEqualNP.Outside.L_lib_27887

open PEqualNP.Outside.L_lib_27887

theorem PEqualNP.Outside.L_lib_27887 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 14), (0, 26), (0, 65), (0, 68), (1, 10), (1, 28), (1, 35), (1, 61), (2, 17), (2, 18), (2, 34), (2, 40), (2, 45), (2, 53), (2, 70), (3, 5), (3, 10), (3, 16), (3, 35), (4, 12), (4, 13), (4, 15), (4, 68), (5, 7), (5, 24), (6, 21), (6, 31), (6, 39), (6, 64), (7, 8), (7, 16), (7, 56), (8, 29), (8, 39), (8, 64), (9, 18), (9, 30), (9, 45), (9, 54), (10, 24), (11, 12), (11, 15), (11, 30), (11, 38), (12, 21), (12, 22), (13, 21), (13, 23), (13, 35), (13, 41), (14, 19), (14, 54), (14, 67), (15, 49), (15, 67), (16, 39), (16, 46), (17, 21), (17, 23), (18, 66), (19, 20), (19, 57), (19, 66), (20, 34), (20, 53), (20, 63), (22, 30), (22, 40), (22, 45), (23, 58), (23, 70), (24, 32), (24, 43), (24, 55), (24, 56), (24, 61), (25, 28), (25, 32), (25, 52), (25, 61), (26, 30), (26, 38), (26, 54), (27, 28), (27, 31), (27, 40), (27, 52), (28, 48), (29, 43), (29, 47), (29, 56), (31, 36), (31, 51), (32, 44), (33, 49), (33, 58), (33, 63), (33, 65), (34, 66), (35, 44), (35, 46), (35, 48), (36, 37), (36, 50), (36, 52), (37, 42), (37, 51), (37, 62), (38, 49), (38, 65), (39, 51), (40, 48), (40, 59), (41, 58), (41, 65), (41, 68), (42, 47), (42, 50), (42, 59), (43, 60), (44, 50), (44, 52), (44, 55), (46, 51), (46, 62), (47, 60), (47, 64), (48, 62), (49, 57), (50, 53), (50, 60), (50, 68), (53, 69), (54, 66), (55, 60), (57, 63), (57, 67), (58, 69), (59, 62), (59, 64), (63, 69), (67, 68), (69, 70)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  exact main E0 V0 2 40 edge_ok _ 10 cert cert_ok
