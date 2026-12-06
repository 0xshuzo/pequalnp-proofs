import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28532_aux

noncomputable section

def Der (F : List (Finset (ℕ × Bool))) (w : ℕ) (C : Finset (ℕ × Bool)) : Prop :=
  ∀ R : Finset (ℕ × Bool) → Prop, (∀ D ∈ F, R D) →
    (∀ (C1 C2 : Finset (ℕ × Bool)) (x : ℕ), R C1 → R C2 → (x, true) ∈ C1 → (x, false) ∈ C2 →
      (¬ ∃ y : ℕ, (y, true) ∈ C1.erase (x, true) ∪ C2.erase (x, false) ∧
        (y, false) ∈ C1.erase (x, true) ∪ C2.erase (x, false)) →
      (C1.erase (x, true) ∪ C2.erase (x, false)).card ≤ w →
      R (C1.erase (x, true) ∪ C2.erase (x, false))) →
    R C

def Cls (N : List (List ℕ)) (s t : ℕ) : List (Finset (ℕ × Bool)) :=
  ([{(s, true)}, {(t, false)}] : List (Finset (ℕ × Bool))) ++
  (List.range N.length).map (fun w => (insert (w, false) ((N.getD w []).toFinset.image (fun y => (y, true))) : Finset (ℕ × Bool))) ++
  (List.range N.length).map (fun w => (insert (w, true) ((N.getD w []).toFinset.image (fun y => (y, false))) : Finset (ℕ × Bool)))

def Ring (k m : ℕ) : List (List ℕ) :=
  (List.range (k * m)).map (fun v =>
    ((v / m) * m + (v % m + 1) % m) ::
      ((if (v % m) % 2 = 0 ∧ v / m + 1 < k then [v + m] else ([] : List ℕ)) ++
       (if (v % m) % 2 = 1 ∧ 1 ≤ v / m then [v - m] else ([] : List ℕ))))

def initLists (N : List (List ℕ)) (s t : ℕ) : List (List (ℕ × Bool)) :=
  [[(s, true)], [(t, false)]] ++
  (List.range N.length).map (fun w => (w, false) :: (N.getD w []).map (fun y => (y, true))) ++
  (List.range N.length).map (fun w => (w, true) :: (N.getD w []).map (fun y => (y, false)))

private lemma mem_init_map {N : List (List ℕ)} {s t : ℕ} {D : Finset (ℕ × Bool)}
    (hD : D ∈ (initLists N s t).map List.toFinset) : D ∈ Cls N s t := by
  rcases List.mem_map.mp hD with ⟨c, hc, rfl⟩
  simp only [initLists, Cls, List.mem_append, List.mem_map] at hc ⊢
  rcases hc with (hc0 | ⟨w, hw, rfl⟩) | ⟨w, hw, rfl⟩
  · rcases List.mem_cons.mp hc0 with rfl | hc1
    · refine Or.inl (Or.inl ?_)
      have h1 : [(s, true)].toFinset = {(s, true)} := by ext z; simp
      rw [h1]; exact .head _
    · rcases List.mem_cons.mp hc1 with rfl | hc2
      · refine Or.inl (Or.inl ?_)
        have h2 : [(t, false)].toFinset = {(t, false)} := by ext z; simp
        rw [h2]; exact .tail _ (.head _)
      · cases hc2
  · refine Or.inl (Or.inr ⟨w, hw, ?_⟩)
    ext z; simp [List.mem_toFinset]
  · refine Or.inr ⟨w, hw, ?_⟩
    ext z; simp [List.mem_toFinset]

inductive Trie where
  | nil : Trie
  | node (v : Option (List (ℕ × Bool))) (l r : Trie) : Trie

namespace Trie

def get (t : Trie) : Nat → Option (List (ℕ × Bool)) :=
  Trie.rec (motive := fun _ => Nat → Option (List (ℕ × Bool))) (fun _ => none)
    (fun v _ _ ihl ihr k =>
      Bool.rec
        (Bool.rec (ihr (Nat.sub (Nat.div k (nat_lit 2)) (nat_lit 1))) (ihl (Nat.div k (nat_lit 2)))
          (Nat.beq (Nat.mod k (nat_lit 2)) (nat_lit 1)))
        v (Nat.beq k (nat_lit 0))) t

def root (t : Trie) : Option (List (ℕ × Bool)) :=
  Trie.rec (motive := fun _ => Option (List (ℕ × Bool))) none (fun v _ _ _ _ => v) t

def left (t : Trie) : Trie :=
  Trie.rec (motive := fun _ => Trie) .nil (fun _ l _ _ _ => l) t

def right (t : Trie) : Trie :=
  Trie.rec (motive := fun _ => Trie) .nil (fun _ _ r _ _ => r) t

def set (fuel : Nat) : Trie → Nat → Option (List (ℕ × Bool)) → Trie :=
  Nat.rec (motive := fun _ => Trie → Nat → Option (List (ℕ × Bool)) → Trie) (fun t _ _ => t)
    (fun _ ih t k o =>
      Bool.rec
        (Bool.rec (.node t.root t.left (ih t.right (Nat.sub (Nat.div k (nat_lit 2)) (nat_lit 1)) o))
          (.node t.root (ih t.left (Nat.div k (nat_lit 2)) o) t.right)
          (Nat.beq (Nat.mod k (nat_lit 2)) (nat_lit 1)))
        (.node o t.left t.right) (Nat.beq k (nat_lit 0))) fuel

def All (P : List (ℕ × Bool) → Prop) : Trie → Prop
  | .nil => True
  | .node v l r => (∀ c, v = some c → P c) ∧ All P l ∧ All P r

theorem All.get {P : List (ℕ × Bool) → Prop} :
    ∀ {t : Trie} {k : Nat} {c : List (ℕ × Bool)}, All P t → t.get k = some c → P c
  | .nil, _, _, _, h => by simp [Trie.get] at h
  | .node v l r, k, c, ⟨hv, hl, hr⟩, h => by
    change Bool.rec (Bool.rec (r.get _) (l.get _) (Nat.beq (Nat.mod k 2) 1)) v (Nat.beq k 0) = some c at h
    cases h0 : Nat.beq k 0
    · rw [h0] at h
      cases h1 : Nat.beq (Nat.mod k 2) 1
      · rw [h1] at h; exact All.get hr h
      · rw [h1] at h; exact All.get hl h
    · rw [h0] at h; exact hv c h

theorem All.root {P : List (ℕ × Bool) → Prop} {t : Trie} (h : All P t) :
    ∀ c, t.root = some c → P c := by
  cases t with
  | nil => intro c hc; cases hc
  | node v l r => exact h.1

theorem All.left {P : List (ℕ × Bool) → Prop} {t : Trie} (h : All P t) : All P t.left := by
  cases t with
  | nil => trivial
  | node v l r => exact h.2.1

theorem All.right {P : List (ℕ × Bool) → Prop} {t : Trie} (h : All P t) : All P t.right := by
  cases t with
  | nil => trivial
  | node v l r => exact h.2.2

theorem All.set {P : List (ℕ × Bool) → Prop} :
    ∀ (fuel : Nat) {t : Trie} (k : Nat) {o : Option (List (ℕ × Bool))},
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

def litEq (a b : ℕ × Bool) : Bool := decide (a = b)

private lemma litEq_iff (a b : ℕ × Bool) : litEq a b = true ↔ a = b := iff_of_eq decide_eq_true_eq

def hasLit (a : ℕ × Bool) : List (ℕ × Bool) → Bool
  | [] => false
  | h :: t => litEq h a || hasLit a t

private lemma hasLit_iff (a : ℕ × Bool) : ∀ l : List (ℕ × Bool), hasLit a l = true ↔ a ∈ l
  | [] => by simp [hasLit]
  | h :: t => by
    rw [hasLit, Bool.or_eq_true, litEq_iff, hasLit_iff a t, List.mem_cons]
    exact ⟨fun hh => hh.elim (fun he => Or.inl he.symm) Or.inr,
      fun hh => hh.elim (fun he => Or.inl he.symm) Or.inr⟩

def eraseLit (a : ℕ × Bool) : List (ℕ × Bool) → List (ℕ × Bool)
  | [] => []
  | h :: t => Bool.rec (h :: eraseLit a t) (eraseLit a t) (litEq h a)

private lemma mem_eraseLit (a x : ℕ × Bool) :
    ∀ l : List (ℕ × Bool), x ∈ eraseLit a l ↔ x ∈ l ∧ x ≠ a
  | [] => by simp [eraseLit]
  | h :: t => by
    dsimp only [eraseLit]
    cases hh : litEq h a
    · have hne : h ≠ a := fun h' => by rw [h', (litEq_iff a a).mpr rfl] at hh; exact Bool.noConfusion hh
      dsimp only
      rw [List.mem_cons, mem_eraseLit a x t, List.mem_cons]
      exact ⟨fun h1 => h1.elim (fun e => ⟨Or.inl e, e ▸ hne⟩) (fun ⟨hx, hn⟩ => ⟨Or.inr hx, hn⟩),
        fun ⟨h1, hn⟩ => h1.elim Or.inl (fun hx => Or.inr ⟨hx, hn⟩)⟩
    · have heq : h = a := (litEq_iff h a).mp hh
      rw [heq]
      dsimp only
      rw [mem_eraseLit a x t, List.mem_cons]
      exact ⟨fun ⟨hx, hn⟩ => ⟨Or.inr hx, hn⟩,
        fun ⟨h1, hn⟩ => h1.elim (fun e => absurd e hn) (fun hx => ⟨hx, hn⟩)⟩

def dedupL : List (ℕ × Bool) → List (ℕ × Bool)
  | [] => []
  | h :: t => Bool.rec (h :: dedupL t) (dedupL t) (hasLit h t)

private lemma mem_dedupL (x : ℕ × Bool) : ∀ l : List (ℕ × Bool), x ∈ dedupL l ↔ x ∈ l
  | [] => by simp [dedupL]
  | h :: t => by
    dsimp only [dedupL]
    cases hh : hasLit h t
    · dsimp only
      rw [List.mem_cons, mem_dedupL x t, List.mem_cons]
    · have hm : h ∈ t := (hasLit_iff h t).mp hh
      dsimp only
      rw [mem_dedupL x t, List.mem_cons]
      exact ⟨Or.inr, fun h1 => h1.elim (fun e => e ▸ hm) id⟩

def nonTaut (l : List (ℕ × Bool)) : Bool :=
  l.all (fun a => !hasLit (a.1, !a.2) l)

private lemma nonTaut_sound {l : List (ℕ × Bool)} (h : nonTaut l = true) :
    ¬ ∃ y : ℕ, (y, true) ∈ l.toFinset ∧ (y, false) ∈ l.toFinset := by
  intro ⟨y, h1, h2⟩
  rw [List.mem_toFinset] at h1 h2
  have hf : (!hasLit (y, false) l) = true := List.all_eq_true.mp h (y, true) h1
  rw [(hasLit_iff (y, false) l).mpr h2] at hf
  exact Bool.noConfusion hf

def stepRes (c1 c2 : List (ℕ × Bool)) (x : ℕ) : List (ℕ × Bool) :=
  dedupL (eraseLit (x, true) c1 ++ eraseLit (x, false) c2)

private lemma toFinset_stepRes (c1 c2 : List (ℕ × Bool)) (x : ℕ) :
    (stepRes c1 c2 x).toFinset = c1.toFinset.erase (x, true) ∪ c2.toFinset.erase (x, false) := by
  ext z
  rw [List.mem_toFinset, stepRes, mem_dedupL, List.mem_append, mem_eraseLit, mem_eraseLit,
    Finset.mem_union, Finset.mem_erase, Finset.mem_erase, List.mem_toFinset, List.mem_toFinset]
  tauto

def loadInit : List (List (ℕ × Bool)) → ℕ → Trie → Trie
  | [], _, db => db
  | c :: cs, idx, db => loadInit cs (idx + 1) (db.set 16 idx (some c))

private lemma loadInit_all {R : Finset (ℕ × Bool) → Prop} :
    ∀ (cs : List (List (ℕ × Bool))) (idx : ℕ) (db : Trie),
      db.All (fun c => R c.toFinset) →
      (∀ c ∈ cs, R c.toFinset) →
      (loadInit cs idx db).All (fun c => R c.toFinset)
  | [], _, db, hdb, _ => hdb
  | c :: cs, idx, db, hdb, hcs =>
      loadInit_all cs (idx + 1) _
        (Trie.All.set 16 idx hdb (fun c' hc' => by cases hc'; exact hcs c (.head _)))
        (fun c' hc' => hcs c' (.tail _ hc'))

abbrev Cont := ℕ → Trie → Bool

def checkStep (w i1 i2 x : ℕ) (k : Cont) : Cont := fun nid db =>
  Option.rec false (fun c1 =>
    Option.rec false (fun c2 =>
      let res := stepRes c1 c2 x
      Bool.rec false (k (nid + 1) (db.set 16 nid (some res)))
        (hasLit (x, true) c1 && hasLit (x, false) c2 &&
          nonTaut res && decide (res.length ≤ w)))
      (db.get i2))
    (db.get i1)

def checkWord (w fuel word : ℕ) (k : Cont) : Cont :=
  Nat.rec (motive := fun _ => ℕ → Cont) (fun _ _ _ => false)
    (fun _ ih word nid db =>
      Bool.rec
        (let i1 := Nat.land word 16383
         let w1 := Nat.shiftRight word 14
         let i2 := Nat.land w1 16383
         let w2 := Nat.shiftRight w1 14
         let x := Nat.land w2 16383
         checkStep w i1 i2 x (ih (Nat.shiftRight w2 14)) nid db)
        (k nid db) (Nat.beq word 1))
    fuel word

def checkWords (w : ℕ) (k : Cont) : List ℕ → Cont
  | [] => k
  | word :: ws => checkWord w 256 word (checkWords w k ws)

def checkFinal : Cont := fun nid db =>
  Option.rec false (fun c => c.isEmpty) (db.get (Nat.sub nid 1))

def Good (R : Finset (ℕ × Bool) → Prop) (k : Cont) : Prop :=
  ∀ nid db, db.All (fun c => R c.toFinset) → k nid db = true → R ∅

private lemma checkFinal_good (R : Finset (ℕ × Bool) → Prop) : Good R checkFinal := by
  intro nid db hdb h
  change Option.rec false (fun c => c.isEmpty) (db.get (Nat.sub nid 1)) = true at h
  cases hg : db.get (Nat.sub nid 1) with
  | none => rw [hg] at h; exact Bool.noConfusion h
  | some c =>
    rw [hg] at h
    have hc := Trie.All.get hdb hg
    have hemp : c = [] := by
      cases c with
      | nil => rfl
      | cons a t => exact Bool.noConfusion h
    rw [hemp, List.toFinset_nil] at hc
    exact hc

private lemma checkStep_good (w : ℕ) (R : Finset (ℕ × Bool) → Prop)
    (hstep : ∀ (C1 C2 : Finset (ℕ × Bool)) (x : ℕ), R C1 → R C2 → (x, true) ∈ C1 → (x, false) ∈ C2 →
      (¬ ∃ y : ℕ, (y, true) ∈ C1.erase (x, true) ∪ C2.erase (x, false) ∧
        (y, false) ∈ C1.erase (x, true) ∪ C2.erase (x, false)) →
      (C1.erase (x, true) ∪ C2.erase (x, false)).card ≤ w →
      R (C1.erase (x, true) ∪ C2.erase (x, false)))
    (i1 i2 x : ℕ) {k : Cont} (hk : Good R k) : Good R (checkStep w i1 i2 x k) := by
  intro nid db hdb h
  dsimp only [checkStep] at h
  cases hg1 : db.get i1 with
  | none => rw [hg1] at h; exact Bool.noConfusion h
  | some c1 =>
    rw [hg1] at h
    cases hg2 : db.get i2 with
    | none => rw [hg2] at h; exact Bool.noConfusion h
    | some c2 =>
      rw [hg2] at h
      dsimp only at h
      cases hok : (hasLit (x, true) c1 && hasLit (x, false) c2 &&
          nonTaut (stepRes c1 c2 x) && decide ((stepRes c1 c2 x).length ≤ w)) with
      | false => rw [hok] at h; exact Bool.noConfusion h
      | true =>
        rw [hok] at h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
        rcases hok with ⟨⟨⟨hl1, hl2⟩, hnt⟩, hlen⟩
        have hc1 : R c1.toFinset := Trie.All.get hdb hg1
        have hc2 : R c2.toFinset := Trie.All.get hdb hg2
        have h1 : (x, true) ∈ c1.toFinset := List.mem_toFinset.mpr ((hasLit_iff _ _).mp hl1)
        have h2 : (x, false) ∈ c2.toFinset := List.mem_toFinset.mpr ((hasLit_iff _ _).mp hl2)
        have hnt' := nonTaut_sound hnt
        rw [toFinset_stepRes] at hnt'
        have hcard : (c1.toFinset.erase (x, true) ∪ c2.toFinset.erase (x, false)).card ≤ w := by
          rw [← toFinset_stepRes]
          exact le_trans (List.toFinset_card_le _) hlen
        have hres := hstep c1.toFinset c2.toFinset x hc1 hc2 h1 h2 hnt' hcard
        rw [← toFinset_stepRes] at hres
        have hdb' : (db.set 16 nid (some (stepRes c1 c2 x))).All (fun c => R c.toFinset) :=
          Trie.All.set 16 nid hdb (fun c' hc' => by cases hc'; exact hres)
        exact hk (nid + 1) _ hdb' h

private lemma checkWord_good (w : ℕ) (R : Finset (ℕ × Bool) → Prop)
    (hstep : ∀ (C1 C2 : Finset (ℕ × Bool)) (x : ℕ), R C1 → R C2 → (x, true) ∈ C1 → (x, false) ∈ C2 →
      (¬ ∃ y : ℕ, (y, true) ∈ C1.erase (x, true) ∪ C2.erase (x, false) ∧
        (y, false) ∈ C1.erase (x, true) ∪ C2.erase (x, false)) →
      (C1.erase (x, true) ∪ C2.erase (x, false)).card ≤ w →
      R (C1.erase (x, true) ∪ C2.erase (x, false)))
    {k : Cont} (hk : Good R k) : ∀ fuel word, Good R (checkWord w fuel word k)
  | 0, _ => fun _ _ _ h => Bool.noConfusion h
  | fuel + 1, word => by
    intro nid db hdb h
    change Bool.rec _ (k nid db) (Nat.beq word 1) = true at h
    cases hb : Nat.beq word 1
    · rw [hb] at h
      exact checkStep_good w R hstep _ _ _ (checkWord_good w R hstep hk fuel _) nid db hdb h
    · rw [hb] at h
      exact hk nid db hdb h

private lemma checkWords_good (w : ℕ) (R : Finset (ℕ × Bool) → Prop)
    (hstep : ∀ (C1 C2 : Finset (ℕ × Bool)) (x : ℕ), R C1 → R C2 → (x, true) ∈ C1 → (x, false) ∈ C2 →
      (¬ ∃ y : ℕ, (y, true) ∈ C1.erase (x, true) ∪ C2.erase (x, false) ∧
        (y, false) ∈ C1.erase (x, true) ∪ C2.erase (x, false)) →
      (C1.erase (x, true) ∪ C2.erase (x, false)).card ≤ w →
      R (C1.erase (x, true) ∪ C2.erase (x, false)))
    {k : Cont} (hk : Good R k) : ∀ ws : List ℕ, Good R (checkWords w k ws)
  | [] => hk
  | word :: ws => checkWord_good w R hstep (checkWords_good w R hstep hk ws) 256 word

def words : List ℕ := [
  0x1013418805f405c061c17b013018602b803c061409e00b0184023801c060c07e003018201b800b060406d006c18001f402b05fc08d00ec17e027404b05580ad017405f05f005c017817b013017a05e403c05e009e00f017805ac02c05dc08e007017601f800c05d406e002c17401b401b05cc07d00ac172023403b055c09d00f403f05c004d013c16f017405f05b805c017816d013004e05b003c00f816b00b016a05a401c05a007e0070168056c00c059c06e002c16601b401b056407d007401f059002d00bc16300f403f058804d013c161017405f058005c017815f013004e057803c00f815d00b002e057001c007815b002c15a049c01b056413300ac15804fc03b055c13e012c156052c05a0554149012815402b003a054c09c00a8152023001a054407c002815001b0009053c06b006414e01ec029053408b00e414c026c04904600ab016c05d052805a01701490128148051c03a051809c00e814604e402a051408c006814401f000a050c06c002414201ac019050407b00a4140022c039046409b00ec03d04f804b013413d016c05d04f005a017013b012804c04e803a00f013900a813804ac01a04dc07c002813601b000904d406b006413401ec029046808b00ac02d04c803b00f4131012c04d04c005b017412f016805c04b804a013012d00e803c04b002a00b012b006812a047400a04a406c002412801ac019046c07b006c01d049802b00b412500ec03d049004b0134123016c05d048805a0170121012804c048003a00f011f00a802c047801a007011d002411c03f0019046c10600a411a043803904641140124118044c058045c116012011502a8048045411000e010f0268049012c113016405b04480580168111012004a0440038043c10800a0107022803900ec10d012404b0430059016c10b016005a0428048012810900e003a0420028041c0fe00600fd01e802900ac10500e403b0410049012c103016405b04080580168101012004a040003800e80ff00a002a03f801803f40f2002000101a8019006c0fb00a402b03e803900ec0f9012404b03e0059016c0f7016005a03d804801280f500e003a03d002800a80f3006001a03c800800040f1001c00903c001700640ef009c02903b803700e40ed011c04903b005701640eb015805803a804601200e900d803803a002600a00e70058018039800600200e500140070390015005c0e30094027038803500dc0e101140470380055015c0df0150056037804401180dd00d0036037002400980db0050016036800400180d9000c005036001300540d7008c025035803300d40d5010c045035005301540d30148054034804201100d100c8034034002200900cf0048014033800200100cd00040030330011004c0cb0084023032803100cc0c901040430320051014c0c70140052031804001080c500c0032031002000880c3004001203080000008000,
  0x10084250020c0310918093008424e08a0031093409301041fe08d0022092c22d004824a08e40010924245004424801cc021091c08300c424608f80410850241004424408d8021090c08300c424208f804107f824101440530900050014823f01000420834041010c23d014405308f0050014823b010004208e803000c820a000800408e0001000c237004401308d803108d423201041e408d0051014c23301400520788041010c231014405308c0050014822f010004208b803000c81f7004801408b0002001022b000400308a8011004c229008402308a004107302270144053089805001481ca00d003608900240098223005001608880040018221000c0050880013005421f008c025087803300d421d010821c06f8032086c1d4008821a07ac012086420400042180808011085c0730084216020c03108540930104214028c050084c20f0100212028803008440920080210020801006c8072010020e0834030083009200c020c0828020082c08200401c701c8020082420800401f601c8000081c000003c20601c401f07cc20500bc03107c800200102030004003080801108041e70084200020c03107fc09301041fe028c05007f41fc01001fb028804007ec1f900c01fa024802006cc08200c01f807dc020072008200401f6030800007d4000003c1f401c401f07cc08100bc1da07c803f01041f1013c05107c005f01841ef017806007b804e01401ed00f804007b002e00c0190004801407a800200101e9000400307a0011004c1e700841e60738031079409301041e4028c050078c1e201001e1028804007841e000c01b40248020077c0c300401de03080000774000003c1dc01c401f076c08100bc1da024403f07081d9013c051076005f01841d70178060075804e01401d500f8040065802200901d30048014074800200101d100040030740011004c1cf0084023073803107341b601041cc028c050072c1ca01001b5028803007240c400801c8030c010071c0c200001c6000000f0714071007c1c4020402f070c09100fc1c2028404f06b01c1017c061070005e01801bf0138050066003200d01bd008802406f001200501bb000800406e8001000c1b9004401306e0021008c1b700c403306d804006d40c500c01b4031002006cc0c300401b2030800006c4000003c1b001c401f06bc08100bc1ae024403f06b40a1013c1ac02c405e06ac1a101381aa02c003e06a40a000b81a8024001e069c08000381a601c000d069406f00741a401fc02d068c08f00f41a2027c04d06200af01381a0066003e067c0a000b819e024001e0674080003819c01c000d066c06f007419a01fc02d066408f00f4189027c03e065c19600b8195024002e06541900078194020000e064c070003419201bc01d064407f00b418a023c01e063c18d003818e01c000d063006f003418c059401d062c16400b418a05c403d0624170,
  0x100d031802580240c5c08600502a301d80340c54313009031402180140be007600903120c440140b3c076004c2e50c40023009430f00cc0350c38043011430d014c0550c30052015030b01080440c2803200d030900880240a4c006002030700140070c180150c143040094303021c0250c0c2d700d4302025c0450c040a701503000bf40440bfc0a600d02fe02580240a9008601102fc0bec0340be809600d02fa0ba00240be408600502f80bd80030bdc2f4004c2f301d400400182f5000c0050bd00130bcc2f1008c2f202140330b2c095008c2f00bbc0330b0c095010c2ee0bb00520bb42ea010821c029005301542eb01480540ba803209602e9008802408b40140b9c2bb000c2e60b780130b94075008c2cc0b9003300d42e3010c0450b8805301542e101480540b8004201102df00c80340a540230b102dd00cc0350ad001600602db00180080b68005001c2d900540170b60025009c2d700d42d60a9c0450b540a701502d40b4c0440b480a601102d20b440340a9409600902d00af00140b3c2bb000c2ce0b180130b34075008c2cc02140330b2c2ca010c29e0b2404301142c9014c0550b2005201502c701080440a600130b142b8008c2c402140330b0c2c0010c27f0b0805301542c1014805409ec04301142bf014c0550af805201502bd010804409dc01400582bb00100060ae800300142b9004c0150ae00330adc2b4010c25d0ad805301542b50148054096804301142b3014c0550ac805201502b101080440ac003200d027400d80380ab802600a02ad00580180ab000600202ab00140070aa8015005c2a900940270aa003500dc2a701102a608940340a9426500902a40a180140a8c28a000c2a20a200130a84075008c2a002140330a7c095010c29e02940520a7429c010829b02900420a6c29800c829a02500220a64084004821901d00320a5c29500882960210012095807400882940a4c01209cc07400442710a48021008c29100c40330a40041010c28f01440530a38050014828d01000420a3003000c828b008002208200040018289000c0050a200130a1c282008c2810214014005828500100060a100030014283004c0150a080230a0425f00cc280025404309fc0a5014827e09ec04209f40a400c827c02500220868084010827a09dc03209e409400882780210012086425400c827609d002209d4084004824a095001209cc239000427209bc01109c4073008424709c003100cc23e008426e099803109b426a01041fe09b0051014c26b014005207f0041010c269014405309a00500148267010004207e403100cc232009002609900140058263001000609880030014261004c0150980023009425f00cc25e087404309740a5014825c0968042096c0a400c821b0250042096424c00c82580250022095c22d004825609500010954252004425101cc002001025300040030948011094424f,
  0x1005c3e00f480270f7c08900dc3de0f6c0470e683dd015c0590f700560160395011c0490f6805701643d901580580f6004601203d700d80380e2801800683d500200010f5000700243d3005c0190f480370f443c9011c3d00f340560f3c3cb01183ce02a00360c8c098015c0590f3005601603cb01183ca0f140360d50098011c0490f2005701643c701580580f1804601203c500983c40f040160e383c300180080f08005001c38c00580180d7c03a00f03bf00a802c0ef801a00703bd00243bc0e980190eec3b400a43ba0ee4038043c3b500e403b0ee00480edc3b600a01070eb803800e83b500a01070e9c02900ac3b300e403b0ec80480ec43a900e03b00ebc01803f438500a002a0eb801803f43ad00200010eb000700243ab005c0190ea802700a435900e003a0ea002800a83a700600fd0ca8019006c3a500a402b0e9003900ec3a301203a20cb40380e8432c00a03a00e18008000439f001c0090e780170e74382009c39c02240370e6c099011c39a02a40560e64395011839802a00360e5c098009839602200160c8407801183940e440360e4c098009839202200160d4807800d83900e280260e3c088005838e01e00050e3438c005438b01dc0150e2c35c0094373021c0260e24388005837601e00150dd038700940270d98018006838500200010e100070024383005c0190e080270e0435900dc38002640470dfc0a9015837e0dec0460df40a800d837c02600260c88088011837a0de40360de009800d83780ddc0260d4c08800583760d7c0050dd436d005437401dc0250dcc36600d434e0dc8045011c37101540570dc0054015836f01100460db803400d8313009436c0d980350d0c36b01140470da8055015c36901500560da0044011836700d00360ba003500dc36501140470d90055015c36301500560d88044011836100d00360d80024009831100180080d78005001c35d00540170d700350d6c35a01142d50cc0045011c33000dc3580c940470d5c0a901583560d540460c900a800d83540ab80260d4c33f00583520d2c0050d44349005435001dc0250d3c08700d434e025c0450c7034d01540570d30054015831a00180080d28005001c34900543480d140250d1c08700d4346025c0450c7034200943440ce80350d0c09701143010d08055015c34101500560d0004401182fb00580180cf8006002033d00140070cf0015005c33b00940270ce80450ce433001503380cdc0440a980a600d033608900240be433500500160cd00040018333000c0050cc80130054331008c0250bbc055015c32f01500560cb804401182d100e003a0cb002800a832b006001a0ca80080004329001c0090ca00170064327009c0290c9803700e432501183240abc0360c8c2ae00983220b700160c8430800143200c180150c7c077009431e021c0350c74097011431c029c0540c6c31a011031902980440c64316,
  0x100a449111d0019006c49000684a6129000a129406c00244a301ac009128c49e00e44a212000490ff84a1016405b1280058016849f012004a0fb4019006c482006c01d127002b00b449b00ec49a10d004b12640ad0168498125804a125c0ac00e8432027004a125448d00e8494027002a124c40e00644921240029124408b00e4489026c029123c46b00e448e026c04910b446200a848c11ec019122c48200a448a022c0391224486012442d1220059016c487016005a10ac049012c485016405b12100580168483012004a10a0039120448001243e81188049012c47f016405b11f8058016847d012004a11f003800e8420006801c11e800911e446d006447811d40491024477016405b11d8058016840700a402b11d004911cc471016047211bc0480ec40aa016405b11c0058016846f00e046e0ea001803f43f5006401b11b002900ac46b012446a118805811a446801203a202a8038119c46400a0466118c0080004465001c009108c02800a8463006001a1014059016c461016005a118004801283e400f003e117802c00b845d007001e117000b116c437006c45a113402b116445700e8458114c02a114808c00ec03d115804a115445400a8452110003a00f045300a845210e801a114407c002845001b0009113c06b006444e01ec0290ee808b00ac02d113003b00f444b012844a10f003a11244410068448111800a111c06c002444501ac009111444200a4444110c0390ffc09b00e43ff0ec8019006c41100a802c110001a10fc40d002843e01b000910f406b006440b01ec03a00f043b00a802c10e801a10e43bd002843801b00090ef006b006c01d10d802b00b443500ec03d10d004a10cc3c000e8432103c02a10c440e0064430104402910bc08b00e442e026c04910b40ab016042c10ac04810a80aa012042a10a003810a409a00a03a00228038109c42000a0426022801810943d5001c424108c0171088079005c4220fc8027108408900dc3de0264008000441f001c0091078027107441700dc41c106c0470dfc41a011c0491068057016441901580581060046012037900dc03910580470124415015c059105005601604130118048104803600e037700a44100fa80390fa409b00a802c103801a007040d002440c0fb0019102c40100e440a0ee004910240ab0160408101c0480edc0aa00a0107101801803f4405002000110100070024403005c019100802700a43f000a402b10000390ffc3a301243fe02ac0580ff43fb01203fc02a80380ec009a01203fa0fb40380fe409a00a03f80eb80180fdc3f5001c3f60e780170e7407900200010fd000700243f3005c0190fc80270fc43f000dc3d102640470d5c3ef015c0590fb8056016035500600fd0f54019006c3eb00a402b0fa80390fa43a301243e802ac0580f9c3e601203e502a80480f943e400e03a102680280f8c3d600200010f8800700243e1,
  0x101304d802b802c137c56f007055115b800b15b456a006c54e15b002b00b456b012c55b13f801b007456900ac02d146800d159c53a00b4538159803d1594544013456402bc05c158c561013056202b803c150809e0130560154803c157c09e00704d6157800b157455300ac51e157004b156c559016855a155c04a11280ac016c05d156005a017055700e855610ec01a15544aa002855401b000912a406b006c01d147401c154450b003055001b800b153c06d006c54e01f404b153454b016854c152404a11540ac016c05d152805a017054900a8452152001a151c47a002854601b0009151406b006447801ec04c150c53c00f054214ec01c1358541002c54014f402b14fc53e00ec4b1027403b12c444b006c01d130403c00f853b00b002e133401d007c53900b453814a003d14dc09f013453602bc05c14d4534013053302b804c14cc53100f0532027802c130c08e00f053014bc02c145008e00ac51214b803b00f452d012c04d14b005b017452b016805c14a804a013052900e803c12dc03d149c4c6013452602bc05c1494523013052402b803c131009e0130522145403c148409e00b052012d401b147c51d00ac51e023403b144409d00ac51c146803b146c09d012c499143c04b14644fe0168518145c04a10cc0ac00e85160efc02a124c47b00b0514143001b144c50100ac512023403b1444510012c4be143c04b013450f016c05d143805a017050d012804c12e401c007850b002c50a140803b1424506012c4b0142005b0174507016805c12b404b0134505016c05d141005a0170503012804c129c01b007450100ec50013fc04b12644fe012c04d13f805b01744fd016805c13f004a013048d00f804013e802e00c04e7004801413e000200104f7000400313d8011004c4f500804f4030c01013cc0c200004f2000000f13c4071007c4f0020402f13bc09100f84ee13b402e13b009000b84ec139c01e13ac08000384ea01c000d13a406f00744e801fc02d138408f00784e6139000e139407000344e301bc00d138c4c900744e2132002d13844da00f04e0133c02c137c08e00704de01f800c137406e002c4dc01b401b136c07d00ac459023403d00fc4d901304d8134002c135c4d300704d601f800c135406e002c4d401b401b12c807d00704d212d000c134406e002c4b301b403c00f84cf00b04ce133401c133007e00704cc117000c132c06e002c4ca01b401b116807d007401f132002d00bc4c700f403f131804c131445f00f04c4117802c130c4b5006c4c2130402b130008d00ac4c0126c03b12fc09d012c4be02b405a12f44bc01284bb02b004a12ec4b900e84ba027002a10c408c00e84b812dc02a123008c00a448a12d803900ec480007001e12d000b12cc49d006c4b2127003b12c4456012c4b002b405a12bc4ad01284ae02b003a112409c01284ac129c03a12ac09c006844812a800912a44a8,
  0x1017863818dc04e17740b000b84ec18d801e18d45c4003863401c000d170c06f017c06118c805e0180631013805017c001f008462f00bc03118b804f175c62d017c06118b005e01805d500c803418a80220090619005801818a0006002062700140071898015005c625009062416a8014188c621000c622187c013187807500100061880003001461f004c61e1698023187408500c861c186c0221868084008861a186401216900740044618184c021168461700c403318580401854614008059f17e403000c859e0084023184803100cc611010061016b0030183c5fa000060e000000f183407100bc60c17ec03f182c0a1013c60a02c405e1824606013860802c003e181c0a000b8594024004e181460400f8603028003e180c60200b85d3024002d18045fc00f45c9180004d013c5ff017405f17f805c01785fd013004e14c403d00fc5ea00fc5f515e802000885f900005f8000000f17dc071007c5f6176803f17d45de013c5f402c405e17cc5f201385f102c004e17c45f000f8578028001e17bc5ec00385ee01c000d17b406f00745c201fc00d17ac5e500f45cd17a804d013c5e9017405f17a005c01785e7013004e179803c00f852f007401f179003d178c5e20134526178404d013c5e1017405f178005c01785df013004e145404e17745db00b84ec177001e15dc58f00f804013b402f00c45d900fc5d8165c04f175c0b101785d6175404e16580b000f85d4171802e174c5d100745d2172c02d172808f0078020174000d173c5cc00b45ce170003d173409f013456416ec01d007c5cb00b45ca16d803d172409f0134536172005d017c5c7017005e14d002e00c05c50078020171000d170c5b800745c2170404d15c85bb00b402f170004d16fc5bb01705be16f404c150c0ae00f05bc14ec01c154455e017405f16e805c01785b9013004e154801d007c5b700b402f16d804d16d45b301705b416c404c13140ae017405f16c805c01785b100f05b016b802c14805af007001e157802c00b85ad007001e15b803000c85ab0080022167001400585a9001000616a000300145a7004c015169802216944f900485a41618001168c58400445a201cc021168408300c05a01678020167c08200404f301c8020167459c004057f01c8000166c000003c59a01c401f15f059900bc031166003f01045970138596162403e165459100b8594164801d164c53900b4538023c01e008056800b8030164001e008058f003458e162c01d15d058d00b402f163003d149c544007401f162802d00bc52800f8040162002e00c058700780201390002001058500040031610011160c4f50084582020c030160458000804f4020801015fc0c2000057e000000f15f4071007c57c020402f13bc57b00fc04115e804e15e44fb00f857813e801e15dc568003857601c000d15d406f007457401fc03d15cc4d9013457202bc05c15c4570,
  0x1005070001d80031bfc6fe004c6f501d40431bf46fb01486fc1be404219e40a4014c0551be805201506f900486e71be000200106f700040031b940131bd46f2010c6eb1bd005301546f301480541ba402300946f1010c6ac1b400441bbc6dd00906831bb80131bb46de00cc6ec1b840431bac0a501486ea1ba40421b800a400886e81a8c0121b9c07400046e61b940111a8807301046e41a580501b8c6e2010066c02880101a740c201086e01b7c022186865e00c8034186c02300946ae00d00361a08025009c6db00d46da1ae80451b640a701506d81b5c0441b580a601106d61b540341ae009600cc6d41b440431ad46d3014c0551b4805201506b2010c0451b4005301546cf01480541b3804201106b000d80381b3002600a06be006801c1b280091b246c800600fd1a40019006c6c700a06c61a4400800046c5001c0091b100171b0c68d009c6c202240361b046c000986bf02200261afc6be005868b01e00151af46bc00946851aec025009c6bb00d40371ae80441ae469300d06b81a480231adc6ae00cc6b602540431ad40a501486b41ac80421acc0a400c866102500421ac46b000c86a902500311a9c6af01040431a580331ab4663010c6ac02940521aac6aa010866202900321aa46a400846a81a5c0311a9c093010465b1a98051014c6a50140052196002200906a300446a21a600411a8469601406a01a7c04018540a2008069e1a680101a74072000069c000000f1a6c071007c63a02040001a64000003c63b01c4021008c697010464b1a58051014c69501400521a50040010865600d00361a480240098667006001a1a40008000468f001c0091a38017006468d009868c18a40161a2c689001468a1a1c0151a1807700180081a20005001c687005468618940251a1408700d06841a080241a0c086005062301d80241a04667005068001d800319fc67e004c66601d402319f467b00c867c19c8022169408400cc03519e804219e4673004867819d800119dc674004465d01cc0020010675000400319d0031197066d00c803419c801219c44f8000467019bc0111860073008458219b803100cc66d010066c19a001019ac0c2000066a000000f19a4071007c5f6020403000c8580004c66619940231874664008c025199003300d4663010866218ac032198465f00846601934031197009300880241978011197464e00c465c1858041196c0a3014065a196004019640a200c060f0248040195c65600c064802480001954000003c65401c403f1910653013c051194805f01846510178060194004e014064f00f80401808021008c64d00c464c1844041192c0a3014064a192404018400a200c064818f8000191c000003c64601c402f191464300fc644028404f17d0633013c64218cc05e1904640013857902c003e18fc4fa00785ef1740020008863d004057f18f000f18ec630007c63a18bc04f18e4633,
  0x10000758000000f1d5c07100787561d5000e1d54070003475301bc00d1d4c75000707521cbc00c1d4406e002c72e01b401d007c74f00b074e1cc001b1d3472a00ac74c023403a1d2c74a00a872902300291c9c74900e403b1d200481d1c73100200011d18007002474500dc7441ce40471d0c0a901587421d040461d000a801187401cfc0361c2809800d473e1cf40451b6473c01140471cf0055015c73b01500561ce804401186d501187381cc80161cdc73500147361ccc0151c1807700180081cd0005001c73300d46da1c5c03600e072000e003a1c9401c007872f002c72e1cac01a1cb46ca002872c01b00091b2406b006c01d1ca802a1ca46cb00647281b1c0291c9c08b00e07261c940281b1808a00200011c900070024723009c7221c340361c84720009868c02200161c7c71d001471e1c6c0151af407700180081c70005001c71b009471a1c600341c6470e0090624021803500dc71701107161c3c0141c54713000c7141c440131bb407500100061c48003001471100cc71019e80431bf40a500d00361c380141a005a900dc0391c300461c2c6cd00d870a1c200251c246db00d46da025c02600a070700547061b700351c146f00114704029c0541c0c70201106ef02980241c046f6
]

def checkAll : Bool :=
  let init := initLists (Ring 6 16) 0 8
  checkWords 6 checkFinal words init.length (loadInit init 0 .nil)

theorem accepted : checkAll = true := by
  decide +kernel

private theorem main_der_of_check (k m s t w : ℕ) (ws : List ℕ)
    (h : checkWords w checkFinal ws (initLists (Ring k m) s t).length (loadInit (initLists (Ring k m) s t) 0 .nil) = true) :
    Der (Cls (Ring k m) s t) w ∅ := by
  intro R hinit hstep
  have hcs : ∀ c ∈ initLists (Ring k m) s t, R c.toFinset := by
    intro c hc
    exact hinit c.toFinset (mem_init_map (List.mem_map.mpr ⟨c, hc, rfl⟩))
  have hdb : (loadInit (initLists (Ring k m) s t) 0 .nil).All (fun c => R c.toFinset) :=
    loadInit_all (initLists (Ring k m) s t) 0 .nil trivial hcs
  exact checkWords_good w R hstep (checkFinal_good R) ws (initLists (Ring k m) s t).length
    (loadInit (initLists (Ring k m) s t) 0 .nil) hdb h

theorem main_der : Der (Cls (Ring 6 16) 0 8) 6 ∅ :=
  main_der_of_check 6 16 0 8 6 words accepted

end

end PEqualNP.Outside.L_lib_28532_aux

theorem PEqualNP.Outside.L_lib_28532 :
  ¬ (let Der : List (Finset (ℕ × Bool)) → ℕ → Finset (ℕ × Bool) → Prop := fun F w C =>
    ∀ R : Finset (ℕ × Bool) → Prop, (∀ D ∈ F, R D) →
      (∀ (C1 C2 : Finset (ℕ × Bool)) (x : ℕ), R C1 → R C2 → (x, true) ∈ C1 → (x, false) ∈ C2 →
        (¬ ∃ y : ℕ, (y, true) ∈ C1.erase (x, true) ∪ C2.erase (x, false) ∧
          (y, false) ∈ C1.erase (x, true) ∪ C2.erase (x, false)) →
        (C1.erase (x, true) ∪ C2.erase (x, false)).card ≤ w →
        R (C1.erase (x, true) ∪ C2.erase (x, false))) →
      R C
  let Cls : List (List ℕ) → ℕ → ℕ → List (Finset (ℕ × Bool)) := fun N s t =>
    ([{(s, true)}, {(t, false)}] : List (Finset (ℕ × Bool))) ++
    (List.range N.length).map (fun w => (insert (w, false) ((N.getD w []).toFinset.image (fun y => (y, true))) : Finset (ℕ × Bool))) ++
    (List.range N.length).map (fun w => (insert (w, true) ((N.getD w []).toFinset.image (fun y => (y, false))) : Finset (ℕ × Bool)))
  let Ring : ℕ → ℕ → List (List ℕ) := fun k m =>
    (List.range (k * m)).map (fun v =>
      ((v / m) * m + (v % m + 1) % m) ::
        ((if (v % m) % 2 = 0 ∧ v / m + 1 < k then [v + m] else ([] : List ℕ)) ++
         (if (v % m) % 2 = 1 ∧ 1 ≤ v / m then [v - m] else ([] : List ℕ))))
  ¬ Der (Cls (Ring 6 16) 0 8) 6 ∅) := by
  intro hnot
  exact hnot PEqualNP.Outside.L_lib_28532_aux.main_der
