import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_573

section Live

variable {α : Type} [DecidableEq α]

def build (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, available => goal ∈ available
  | k + 1, available => build ops goal k available ∨
    ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧
      ∃ z ∈ ops a b, build ops goal k (insert z available)

def live (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k + 1, s => live ops goal k s ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest)

theorem compress {ops : α → α → Finset α} {goal : α} {k : ℕ} {available : Finset α}
    (h : build ops goal k available) : ∃ s ⊆ available, live ops goal k s := by
  induction k generalizing available with
  | zero =>
    exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ available
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn
          apply sub
          intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ available := by
          intro hh
          exact sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ available := by
          intro u hu
          have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ available := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

theorem live_card {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal k s) : s.card ≤ k + 1 := by
  induction k generalizing s with
  | zero => change s = {goal} at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
      have htail := ih tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      have h₁ := Finset.card_insert_le a (insert b rest)
      have h₂ := Finset.card_insert_le b rest
      omega

theorem live_separates {ops : α → α → Finset α} {goal : α} (D : α → Prop)
    (hd : D goal) (hops : ∀ a b, ∀ z ∈ ops a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset α} (h : live ops goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hops a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩

theorem first_live {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal (k + 1) s) :
    s = {goal} ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | step
    · rcases ih skip with done | ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, tail⟩
      · exact .inl done
      · exact .inr ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, Or.inl tail⟩
    · exact .inr step

end Live

abbrev W := BitVec 64

def ops (x y : W) : List W := [x &&& y, x ||| y, x &&& ~~~y, y &&& ~~~x]
def sep (x : W) : BitVec 32 := ((x >>> 32) ^^^ x).setWidth 32
def cuts (ws : List W) : BitVec 32 := ws.foldr (fun w v => sep w ||| v) 0
def goal : W := (-1 : BitVec 32) ++ (0 : BitVec 32)
def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

theorem pick_one {α : Type} {a : α} {ws : List α} (h : a ∈ ws) :
    ∃ rest, (a, rest) ∈ singles ws ∧ ws.Perm (a :: rest) := by
  induction ws with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with e | h
    · subst x; exact ⟨xs, by simp [singles], .refl _⟩
    · obtain ⟨rest, hm, hp⟩ := ih h
      refine ⟨x :: rest, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(a, rest), hm, rfl⟩), ?_⟩
      exact (hp.cons x).trans (.swap _ _ _)

theorem pick_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hne : a ≠ b) :
    ∃ rest, ((a, b, rest) ∈ pairs ws ∨ (b, a, rest) ∈ pairs ws) ∧
      ws.Perm (a :: b :: rest) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with h | ha
    · subst x
      obtain ⟨r, hm, hp⟩ := pick_one ((List.mem_cons.mp hb).resolve_left (Ne.symm hne))
      exact ⟨r, .inl (List.mem_append_left _ (List.mem_map.mpr ⟨(b, r), hm, rfl⟩)), hp.cons a⟩
    · rcases List.mem_cons.mp hb with h | hb
      · subst x
        obtain ⟨r, hm, hp⟩ := pick_one (ws := xs) (a := a) (by assumption)
        exact ⟨r, .inr (List.mem_append_left _ (List.mem_map.mpr ⟨(a, r), hm, rfl⟩)),
          (hp.cons b).trans (.swap _ _ _)⟩
      · obtain ⟨r, hm, hp⟩ := ih ha hb
        refine ⟨x :: r, ?_,
          (hp.cons x).trans ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons a))⟩
        rcases hm with hm | hm
        · exact .inl (List.mem_append_right _ (List.mem_map.mpr ⟨(a, b, r), hm, rfl⟩))
        · exact .inr (List.mem_append_right _ (List.mem_map.mpr ⟨(b, a, r), hm, rfl⟩))

abbrev basicOps (a b : W) : Finset W := (ops a b).toFinset

def differs (i : Fin 32) (w : W) : Prop :=
  w.getLsbD (32+i.val) ≠ w.getLsbD i.val

theorem ops_differs (i : Fin 32) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  by_contra! fail
  obtain ⟨ha,hb⟩ := fail
  apply hd
  unfold differs at ha hb
  simp only [not_not] at ha hb
  have hi : 32+i.val < 64 := by omega
  have hi' : i.val < 64 := by omega
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, hi', decide_true,
      Bool.true_and, ha, hb]

theorem cuts_spec (ws : List W) (i : Fin 32) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have bx (p q : Bool) : Bool.xor p q = true ↔ p ≠ q := by cases p <;> cases q <;> decide
    simp [sep, i.isLt, differs, Nat.add_comm, bx]

theorem cuts_full {g : W} (hg : g = goal ∨ g = ~~~goal) {k : ℕ} {ws : List W}
    (h : live basicOps g k ws.toFinset) : cuts ws = -1 := by
  have hd : ∀ i, differs i g := by rcases hg with rfl | rfl <;> unfold differs <;> decide +kernel
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (hd ⟨j,hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 32)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

theorem ops_swap (a b : W) : basicOps a b = basicOps b a := by
  ext z
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
  rw [BitVec.and_comm a b, BitVec.or_comm a b]
  tauto

def keepChoices (a b : W) (r : List W) : List (List W) := [r, a :: r, b :: r, a :: b :: r]

theorem recover_kept {ws r : List W} {a b : W} {needed : Finset W}
    (hp : ws.Perm (a :: b :: r)) (hn : ws.Nodup)
    (hs : ws.toFinset = insert a (insert b needed)) :
    ∃ kept ∈ keepChoices a b r, kept.Nodup ∧ kept.toFinset = needed := by
  have habr := hp.nodup_iff.mp hn
  have hbase : ws.toFinset = insert a (insert b r.toFinset) := by
    ext v
    simp [hp.mem_iff]
  have henne : ∀ v, v ∈ r ↔ v ∈ needed ∧ v ≠ a ∧ v ≠ b := by
    intro v
    have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b needed) := by
      rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons, List.mem_cons, not_or] at habr
    grind
  by_cases ha : a ∈ needed <;> by_cases hb : b ∈ needed
  · refine ⟨a :: b :: r, by simp [keepChoices], habr, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨a :: r, by simp [keepChoices], ?_, ?_⟩
    · simp_all [List.nodup_cons]
    · ext v; simp [henne]; grind
  · refine ⟨b :: r, by simp [keepChoices], (List.nodup_cons.mp habr).2, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨r, by simp [keepChoices], (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2, ?_⟩
    ext v; simp [henne]; grind

theorem singleton_list {goal : W} {ws : List W} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) : ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

noncomputable section Fast

def M120 : ℕ := (2 ^ 64 - 1)
def M60 : ℕ := (2 ^ 32 - 1)
def P60 : ℕ := (2 ^ 32)
def gN : ℕ := ((2 ^ 32 - 1) * 2 ^ 32)

def nsep (x : ℕ) : ℕ := Nat.mod (Nat.xor (Nat.shiftRight x 32) x) P60

def ncuts (ws : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.lor (nsep w) ih) ws

def len (ws : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) ws

def nisGoal (ws : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun w t _ => List.rec (motive := fun _ => Bool)
      (Bool.rec (Nat.beq w M60) true (Nat.beq w gN)) (fun _ _ _ => false) t) ws

def frc (w : ℕ) (k : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (k Nat.zero) (fun m _ => k (Nat.succ m)) w

def revK (xs : List ℕ) (acc : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => List ℕ → Bool) (fun acc => k acc) (fun x _ ih acc => ih (x :: acc))
    xs acc

def insK (w : ℕ) (l : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => (List ℕ → Bool) → Bool) (fun k => k [w])
    (fun x xs ih k => Bool.rec (ih (fun l2 => k (x :: l2))) (k (w :: x :: xs)) (Nat.ble w x)) l k

def call (next : List ℕ → Bool) (c : List ℕ) : Bool := Bool.rec false true (next c)

def orB (x y : Bool) : Bool := Bool.rec y true x

def one0 (next : List ℕ → Bool) (base : ℕ) (pre mid post : List ℕ) (w : ℕ) : Bool :=
  Bool.rec false
    (frc w (fun w2 => revK mid post (fun m => revK pre m (fun r =>
      insK w2 r (fun c => call next c)))))
    (Nat.beq (Nat.lor (nsep w) base) M60)

def pair0 (next : List ℕ → Bool) (a b _sa _sb base : ℕ) (pre mid post : List ℕ) : Bool :=
  orB (one0 next base pre mid post (Nat.land a b))
  (orB (one0 next base pre mid post (Nat.lor a b))
  (orB (one0 next base pre mid post (Nat.land a (Nat.sub M120 b)))
    (one0 next base pre mid post (Nat.land b (Nat.sub M120 a)))))

def reb (pre mid post : List ℕ) (k : List ℕ → Bool) : Bool :=
  revK mid post (fun m => revK pre m k)

def oneG (next : List ℕ → Bool) (extra a b sa sb base : ℕ) (pre mid post : List ℕ) (w : ℕ) :
    Bool :=
  frc w (fun w2 =>
    orB (Bool.rec false (reb pre mid post (fun r => insK w2 r (fun c => call next c)))
      (Nat.beq (Nat.lor (nsep w2) base) M60))
    (orB (Bool.rec false
        (reb pre mid post (fun r => insK a r (fun r1 => insK w2 r1 (fun c => call next c))))
      (Nat.beq (Nat.lor (Nat.lor (nsep w2) base) sa) M60))
    (orB (Bool.rec false
        (reb pre mid post (fun r => insK b r (fun r1 => insK w2 r1 (fun c => call next c))))
      (Nat.beq (Nat.lor (Nat.lor (nsep w2) base) sb) M60))
      (Bool.rec false
        (reb pre mid post (fun r =>
          insK b r (fun r1 => insK a r1 (fun r2 => insK w2 r2 (fun c => call next c)))))
        (Nat.ble 2 extra)))))

def pairG (next : List ℕ → Bool) (extra a b sa sb base : ℕ) (pre mid post : List ℕ) : Bool :=
  orB (oneG next extra a b sa sb base pre mid post (Nat.land a b))
  (orB (oneG next extra a b sa sb base pre mid post (Nat.lor a b))
  (orB (oneG next extra a b sa sb base pre mid post (Nat.land a (Nat.sub M120 b)))
    (oneG next extra a b sa sb base pre mid post (Nat.land b (Nat.sub M120 a)))))

def innerAux (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool) (a sa : ℕ)
    (pre : List ℕ) (preCut : ℕ) (rest mid : List ℕ) (midCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun b post ih mid midCut =>
      Bool.rec (ih (b :: mid) (Nat.lor midCut (nsep b))) true
        (P a b sa (nsep b) (Nat.lor (Nat.lor preCut midCut) (ncuts post)) pre mid post))
    rest mid midCut

def outerAux (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool) (ws pre : List ℕ)
    (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre preCut =>
      Bool.rec (ih (a :: pre) (Nat.lor preCut (nsep a))) true
        (innerAux P a (nsep a) pre preCut rest [] 0))
    ws pre preCut

def stepF (k1 : ℕ) (next : List ℕ → Bool) (ws : List ℕ) : Bool :=
  Bool.rec
    (Bool.rec (outerAux (pairG next (Nat.sub (Nat.succ (Nat.succ k1)) (len ws))) ws [] 0)
      (outerAux (pair0 next) ws [] 0) (Nat.beq (len ws) (Nat.succ (Nat.succ k1))))
    true (nisGoal ws)

def nopt (k : ℕ) (ws : List ℕ) : Bool :=
  Nat.rec (motive := fun _ => List ℕ → Bool) (fun ws => nisGoal ws)
    (fun k1 ih ws => stepF k1 ih ws) k ws

def ins (w : ℕ) : List ℕ → List ℕ
  | [] => [w]
  | x :: xs => if Nat.ble w x = true then w :: x :: xs else x :: ins w xs

def cutR (l : List ℕ) : ℕ := l.foldr (fun x c => Nat.lor c (nsep x)) 0

def baseOf (pre mid post : List ℕ) : ℕ := Nat.lor (Nat.lor (cutR pre) (cutR mid)) (ncuts post)

def rOf (pre mid post : List ℕ) : List ℕ := pre.reverse ++ (mid.reverse ++ post)

def opsN (a b : ℕ) : List ℕ :=
  [Nat.land a b, Nat.lor a b, Nat.land a (Nat.sub M120 b), Nat.land b (Nat.sub M120 a)]

abbrev Split := List ℕ × ℕ × List ℕ × ℕ × List ℕ

def innerS (pre : List ℕ) (a : ℕ) : List ℕ → List ℕ → List Split
  | [], _ => []
  | b :: post, mid => (pre, a, mid, b, post) :: innerS pre a post (b :: mid)

def outerS : List ℕ → List ℕ → List Split
  | [], _ => []
  | a :: rest, pre => innerS pre a rest [] ++ outerS rest (a :: pre)

def kids0 (base : ℕ) (r : List ℕ) (w : ℕ) : List (List ℕ) :=
  if Nat.beq (Nat.lor (nsep w) base) M60 = true then [ins w r] else []

def kidsG (extra a b sa sb base : ℕ) (r : List ℕ) (w : ℕ) : List (List ℕ) :=
  (if Nat.beq (Nat.lor (nsep w) base) M60 = true then [ins w r] else []) ++
  ((if Nat.beq (Nat.lor (Nat.lor (nsep w) base) sa) M60 = true then [ins w (ins a r)] else []) ++
  ((if Nat.beq (Nat.lor (Nat.lor (nsep w) base) sb) M60 = true then [ins w (ins b r)] else []) ++
   (if Nat.ble 2 extra = true then [ins w (ins a (ins b r))] else [])))

def kidsPair0 (t : Split) : List (List ℕ) :=
  (opsN t.2.1 t.2.2.2.1).flatMap (kids0 (baseOf t.1 t.2.2.1 t.2.2.2.2) (rOf t.1 t.2.2.1 t.2.2.2.2))

def kidsPairG (extra : ℕ) (t : Split) : List (List ℕ) :=
  (opsN t.2.1 t.2.2.2.1).flatMap
    (kidsG extra t.2.1 t.2.2.2.1 (nsep t.2.1) (nsep t.2.2.2.1) (baseOf t.1 t.2.2.1 t.2.2.2.2)
      (rOf t.1 t.2.2.1 t.2.2.2.2))

def kidsL (k1 : ℕ) (ws : List ℕ) : List (List ℕ) :=
  if Nat.beq (len ws) (Nat.succ (Nat.succ k1)) = true then (outerS ws []).flatMap kidsPair0
  else (outerS ws []).flatMap (kidsPairG (Nat.sub (Nat.succ (Nat.succ k1)) (len ws)))

theorem brec {α : Type} (f t : α) (c : Bool) :
    (Bool.rec (motive := fun _ => α) f t c) = if c = true then t else f := by
  cases c <;> rfl

theorem frc_eq (w : ℕ) (k : ℕ → Bool) : frc w k = k w := by
  cases w <;> rfl

theorem revK_eq (xs : List ℕ) : ∀ (acc : List ℕ) (k : List ℕ → Bool),
    revK xs acc k = k (xs.reverse ++ acc) := by
  induction xs with
  | nil => intro acc k; rfl
  | cons x xs ih =>
    intro acc k
    have e : revK (x :: xs) acc k = revK xs (x :: acc) k := rfl
    rw [e, ih]
    simp

theorem insK_eq (w : ℕ) (l : List ℕ) : ∀ k : List ℕ → Bool, insK w l k = k (ins w l) := by
  induction l with
  | nil => intro k; rfl
  | cons x xs ih =>
    intro k
    have e : insK w (x :: xs) k =
        Bool.rec (insK w xs (fun l2 => k (x :: l2))) (k (w :: x :: xs)) (Nat.ble w x) := rfl
    rw [e, brec, ih]
    by_cases h : Nat.ble w x = true <;> simp [ins, h]

theorem call_eq (next : List ℕ → Bool) (c : List ℕ) : call next c = next c := by
  unfold call
  cases next c <;> rfl

theorem orB_eq (x y : Bool) : orB x y = (x || y) := by
  cases x <;> rfl

theorem one0_eq (next : List ℕ → Bool) (base : ℕ) (pre mid post : List ℕ) (w : ℕ) :
    one0 next base pre mid post w = (kids0 base (rOf pre mid post) w).any next := by
  unfold one0 kids0 rOf
  rw [brec]
  generalize Nat.beq (Nat.lor (nsep w) base) M60 = c
  cases c <;> simp [frc_eq, revK_eq, insK_eq, call_eq]

theorem oneG_eq (next : List ℕ → Bool) (extra a b sa sb base : ℕ) (pre mid post : List ℕ)
    (w : ℕ) :
    oneG next extra a b sa sb base pre mid post w =
      (kidsG extra a b sa sb base (rOf pre mid post) w).any next := by
  unfold oneG kidsG rOf reb
  simp only [frc_eq, revK_eq, insK_eq, call_eq, orB_eq, brec, List.any_append]
  generalize Nat.beq (Nat.lor (nsep w) base) M60 = c1
  generalize Nat.beq (Nat.lor (Nat.lor (nsep w) base) sa) M60 = c2
  generalize Nat.beq (Nat.lor (Nat.lor (nsep w) base) sb) M60 = c3
  generalize Nat.ble 2 extra = c4
  cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> simp

theorem pair0_eq (next : List ℕ → Bool) (a b sa sb base : ℕ) (pre mid post : List ℕ) :
    pair0 next a b sa sb base pre mid post =
      ((opsN a b).flatMap (kids0 base (rOf pre mid post))).any next := by
  unfold pair0 opsN
  simp only [orB_eq, one0_eq, List.flatMap_cons, List.flatMap_nil, List.any_append,
    List.any_nil, Bool.or_false]

theorem pairG_eq (next : List ℕ → Bool) (extra a b sa sb base : ℕ) (pre mid post : List ℕ) :
    pairG next extra a b sa sb base pre mid post =
      ((opsN a b).flatMap (kidsG extra a b sa sb base (rOf pre mid post))).any next := by
  unfold pairG opsN
  simp only [orB_eq, oneG_eq, List.flatMap_cons, List.flatMap_nil, List.any_append,
    List.any_nil, Bool.or_false]

def HP (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool) (t : Split) : Bool :=
  P t.2.1 t.2.2.2.1 (nsep t.2.1) (nsep t.2.2.2.1) (baseOf t.1 t.2.2.1 t.2.2.2.2)
    t.1 t.2.2.1 t.2.2.2.2

theorem innerAux_eq (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool) (a : ℕ)
    (pre : List ℕ) : ∀ rest mid : List ℕ,
    innerAux P a (nsep a) pre (cutR pre) rest mid (cutR mid) =
      (innerS pre a rest mid).any (HP P) := by
  intro rest
  induction rest with
  | nil => intro mid; rfl
  | cons b post ih =>
    intro mid
    have e : innerAux P a (nsep a) pre (cutR pre) (b :: post) mid (cutR mid) =
        Bool.rec (innerAux P a (nsep a) pre (cutR pre) post (b :: mid)
            (Nat.lor (cutR mid) (nsep b)))
          true (P a b (nsep a) (nsep b) (Nat.lor (Nat.lor (cutR pre) (cutR mid)) (ncuts post))
            pre mid post) := rfl
    have c : Nat.lor (cutR mid) (nsep b) = cutR (b :: mid) := rfl
    rw [e, brec, c, ih]
    simp only [innerS, List.any_cons, HP, baseOf]
    cases P a b (nsep a) (nsep b) (Nat.lor (Nat.lor (cutR pre) (cutR mid)) (ncuts post))
      pre mid post <;> simp

theorem outerAux_eq (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool) :
    ∀ ws pre : List ℕ, outerAux P ws pre (cutR pre) = (outerS ws pre).any (HP P) := by
  intro ws
  induction ws with
  | nil => intro pre; rfl
  | cons a rest ih =>
    intro pre
    have e : outerAux P (a :: rest) pre (cutR pre) =
        Bool.rec (outerAux P rest (a :: pre) (Nat.lor (cutR pre) (nsep a))) true
          (innerAux P a (nsep a) pre (cutR pre) rest [] 0) := rfl
    have c : Nat.lor (cutR pre) (nsep a) = cutR (a :: pre) := rfl
    have z : (0 : ℕ) = cutR [] := rfl
    rw [e, brec, c, ih, z, innerAux_eq]
    simp only [outerS, List.any_append]
    cases (innerS pre a rest []).any (HP P) <;> simp

theorem HP_pair0 (next : List ℕ → Bool) :
    HP (pair0 next) = fun t => (kidsPair0 t).any next := by
  funext t
  simp only [HP, pair0_eq, kidsPair0]

theorem HP_pairG (next : List ℕ → Bool) (extra : ℕ) :
    HP (pairG next extra) = fun t => (kidsPairG extra t).any next := by
  funext t
  simp only [HP, pairG_eq, kidsPairG]

theorem stepF_eq (k1 : ℕ) (next : List ℕ → Bool) (ws : List ℕ) :
    stepF k1 next ws = (nisGoal ws || (kidsL k1 ws).any next) := by
  have z : (0 : ℕ) = cutR [] := rfl
  unfold stepF kidsL
  rw [brec, brec, z, outerAux_eq, outerAux_eq, HP_pair0, HP_pairG]
  cases nisGoal ws
  · cases Nat.beq (len ws) (Nat.succ (Nat.succ k1)) <;> simp [List.any_flatMap]
  · simp

theorem nopt_zero (ws : List ℕ) : nopt 0 ws = nisGoal ws := rfl

theorem nopt_succ (k : ℕ) (ws : List ℕ) :
    nopt (k + 1) ws = (nisGoal ws || (kidsL k ws).any (nopt k)) := by
  rw [← stepF_eq]
  rfl

end Fast

noncomputable section Bridge

theorem beq_of_eq {a b : ℕ} (h : a = b) : Nat.beq a b = true := h ▸ Nat.beq_refl a

theorem negOne60 : (-1 : BitVec 32).toNat = M60 := by decide

theorem nsep_toNat (w : W) : nsep w.toNat = (sep w).toNat := by
  simp only [nsep, sep, BitVec.toNat_setWidth, BitVec.toNat_xor, BitVec.toNat_ushiftRight]
  rfl

theorem ncuts_cons (w : ℕ) (ws : List ℕ) : ncuts (w :: ws) = Nat.lor (nsep w) (ncuts ws) := rfl

theorem cuts_cons (a : W) (l : List W) : cuts (a :: l) = sep a ||| cuts l := rfl

theorem ncuts_map (l : List W) : ncuts (l.map BitVec.toNat) = (cuts l).toNat := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, ncuts_cons, cuts_cons, BitVec.toNat_or, ih, nsep_toNat]
    rfl

theorem ncuts_append (l1 l2 : List ℕ) : ncuts (l1 ++ l2) = Nat.lor (ncuts l1) (ncuts l2) := by
  induction l1 with
  | nil =>
    have e : ncuts ([] : List ℕ) = 0 := rfl
    rw [List.nil_append, e]
    exact (Nat.zero_or _).symm
  | cons a l ih =>
    rw [List.cons_append, ncuts_cons, ih, ncuts_cons]
    exact (Nat.or_assoc _ _ _).symm

theorem cutR_eq (l : List ℕ) : cutR l = ncuts l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have e : cutR (a :: l) = Nat.lor (cutR l) (nsep a) := rfl
    rw [e, ih, ncuts_cons]
    exact Nat.or_comm _ _

theorem ncuts_reverse (l : List ℕ) : ncuts l.reverse = ncuts l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have e1 : ncuts [a] = nsep a ||| 0 := rfl
    have e2 : ncuts (a :: l) = nsep a ||| ncuts l := rfl
    rw [List.reverse_cons, ncuts_append, ih, e1, e2]
    change (ncuts l ||| (nsep a ||| 0)) = (nsep a ||| ncuts l)
    rw [Nat.or_zero, Nat.or_comm]

theorem baseOf_map (xs ys zs : List W) :
    baseOf (xs.map BitVec.toNat).reverse (ys.map BitVec.toNat).reverse (zs.map BitVec.toNat) =
      (cuts (xs ++ (ys ++ zs))).toNat := by
  rw [← ncuts_map, List.map_append, List.map_append, ncuts_append, ncuts_append]
  unfold baseOf
  rw [cutR_eq, cutR_eq, ncuts_reverse, ncuts_reverse]
  exact Nat.or_assoc _ _ _

theorem opsN_map (a b : W) : opsN a.toNat b.toNat = (ops a b).map BitVec.toNat := by
  simp only [opsN, ops, List.map_cons, List.map_nil, BitVec.toNat_and, BitVec.toNat_or,
    BitVec.toNat_not]
  rfl

theorem len_eq (l : List ℕ) : len l = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have e : len (a :: l) = Nat.succ (len l) := rfl
    rw [e, ih]
    rfl

def insW (w : W) : List W → List W
  | [] => [w]
  | x :: xs => if Nat.ble w.toNat x.toNat = true then w :: x :: xs else x :: insW w xs

theorem insW_map (w : W) (l : List W) :
    (insW w l).map BitVec.toNat = ins w.toNat (l.map BitVec.toNat) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [insW, ins, List.map_cons]
    split_ifs
    · rfl
    · rw [List.map_cons, ih]

theorem insW_perm (w : W) (l : List W) : (insW w l).Perm (w :: l) := by
  induction l with
  | nil => exact .refl _
  | cons x xs ih =>
    simp only [insW]
    split_ifs
    · exact .refl _
    · exact (ih.cons x).trans (.swap _ _ _)

theorem mem_innerS (pre : List ℕ) (a b : ℕ) (zs : List ℕ) : ∀ ys mid : List ℕ,
    (pre, a, ys.reverse ++ mid, b, zs) ∈ innerS pre a (ys ++ b :: zs) mid := by
  intro ys
  induction ys with
  | nil => intro mid; simp [innerS]
  | cons y ys ih =>
    intro mid
    simp only [List.cons_append, innerS, List.reverse_cons, List.append_assoc]
    exact List.mem_cons_of_mem _ (ih (y :: mid))

theorem mem_outerS (a b : ℕ) (ys zs : List ℕ) : ∀ xs pre : List ℕ,
    (xs.reverse ++ pre, a, ys.reverse, b, zs) ∈ outerS (xs ++ a :: (ys ++ b :: zs)) pre := by
  intro xs
  induction xs with
  | nil =>
    intro pre
    simp only [List.nil_append, List.reverse_nil, outerS]
    exact List.mem_append_left _ (by simpa using mem_innerS pre a b zs ys [])
  | cons x xs ih =>
    intro pre
    simp only [List.cons_append, outerS, List.reverse_cons, List.append_assoc]
    exact List.mem_append_right _ (ih (x :: pre))

theorem split_two {α : Type} {a b : α} {l : List α} (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) :
    (∃ xs ys zs, l = xs ++ a :: (ys ++ b :: zs)) ∨ (∃ xs ys zs, l = xs ++ b :: (ys ++ a :: zs)) := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem ha
  rcases List.mem_append.mp hb with h | h
  · obtain ⟨s1, s2, rfl⟩ := List.append_of_mem h
    exact .inr ⟨s1, s2, t, by simp⟩
  · rcases List.mem_cons.mp h with h | h
    · exact absurd h.symm hne
    · obtain ⟨t1, t2, rfl⟩ := List.append_of_mem h
      exact .inl ⟨s, t1, t2, rfl⟩

theorem nisGoal_goal {g : W} (hg : g = goal ∨ g = ~~~goal) : nisGoal [g.toNat] = true := by
  rcases hg with rfl | rfl <;> decide +kernel

theorem mem_kids0 {base w : ℕ} {r : List ℕ} (h : Nat.beq (Nat.lor (nsep w) base) M60 = true) :
    ins w r ∈ kids0 base r w := by
  unfold kids0
  rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
  exact List.mem_singleton.mpr rfl

theorem mem_kidsG1 {extra a b sa sb base w : ℕ} {r : List ℕ}
    (h : Nat.beq (Nat.lor (nsep w) base) M60 = true) :
    ins w r ∈ kidsG extra a b sa sb base r w := by
  unfold kidsG
  refine List.mem_append_left _ ?_
  rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
  exact List.mem_singleton.mpr rfl

theorem mem_kidsG2 {extra a b sa sb base w : ℕ} {r : List ℕ}
    (h : Nat.beq (Nat.lor (Nat.lor (nsep w) base) sa) M60 = true) :
    ins w (ins a r) ∈ kidsG extra a b sa sb base r w := by
  unfold kidsG
  refine List.mem_append_right _ (List.mem_append_left _ ?_)
  rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
  exact List.mem_singleton.mpr rfl

theorem mem_kidsG3 {extra a b sa sb base w : ℕ} {r : List ℕ}
    (h : Nat.beq (Nat.lor (Nat.lor (nsep w) base) sb) M60 = true) :
    ins w (ins b r) ∈ kidsG extra a b sa sb base r w := by
  unfold kidsG
  refine List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ ?_))
  rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
  exact List.mem_singleton.mpr rfl

theorem mem_kidsG4 {extra a b sa sb base w : ℕ} {r : List ℕ} (h : Nat.ble 2 extra = true) :
    ins w (ins a (ins b r)) ∈ kidsG extra a b sa sb base r w := by
  unfold kidsG
  refine List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ ?_))
  rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
  exact List.mem_singleton.mpr rfl

theorem mem_kidsL {k : ℕ} {wsN : List ℕ} {t : Split} {w : ℕ} {c : List ℕ}
    (ht : t ∈ outerS wsN []) (hw : w ∈ opsN t.2.1 t.2.2.2.1)
    (h0 : Nat.beq (len wsN) (Nat.succ (Nat.succ k)) = true →
      c ∈ kids0 (baseOf t.1 t.2.2.1 t.2.2.2.2) (rOf t.1 t.2.2.1 t.2.2.2.2) w)
    (hG : ¬ Nat.beq (len wsN) (Nat.succ (Nat.succ k)) = true →
      c ∈ kidsG (Nat.sub (Nat.succ (Nat.succ k)) (len wsN)) t.2.1 t.2.2.2.1 (nsep t.2.1)
        (nsep t.2.2.2.1) (baseOf t.1 t.2.2.1 t.2.2.2.2) (rOf t.1 t.2.2.1 t.2.2.2.2) w) :
    c ∈ kidsL k wsN := by
  unfold kidsL
  split_ifs with hd
  · exact List.mem_flatMap.mpr ⟨t, ht, List.mem_flatMap.mpr ⟨w, hw, h0 hd⟩⟩
  · exact List.mem_flatMap.mpr ⟨t, ht, List.mem_flatMap.mpr ⟨w, hw, hG hd⟩⟩

theorem guard1 {z : W} {r : List W} (h : cuts (z :: r) = -1) :
    Nat.beq (Nat.lor (nsep z.toNat) (cuts r).toNat) M60 = true := by
  rw [cuts_cons] at h
  have e := congrArg BitVec.toNat h
  rw [BitVec.toNat_or, ← nsep_toNat, negOne60] at e
  exact beq_of_eq e

theorem guard2 {z a : W} {r : List W} (h : cuts (z :: a :: r) = -1) :
    Nat.beq (Nat.lor (Nat.lor (nsep z.toNat) (cuts r).toNat) (nsep a.toNat)) M60 = true := by
  rw [cuts_cons, cuts_cons] at h
  have e := congrArg BitVec.toNat h
  rw [BitVec.toNat_or, BitVec.toNat_or, ← nsep_toNat, ← nsep_toNat, negOne60] at e
  refine beq_of_eq (Eq.trans ?_ e)
  change (nsep z.toNat ||| (cuts r).toNat ||| nsep a.toNat) =
    (nsep z.toNat ||| (nsep a.toNat ||| (cuts r).toNat))
  rw [Nat.or_assoc, Nat.or_comm (cuts r).toNat]

theorem child_of_split {g : W} (hg : g = goal ∨ g = ~~~goal) {k : ℕ} {ws xs ys zs : List W}
    {a b z : W} {needed : Finset W} (hn : ws.Nodup)
    (hsplit : ws = xs ++ a :: (ys ++ b :: zs)) (hz : z ∈ basicOps a b) (hout : z ∉ ws.toFinset)
    (hs : ws.toFinset = insert a (insert b needed))
    (tail : live basicOps g k (insert z needed)) :
    ∃ cW : List W, cW.Nodup ∧ cW.length ≤ k + 1 ∧ live basicOps g k cW.toFinset ∧
      cW.map BitVec.toNat ∈ kidsL k (ws.map BitVec.toNat) := by
  have p1 : (xs ++ a :: (ys ++ b :: zs)).Perm (a :: (xs ++ (ys ++ b :: zs))) := List.perm_middle
  have p2 : (xs ++ (ys ++ b :: zs)).Perm (b :: (xs ++ (ys ++ zs))) := by
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.perm_middle
  have perm : ws.Perm (a :: b :: (xs ++ (ys ++ zs))) := hsplit ▸ p1.trans (p2.cons a)
  obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept perm hn hs
  have hznew : z ∉ kept := by
    intro hu
    apply hout
    rw [hs]
    exact Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
  have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
  have hl2 : live basicOps g k (z :: kept).toFinset := by
    simpa [hfin] using tail
  have hc := live_card hl2
  rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
  have hcut := cuts_full hg hl2
  have hlen2 := perm.length_eq
  simp only [List.length_cons] at hlen2
  have hmap : ws.map BitVec.toNat = xs.map BitVec.toNat ++
      a.toNat :: (ys.map BitVec.toNat ++ b.toNat :: zs.map BitVec.toNat) := by
    rw [hsplit]
    simp
  have ht := mem_outerS a.toNat b.toNat (ys.map BitVec.toNat) (zs.map BitVec.toNat)
    (xs.map BitVec.toNat) []
  rw [List.append_nil, ← hmap] at ht
  have hzN : z.toNat ∈ opsN a.toNat b.toNat := by
    rw [opsN_map]
    exact List.mem_map_of_mem (List.mem_toFinset.mp hz)
  have hr : rOf (xs.map BitVec.toNat).reverse (ys.map BitVec.toNat).reverse
      (zs.map BitVec.toNat) = (xs ++ (ys ++ zs)).map BitVec.toNat := by
    simp [rOf]
  have hbase := baseOf_map xs ys zs
  have hlenN : len (ws.map BitVec.toNat) = ws.length := by
    rw [len_eq, List.length_map]
  have live_of (cW : List W) (hp : cW.Perm (z :: kept)) :
      cW.Nodup ∧ cW.length ≤ k + 1 ∧ live basicOps g k cW.toFinset := by
    refine ⟨hp.nodup_iff.mpr hnd, ?_, ?_⟩
    · rw [hp.length_eq, List.length_cons]
      exact hc
    · have e : cW.toFinset = (z :: kept).toFinset := List.toFinset_eq_of_perm _ _ hp
      rw [e]
      exact hl2
  simp only [keepChoices, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · refine ⟨insW z (xs ++ (ys ++ zs)), (live_of _ (insW_perm _ _)).1, (live_of _ (insW_perm _ _)).2.1,
      (live_of _ (insW_perm _ _)).2.2, ?_⟩
    rw [insW_map]
    refine mem_kidsL ht hzN ?_ ?_
    · intro _
      simp only [hr, hbase]
      exact mem_kids0 (guard1 hcut)
    · intro _
      simp only [hr, hbase]
      exact mem_kidsG1 (guard1 hcut)
  · have hp : (insW z (insW a (xs ++ (ys ++ zs)))).Perm (z :: a :: (xs ++ (ys ++ zs))) :=
      (insW_perm _ _).trans ((insW_perm _ _).cons z)
    refine ⟨_, (live_of _ hp).1, (live_of _ hp).2.1, (live_of _ hp).2.2, ?_⟩
    rw [insW_map, insW_map]
    refine mem_kidsL ht hzN ?_ ?_
    · intro hd
      exfalso
      rw [hlenN] at hd
      have := Nat.eq_of_beq_eq_true hd
      simp only [List.length_cons] at hc
      omega
    · intro _
      simp only [hr, hbase]
      exact mem_kidsG2 (guard2 hcut)
  · have hp : (insW z (insW b (xs ++ (ys ++ zs)))).Perm (z :: b :: (xs ++ (ys ++ zs))) :=
      (insW_perm _ _).trans ((insW_perm _ _).cons z)
    refine ⟨_, (live_of _ hp).1, (live_of _ hp).2.1, (live_of _ hp).2.2, ?_⟩
    rw [insW_map, insW_map]
    refine mem_kidsL ht hzN ?_ ?_
    · intro hd
      exfalso
      rw [hlenN] at hd
      have := Nat.eq_of_beq_eq_true hd
      simp only [List.length_cons] at hc
      omega
    · intro _
      simp only [hr, hbase]
      exact mem_kidsG3 (guard2 hcut)
  · have hp : (insW z (insW a (insW b (xs ++ (ys ++ zs))))).Perm
        (z :: a :: b :: (xs ++ (ys ++ zs))) :=
      (insW_perm _ _).trans (((insW_perm _ _).trans ((insW_perm _ _).cons a)).cons z)
    refine ⟨_, (live_of _ hp).1, (live_of _ hp).2.1, (live_of _ hp).2.2, ?_⟩
    rw [insW_map, insW_map, insW_map]
    simp only [List.length_cons] at hc
    refine mem_kidsL ht hzN ?_ ?_
    · intro hd
      exfalso
      rw [hlenN] at hd
      have := Nat.eq_of_beq_eq_true hd
      omega
    · intro _
      simp only [hr]
      refine mem_kidsG4 ?_
      rw [hlenN]
      apply Nat.ble_eq_true_of_le
      change 2 ≤ k + 2 - ws.length
      omega

theorem child_exists {g : W} (hg : g = goal ∨ g = ~~~goal) {k : ℕ} {ws : List W}
    (hn : ws.Nodup) (hl : live basicOps g (k + 1) ws.toFinset) :
    ws = [g] ∨ ∃ cW : List W, cW.Nodup ∧ cW.length ≤ k + 1 ∧ live basicOps g k cW.toFinset ∧
      cW.map BitVec.toNat ∈ kidsL k (ws.map BitVec.toNat) := by
  rcases first_live hl with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
  · exact .inl (singleton_list hn done)
  · right
    rcases split_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab with
      ⟨xs, ys, zs, e⟩ | ⟨xs, ys, zs, e⟩
    · exact child_of_split hg hn e hz hout hs tail
    · exact child_of_split hg hn e (ops_swap a b ▸ hz) hout
        (by rw [hs, Finset.insert_comm]) tail

theorem nopt_complete {g : W} (hg : g = goal ∨ g = ~~~goal) : ∀ (k : ℕ) (ws : List W),
    ws.Nodup → live basicOps g k ws.toFinset → nopt k (ws.map BitVec.toNat) = true := by
  intro k
  induction k with
  | zero =>
    intro ws hn h
    have e := singleton_list hn h
    rw [e]
    exact nisGoal_goal hg
  | succ k ih =>
    intro ws hn hl
    rw [nopt_succ]
    rcases child_exists hg hn hl with e | ⟨cW, hcn, _, hcl, hmem⟩
    · rw [e]
      have := nisGoal_goal hg
      simp only [List.map_cons, List.map_nil, this, Bool.true_or]
    · have := ih cW hcn hcl
      rw [Bool.or_eq_true]
      exact .inr (List.any_eq_true.mpr ⟨_, hmem, this⟩)

def rootsN (n : ℕ) (insN : List ℕ) : List (List ℕ) :=
  insN.sublists.filter (fun ws => Nat.ble ws.length (n + 1) && Nat.beq (ncuts ws) M60)

def allKids (m : ℕ) (insN : List ℕ) : List (List ℕ) := (rootsN (m + 1) insN).flatMap (kidsL m)

def isort (l : List ℕ) : List ℕ := l.foldr ins []

def sortK (l : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => (List ℕ → Bool) → Bool) (fun k => k [])
    (fun x _ ih k => ih (fun s => frc x (fun x2 => insK x2 s k))) l k

theorem sortK_eq (l : List ℕ) : ∀ k : List ℕ → Bool, sortK l k = k (isort l) := by
  induction l with
  | nil => intro k; rfl
  | cons x xs ih =>
    intro k
    have e : sortK (x :: xs) k = sortK xs (fun s => frc x (fun x2 => insK x2 s k)) := rfl
    rw [e, ih, frc_eq, insK_eq]
    rfl

def isortW (l : List W) : List W := l.foldr insW []

theorem isortW_map (l : List W) :
    (isortW l).map BitVec.toNat = isort (l.map BitVec.toNat) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have e1 : isortW (x :: xs) = insW x (isortW xs) := rfl
    have e2 : isort (x.toNat :: xs.map BitVec.toNat) =
        ins x.toNat (isort (xs.map BitVec.toNat)) := rfl
    rw [List.map_cons, e1, e2, insW_map, ih]

theorem isortW_perm (l : List W) : (isortW l).Perm l := by
  induction l with
  | nil => exact .refl _
  | cons x xs ih => exact (insW_perm x (isortW xs)).trans (ih.cons x)

def dead (m : ℕ) (c : List ℕ) : Bool := sortK c (fun c2 => Bool.rec true false (nopt m c2))

theorem dead_eq (m : ℕ) (c : List ℕ) : dead m c = !nopt m (isort c) := by
  unfold dead
  rw [sortK_eq, brec]
  cases nopt m (isort c) <;> rfl

theorem refute (m : ℕ) (inputs : List W) (hnd : inputs.Nodup)
    (h0 : (rootsN (m + 1) (inputs.map BitVec.toNat)).all (fun ws => !nisGoal ws) = true)
    (hk : (allKids m (inputs.map BitVec.toNat)).all (dead m) = true) :
    ∀ t, t = goal ∨ t = ~~~goal → build basicOps t (m + 1) inputs.toFinset → False := by
  intro g hg hb
  classical
  obtain ⟨s, hs, hl⟩ := compress hb
  let ws := inputs.filter (· ∈ s)
  have eq : ws.toFinset = s := by
    ext w
    simp only [ws, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (hs hw)
  have hnd2 : ws.Nodup := hnd.filter _
  have hl2 : live basicOps g (m + 1) ws.toFinset := eq.symm ▸ hl
  have sz := live_card hl2
  rw [List.toFinset_card_of_nodup hnd2] at sz
  have hroot : ws.map BitVec.toNat ∈ rootsN (m + 1) (inputs.map BitVec.toNat) := by
    unfold rootsN
    refine List.mem_filter.mpr ⟨List.mem_sublists.mpr ((List.filter_sublist).map _), ?_⟩
    rw [Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · apply Nat.ble_eq_true_of_le
      rw [List.length_map]
      exact sz
    · rw [ncuts_map, cuts_full hg hl2, negOne60]
      exact Nat.beq_refl _
  rcases child_exists hg hnd2 hl2 with e | ⟨cW, hcn, _, hcl, hmem⟩
  · have h1 := List.all_eq_true.mp h0 _ hroot
    rw [e] at h1
    have h2 := nisGoal_goal hg
    simp only [List.map_cons, List.map_nil, h2] at h1
    exact absurd h1 (by decide)
  · have hd := List.all_eq_true.mp hk _ (List.mem_flatMap.mpr ⟨_, hroot, hmem⟩)
    have hp := isortW_perm cW
    have e : (isortW cW).toFinset = cW.toFinset := List.toFinset_eq_of_perm _ _ hp
    have run := nopt_complete hg m (isortW cW) (hp.nodup_iff.mpr hcn) (e ▸ hcl)
    rw [isortW_map] at run
    rw [dead_eq, run] at hd
    exact absurd hd (by decide)

theorem all_chunk {α : Type} (p : α → Bool) (l : List α) (i n : ℕ)
    (h1 : ((l.drop i).take n).all p = true) (h2 : (l.drop (i + n)).all p = true) :
    (l.drop i).all p = true := by
  have e : (l.drop i).take n ++ l.drop (i + n) = l.drop i := by
    rw [← List.drop_drop]
    exact List.take_append_drop n (l.drop i)
  rw [← e, List.all_append, h1, h2]
  rfl

end Bridge
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def holds (av : Finset W) (z : W) : Prop :=
  z = 0 ∨ z = ~~~0 ∨ ∃ a ∈ av, z = a ∨ z = ~~~a

theorem holds_insert {av : Finset W} {z a : W} (h : holds av z) : holds (insert a av) z := by
  rcases h with h|h|⟨u,hu,he⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨u,Finset.mem_insert_of_mem hu,he⟩)

theorem holds_not {av : Finset W} {z : W} (h : holds av z) : holds av (~~~z) := by
  rcases h with rfl|rfl|⟨a,ha,he⟩
  · exact .inr (.inl rfl)
  · exact .inl BitVec.not_not
  · rcases he with he|he <;> rw [he]
    · exact .inr (.inr ⟨a, ha, .inr rfl⟩)
    · exact .inr (.inr ⟨a, ha, .inl BitVec.not_not⟩)

def reachable (av : Finset W) (z : W) : Prop :=
  holds av z ∨ ∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ w ∈ basicOps a b, holds (insert w av) z

theorem reachable_not {av : Finset W} {z : W} (h : reachable av z) : reachable av (~~~z) := by
  rcases h with h|⟨a,ha,b,hb,ne,w,hop,hw⟩
  · exact .inl (holds_not h)
  · exact .inr ⟨a,ha,b,hb,ne,w,hop,holds_not hw⟩

set_option maxRecDepth 5000 in
theorem and_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x &&& y) := by
  have const : holds av (0 : W) := .inl rfl
  have oldx := hx
  rcases hx with rfl|rfl|⟨a,ha,ea⟩
  · rw [show (0 : W) &&& y = 0 from BitVec.zero_and]; exact .inl const
  · change reachable av (BitVec.allOnes 64 &&& y)
    rw [BitVec.allOnes_and]; exact .inl hy
  rcases hy with rfl|rfl|⟨b,hb,eb⟩
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]; exact .inl const
  · change reachable av (x &&& BitVec.allOnes 64)
    rw [BitVec.and_allOnes]; exact .inl oldx
  by_cases h : a = b
  · subst b
    rcases ea with ea|ea <;> rcases eb with eb|eb <;> rw [ea,eb] <;>
      simp only [BitVec.and_self, BitVec.and_not_self, BitVec.not_and_self] <;>
      first | exact .inl const | exact .inl (.inr (.inr ⟨a,ha,.inl rfl⟩)) |
        exact .inl (.inr (.inr ⟨a,ha,.inr rfl⟩))
  have add (w : W) (hw : w ∈ basicOps a b) (z : W) (hz : z = w ∨ z = ~~~w) :
      reachable av z :=
    .inr ⟨a,ha,b,hb,h,w,hw,.inr (.inr ⟨w,Finset.mem_insert_self ..,hz⟩)⟩
  rcases ea with ea|ea <;> rcases eb with eb|eb <;> rw [ea,eb]
  · exact add _ (by simp [basicOps,ops] : a &&& b ∈ basicOps a b) _ (.inl rfl)
  · exact add _ (by simp [basicOps,ops] : a &&& ~~~b ∈ basicOps a b) _ (.inl rfl)
  · exact add _ (by simp [basicOps,ops] : b &&& ~~~a ∈ basicOps a b) _ (.inl (BitVec.and_comm ..))
  · exact add _ (by simp [basicOps,ops] : a ||| b ∈ basicOps a b) _ (.inr BitVec.not_or.symm)

theorem or_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x ||| y) := by
  simpa only [BitVec.not_and, BitVec.not_not] using reachable_not (and_reach (holds_not hx) (holds_not hy))

private def bit (k : Fin 64) (z : W) : Bool := z[k.val]
private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 64) :
    (w.map (bit k)).getD i false = bit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), bit]

def legal (g : Gate) : Prop := (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2

def action (w : List W) (g : Gate) : W := match g.op with
  | .not => ~~~(g.inputs.head?.map (fun i => w.getD i 0)).getD 0
  | .and => (g.inputs.map fun i => w.getD i 0).foldr (· &&& ·) (~~~0)
  | .or => (g.inputs.map fun i => w.getD i 0).foldr (· ||| ·) 0
  | _ => 0

set_option maxRecDepth 5000 in
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 64) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals have bit0 : (0 : W)[k.val] = false := by change (0#64)[k.val] = false; simp
  all_goals rcases hop with rfl|rfl|rfl <;>
    simp only [step, List.map_cons,List.map_nil,read_bit,List.map_append] <;>
    simp only [action, GateOp.eval, List.foldr_cons,List.foldr_nil,List.head?_cons,List.head?_nil,
      List.headD_cons,List.headD_nil,Option.map_some,Option.map_none,Option.getD_some,Option.getD_none,
      List.all_cons,List.all_nil,List.any_cons,List.any_nil,List.map_cons,List.map_nil,id_eq,
      Bool.and_true,Bool.or_false, bit,BitVec.getElem_and,BitVec.getElem_or,BitVec.getElem_not,
      bit0,Bool.not_false]

def isBinary (g : Gate) : Bool := match g.op with
  | .not => false
  | _ => true
def binaryCost (gs : List Gate) := (gs.filter isBinary).length

theorem available_read {av : Finset W} {w : List W} (hw : ∀ u ∈ w, holds av u) (i : ℕ) :
    holds av (w.getD i 0) := by
  by_cases h : i < w.length
  · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)]
    exact .inl rfl

set_option maxRecDepth 5000 in
theorem gate_reach (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (g : Gate) (hg : legal g) :
    if isBinary g then reachable av (action w g) else holds av (action w g) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals rcases hop with rfl|rfl|rfl <;> simp only [isBinary,Bool.false_eq_true,ite_false,ite_true,
    action,List.head?_nil,List.head?_cons,List.map_nil,List.map_cons,List.foldr_nil,List.foldr_cons,
    Option.map_none,Option.map_some,Option.getD_none,Option.getD_some,
    show ∀ x : W, x ||| (0 : W) = x from fun x => BitVec.or_zero,
    show ∀ x : W, x &&& ~~~0 = x from fun x => BitVec.and_allOnes]
  all_goals first
    | exact .inl (.inl rfl)
    | exact .inl (.inr (.inl rfl))
    | exact .inr (.inl rfl)
    | exact .inl (available_read hw _)
    | exact holds_not (available_read hw _)
    | exact and_reach (available_read hw _) (available_read hw _)
    | exact or_reach (available_read hw _) (available_read hw _)

set_option maxRecDepth 4000 in
theorem compile (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, legal g)
    (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (he : ∀ k, (gs.foldl step (w.map (bit k))).getD out false = bit k (~~~goal)) :
    ∃ t, (t = goal ∨ t = ~~~goal) ∧ build basicOps t (binaryCost gs) av := by
  induction gs generalizing w av with
  | nil =>
    have hv : w.getD out 0 = ~~~goal := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [List.foldl_nil, read_bit, bit] using he ⟨i,hi⟩
    have h := hv ▸ available_read hw out
    rcases h with zero|ones|⟨t,ht,eq|eq⟩
    · exact False.elim ((by decide : ~~~goal ≠ 0) zero)
    · exact False.elim ((by decide : ~~~goal ≠ ~~~0) ones)
    · exact ⟨t, .inr eq.symm, ht⟩
    · exact ⟨t, .inl (by simpa only [BitVec.not_not] using congrArg (fun w : W => ~~~w) eq.symm), ht⟩
  | cons g gs ih =>
    let z := action w g
    have stepOK := action_spec w g (hg g (by simp))
    have nextEval : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k (~~~goal) := by
      intro k; simpa only [List.foldl_cons, stepOK] using he k
    have tail := ih (fun t ht => hg t (by simp [ht])) (w ++ [z])
    have cont (A : Finset W) (hold : ∀ u ∈ w, holds A u) (new : holds A z) :=
      tail A (by
        intro u hu
        rcases List.mem_append.mp hu with hu|hu
        · exact hold u hu
        · exact (List.mem_singleton.mp hu) ▸ new) nextEval
    have stepClass := gate_reach w av hw g (hg g (by simp))
    cases neg : isBinary g
    · simp only [neg,Bool.false_eq_true,ite_false] at stepClass
      simpa [binaryCost,neg] using cont av hw stepClass
    · simp only [neg,ite_true] at stepClass
      have len : binaryCost (g::gs) = binaryCost gs+1 := by simp [binaryCost,neg]
      rw [len]
      rcases stepClass with existing|⟨a,ha,b,hb,ne,new,op,rep⟩
      · obtain ⟨t,ht,run⟩ := cont av hw existing
        exact ⟨t,ht,Or.inl run⟩
      · obtain ⟨t,ht,run⟩ := cont (insert new av) (fun u hu => holds_insert (hw u hu)) rep
        exact ⟨t,ht,Or.inr ⟨a,ha,b,hb,ne,new,op,run⟩⟩

theorem tableIndex_succ {n : ℕ} (x : Fin (n + 1) → Bool) :
    tableIndex x = tableIndex (fun i : Fin n => x i.castSucc)
      + (if x (Fin.last n) = true then 2 ^ n else 0) := by
  unfold tableIndex
  rw [Fin.sum_univ_castSucc]
  rfl

theorem tableIndex_lt : ∀ {n : ℕ} (x : Fin n → Bool), tableIndex x < 2 ^ n := by
  intro n
  induction n with
  | zero => intro x; simp [tableIndex]
  | succ n ih =>
    intro x
    rw [tableIndex_succ, pow_succ]
    have := ih (fun i : Fin n => x i.castSucc)
    split <;> omega

theorem testBit_tableIndex : ∀ {n : ℕ} (x : Fin n → Bool) (i : Fin n),
    Nat.testBit (tableIndex x) i = x i := by
  intro n
  induction n with
  | zero => intro x i; exact i.elim0
  | succ n ih =>
    intro x i
    have hlt := tableIndex_lt (fun i : Fin n => x i.castSucc)
    rw [tableIndex_succ]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.val_last]
      by_cases h : x (Fin.last n) = true
      · simp only [h, ↓reduceIte]
        rw [Nat.add_comm, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hlt]
        rfl
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        rw [Nat.add_zero, Nat.testBit_lt_two_pow hlt]
    · have hj : (j.castSucc : ℕ) = (j : ℕ) := rfl
      rw [hj]
      by_cases h : x (Fin.last n) = true
      · simp only [h, ↓reduceIte]
        rw [Nat.add_comm, Nat.testBit_two_pow_add_gt j.isLt]
        exact ih _ j
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        rw [Nat.add_zero]
        exact ih _ j

def bt (x p : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight x p) 1) 1

theorem bt_eq (x p : ℕ) : bt x p = x.testBit p := by
  unfold bt
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have e1 : Nat.land (Nat.shiftRight x p) 1 = x / 2 ^ p % 2 := by
    change (x >>> p) &&& 1 = _
    rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
  rw [e1]
  have h2 : x / 2 ^ p % 2 = 0 ∨ x / 2 ^ p % 2 = 1 := by omega
  rcases h2 with h | h <;> rw [h] <;> rfl

def dec (n c : ℕ) : Fin n → Bool := fun i => c.testBit i

theorem dec_tableIndex {n : ℕ} (x : Fin n → Bool) : dec n (tableIndex x) = x := by
  funext i
  exact testBit_tableIndex x i

theorem tableIndex_dec {n c : ℕ} (hc : c < 2 ^ n) : tableIndex (dec n c) = c := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · exact testBit_tableIndex (dec n c) ⟨i, hi⟩
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (tableIndex_lt _) (Nat.pow_le_pow_right (by decide)
      (Nat.le_of_not_lt hi))), Nat.testBit_lt_two_pow (lt_of_lt_of_le hc (Nat.pow_le_pow_right
      (by decide) (Nat.le_of_not_lt hi)))]

def wt {n : ℕ} (x : Fin n → Bool) : ℕ := (Finset.univ.filter (fun i : Fin n => x i = true)).card

def rl (n : ℕ) (ρ : List ℕ) (i : ℕ) : ℕ := if i < n then ρ.getD i 0 else i

def relabel (n : ℕ) (ρ : List ℕ) (C : Circuit) : Circuit :=
  ⟨C.gates.map (fun g => ⟨g.op, g.inputs.map (rl n ρ)⟩), rl n ρ C.output⟩

def stp (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem getD_snoc (w : List Bool) (v : Bool) (k : ℕ) :
    (w ++ [v]).getD k false = if k < w.length then w.getD k false else if k = w.length then v else false := by
  split_ifs with h1 h2
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h1]
  · subst h2
    simp [List.getD_eq_getElem?_getD]
  · rw [List.getD_eq_default]
    simp; omega

theorem fold_rel (n : ℕ) (ρ : List ℕ) (hρ : ∀ i < n, ρ.getD i 0 < n) :
    ∀ (gs : List Gate) (w w' : List Bool), n ≤ w.length → w'.length = w.length →
      (∀ j, w'.getD (rl n ρ j) false = w.getD j false) →
      ((gs.map (fun g => (⟨g.op, g.inputs.map (rl n ρ)⟩ : Gate))).foldl stp w').length =
          (gs.foldl stp w).length ∧
        ∀ j, ((gs.map (fun g => (⟨g.op, g.inputs.map (rl n ρ)⟩ : Gate))).foldl stp w').getD (rl n ρ j) false =
          (gs.foldl stp w).getD j false := by
  intro gs
  induction gs with
  | nil => intro w w' _ hl h; exact ⟨hl, h⟩
  | cons g gs ih =>
    intro w w' hn hl h
    simp only [List.map_cons, List.foldl_cons]
    have hv : g.op.eval ((g.inputs.map (rl n ρ)).map fun i => w'.getD i false) =
        g.op.eval (g.inputs.map fun i => w.getD i false) := by
      rw [List.map_map]
      congr 1
      apply List.map_congr_left
      intro i _
      exact h i
    apply ih
    · simp [stp]; omega
    · simp [stp, hl]
    · intro j
      simp only [stp]
      rw [hv, getD_snoc, getD_snoc, hl]
      have hj' := h j
      unfold rl at hj' ⊢
      by_cases hj : j < n
      · have a1 : ρ.getD j 0 < w.length := by have := hρ j hj; omega
        have a2 : j < w.length := by omega
        simp only [hj, a1, a2, ↓reduceIte] at hj' ⊢
        exact hj'
      · simp only [hj, ↓reduceIte] at hj' ⊢
        rw [hj']

theorem relabel_eval (n : ℕ) (ρ : List ℕ) (hρ : ∀ i < n, ρ.getD i 0 < n) (C : Circuit)
    (y : Fin n → Bool) :
    (relabel n ρ C).eval (List.ofFn y) =
      C.eval (List.ofFn (fun i : Fin n => y ⟨ρ.getD i 0, hρ i i.2⟩)) := by
  have base : ∀ j, (List.ofFn y).getD (rl n ρ j) false =
      (List.ofFn (fun i : Fin n => y ⟨ρ.getD i 0, hρ i i.2⟩)).getD j false := by
    intro j
    unfold rl
    by_cases hj : j < n
    · have hr := hρ j hj
      simp only [List.getD_eq_getElem?_getD] at hr
      simp [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hj, hr]
    · simp [List.getD_eq_getElem?_getD, hj]
  have := (fold_rel n ρ hρ C.gates (List.ofFn (fun i : Fin n => y ⟨ρ.getD i 0, hρ i i.2⟩))
    (List.ofFn y) (by simp) (by simp) base).2 C.output
  exact this

theorem relabel_size (n : ℕ) (ρ : List ℕ) (C : Circuit) : (relabel n ρ C).size = C.size := by
  simp [relabel, Circuit.size]

theorem relabel_fanInTwo (n : ℕ) (ρ : List ℕ) (C : Circuit) (h : FanInTwo C) :
    FanInTwo (relabel n ρ C) := by
  intro g hg
  simp only [relabel, List.mem_map] at hg
  obtain ⟨g0, hg0, rfl⟩ := hg
  obtain ⟨h1, h2⟩ := h g0 hg0
  exact ⟨h1, by simpa using h2⟩

theorem relabel_monotone2 (n : ℕ) (ρ : List ℕ) (C : Circuit) (h : Monotone2 C) :
    Monotone2 (relabel n ρ C) := by
  intro g hg
  simp only [relabel, List.mem_map] at hg
  obtain ⟨g0, hg0, rfl⟩ := hg
  obtain ⟨h1, h2⟩ := h g0 hg0
  exact ⟨h1, by simpa using h2⟩

theorem relabel_hasNot (n : ℕ) (ρ : List ℕ) (C : Circuit) (h : ∃ g ∈ C.gates, g.op = GateOp.not) :
    ∃ g ∈ (relabel n ρ C).gates, g.op = GateOp.not := by
  obtain ⟨g, hg, ho⟩ := h
  exact ⟨⟨g.op, g.inputs.map (rl n ρ)⟩, List.mem_map.mpr ⟨g, hg, rfl⟩, ho⟩

theorem relabel_binaryCost (n : ℕ) (ρ : List ℕ) (C : Circuit) :
    binaryCost (relabel n ρ C).gates = binaryCost C.gates := by
  simp only [relabel, binaryCost]
  rw [List.filter_map]
  simp only [List.length_map]
  congr 1

def permPair (n : ℕ) (ρ ρ' : List ℕ) : Prop :=
  ∀ i < n, ρ.getD i 0 < n ∧ ρ'.getD i 0 < n ∧ ρ'.getD (ρ.getD i 0) 0 = i ∧ ρ.getD (ρ'.getD i 0) 0 = i

theorem wt_perm {n : ℕ} (ρ ρ' : List ℕ) (hp : permPair n ρ ρ') (y : Fin n → Bool) :
    wt (fun i : Fin n => y ⟨ρ.getD i 0, (hp i i.2).1⟩) = wt y := by
  unfold wt
  apply Finset.card_bij' (fun (i : Fin n) _ => (⟨ρ.getD i 0, (hp i i.2).1⟩ : Fin n))
    (fun (j : Fin n) _ => (⟨ρ'.getD j 0, (hp j j.2).2.1⟩ : Fin n))
  · intro i hi
    simpa using hi
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    have e : (⟨ρ.getD (ρ'.getD j 0) 0, (hp _ (hp j j.2).2.1).1⟩ : Fin n) = j := by
      ext; exact (hp j j.2).2.2.2
    rw [e]; exact hj
  · intro i _
    ext; exact (hp i i.2).2.2.1
  · intro j _
    ext; exact (hp j j.2).2.2.2

def tab (n : ℕ) (bc : List ℕ) (f : (Fin n → Bool) → Bool) : ℕ :=
  bc.foldr (fun z acc => if f (dec n z) = true then acc ||| 2 ^ z else acc) 0

theorem testBit_tab (n : ℕ) (f : (Fin n → Bool) → Bool) (c : ℕ) :
    ∀ bc : List ℕ, (tab n bc f).testBit c = (decide (c ∈ bc) && f (dec n c)) := by
  intro bc
  induction bc with
  | nil => simp [tab]
  | cons z zs ih =>
    have e : tab n (z :: zs) f = if f (dec n z) = true then tab n zs f ||| 2 ^ z else tab n zs f := rfl
    rw [e]
    by_cases hz : c = z
    · subst hz
      by_cases hf : f (dec n c) = true
      · simp [hf, Nat.testBit_or, Nat.testBit_two_pow]
      · simp only [hf, Bool.false_eq_true, ↓reduceIte, ih]
        simp at hf
        simp [hf]
    · by_cases hf : f (dec n z) = true
      · simp only [hf, ↓reduceIte, Nat.testBit_or, ih, Nat.testBit_two_pow]
        simp [hz, Ne.symm hz]
      · simp only [hf, Bool.false_eq_true, ↓reduceIte, ih]
        simp [hz]

def Comp (n e top : ℕ) (U : ℕ) (C : Circuit) : Prop :=
  ∀ x : Fin n → Bool, e ≤ wt x → wt x ≤ top → C.eval (List.ofFn x) = U.testBit (tableIndex x)

noncomputable def genOK (good : ℕ → Bool) (l : List (ℕ × ℕ)) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun T => good T)
    (fun p _ ih T => Bool.rec (ih (Nat.lor T (Nat.pow 2 p.1)))
      (Bool.rec false (ih (Nat.lor T (Nat.pow 2 p.1))) (ih T)) (Nat.beq (Nat.land T p.2) 0)) l

theorem genOK_cons (good : ℕ → Bool) (p : ℕ × ℕ) (rest : List (ℕ × ℕ)) (T : ℕ) :
    genOK good (p :: rest) T = if T &&& p.2 = 0 then (genOK good rest T && genOK good rest (T ||| 2 ^ p.1))
      else genOK good rest (T ||| 2 ^ p.1) := by
  have h0 : genOK good (p :: rest) T = Bool.rec (motive := fun _ => Bool)
      (genOK good rest (Nat.lor T (Nat.pow 2 p.1)))
      (Bool.rec (motive := fun _ => Bool) false (genOK good rest (Nat.lor T (Nat.pow 2 p.1)))
        (genOK good rest T)) (Nat.beq (Nat.land T p.2) 0) := rfl
  rw [h0]
  by_cases h : T &&& p.2 = 0
  · have hb : Nat.beq (Nat.land T p.2) 0 = true := Nat.beq_eq_true_eq _ _ ▸ h
    rw [hb]
    simp only [h, ↓reduceIte]
    cases genOK good rest T <;> rfl
  · have hb : Nat.beq (Nat.land T p.2) 0 = false := by
      cases hh : Nat.beq (Nat.land T p.2) 0
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true hh) h
    rw [hb]
    simp only [h, ↓reduceIte]
    rfl

def WM : List (ℕ × ℕ) → Prop
  | [] => True
  | p :: rest => (∀ i ∈ p.1 :: rest.map Prod.fst, p.2.testBit i = false) ∧ WM rest

theorem genOK_complete (good : ℕ → Bool) :
    ∀ (l : List (ℕ × ℕ)) (T U : ℕ), genOK good l T = true → WM l → (l.map Prod.fst).Nodup →
      (∀ p ∈ l, U &&& p.2 ≠ 0 → U.testBit p.1 = true) →
      (∀ i, i ∉ l.map Prod.fst → U.testBit i = T.testBit i) →
      (∀ i ∈ l.map Prod.fst, T.testBit i = false) → good U = true := by
  intro l
  induction l with
  | nil =>
    intro T U hg _ _ _ hUT _
    have : U = T := Nat.eq_of_testBit_eq (fun i => hUT i (by simp))
    subst this
    exact hg
  | cons p rest ih =>
    intro T U hg hwm hnd hup hUT hT
    rw [genOK_cons] at hg
    obtain ⟨hm, hwm'⟩ := hwm
    have hnd' : (rest.map Prod.fst).Nodup := (List.nodup_cons.mp hnd).2
    have hx : p.1 ∉ rest.map Prod.fst := (List.nodup_cons.mp hnd).1
    have hup' : ∀ q ∈ rest, U &&& q.2 ≠ 0 → U.testBit q.1 = true :=
      fun q hq => hup q (List.mem_cons_of_mem _ hq)
    cases hU : U.testBit p.1
    ·
      have hU0 : U &&& p.2 = 0 := by
        by_contra h
        rw [hup p (by simp) h] at hU
        exact Bool.noConfusion hU
      have hTU : T &&& p.2 = U &&& p.2 := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_and, Nat.testBit_and]
        by_cases hi : i ∈ (p :: rest).map Prod.fst
        · rw [hm i (by simpa using hi)]
          simp
        · rw [hUT i hi]
      have hT0 : T &&& p.2 = 0 := hTU.trans hU0
      simp only [hT0, ↓reduceIte, Bool.and_eq_true] at hg
      apply ih T U hg.1 hwm' hnd' hup'
      · intro i hi
        by_cases hip : i = p.1
        · rw [hip, hU, hT p.1 (by simp)]
        · exact hUT i (by simp [hip]; simpa using hi)
      · intro i hi
        exact hT i (List.mem_cons_of_mem _ hi)
    · have hg' : genOK good rest (T ||| 2 ^ p.1) = true := by
        split_ifs at hg with h
        · exact (Bool.and_eq_true _ _ ▸ hg).2
        · exact hg
      apply ih (T ||| 2 ^ p.1) U hg' hwm' hnd' hup'
      · intro i hi
        rw [Nat.testBit_or, Nat.testBit_two_pow]
        by_cases hip : i = p.1
        · rw [hip, hU]; simp
        · rw [hUT i (by simp [hip]; simpa using hi)]
          simp [Ne.symm hip]
      · intro i hi
        rw [Nat.testBit_or, Nat.testBit_two_pow, hT i (List.mem_cons_of_mem _ hi)]
        have : p.1 ≠ i := fun h => hx (h ▸ hi)
        simp [this]

def dswT (U d t : ℕ) : ℕ := Nat.xor (Nat.xor U t) (Nat.shiftLeft t d)

def dsw (U d M : ℕ) : ℕ := dswT U d (Nat.land (Nat.xor U (Nat.shiftRight U d)) M)

def swb (z k : ℕ) : ℕ := if z.testBit k = z.testBit (k + 1) then z else z ^^^ (2 ^ k + 2 ^ (k + 1))

def tr (n k : ℕ) : List ℕ := (List.range n).map (fun i => if i = k then k + 1 else if i = k + 1 then k else i)

def dsOK (n k M : ℕ) : Bool :=
  (List.range (2 ^ n)).all (fun z =>
    (M.testBit z == (z.testBit k && !z.testBit (k + 1))) &&
    (!(z.testBit k && !z.testBit (k + 1)) ||
      ((swb z k == z + 2 ^ k) && (!(decide (2 ^ k ≤ z)) || !M.testBit (z - 2 ^ k)))) &&
    (!(!z.testBit k && z.testBit (k + 1)) ||
      (decide (2 ^ k ≤ z) && (swb z k == z - 2 ^ k) && M.testBit (z - 2 ^ k))) &&
    (!(z.testBit k == z.testBit (k + 1)) ||
      ((swb z k == z) && (!(decide (2 ^ k ≤ z)) || !M.testBit (z - 2 ^ k)))))

theorem dsw_testBit (n k M U z : ℕ) (h : dsOK n k M = true) (hz : z < 2 ^ n) :
    (dsw U (2 ^ k) M).testBit z = U.testBit (swb z k) := by
  have hz' := List.all_eq_true.mp h z (List.mem_range.mpr hz)
  simp only [Bool.and_eq_true] at hz'
  obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := hz'
  have e1 : ∀ p, (Nat.land (Nat.xor U (Nat.shiftRight U (2 ^ k))) M).testBit p =
      ((U.testBit p ^^ U.testBit (2 ^ k + p)) && M.testBit p) := by
    intro p
    change ((U ^^^ (U >>> 2 ^ k)) &&& M).testBit p = _
    rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight]
  have e2 : (dsw U (2 ^ k) M).testBit z =
      ((U.testBit z ^^ ((U.testBit z ^^ U.testBit (2 ^ k + z)) && M.testBit z)) ^^
        (decide (2 ^ k ≤ z) && ((U.testBit (z - 2 ^ k) ^^ U.testBit (2 ^ k + (z - 2 ^ k))) &&
          M.testBit (z - 2 ^ k)))) := by
    unfold dsw dswT
    change ((U ^^^ (Nat.land (Nat.xor U (Nat.shiftRight U (2 ^ k))) M)) ^^^
      ((Nat.land (Nat.xor U (Nat.shiftRight U (2 ^ k))) M) <<< (2 ^ k))).testBit z = _
    rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_shiftLeft, e1, e1]
  rw [e2]
  have hM : M.testBit z = (z.testBit k && !z.testBit (k + 1)) := beq_iff_eq.mp c1
  rw [hM]
  have hk2 : z.testBit k = true → 2 ^ k ≤ z := by
    intro hk
    by_contra hd
    rw [Nat.testBit_lt_two_pow (by omega)] at hk
    exact Bool.noConfusion hk
  generalize M.testBit (z - 2 ^ k) = mz at c2 c3 c4 ⊢
  generalize swb z k = sz at c2 c3 c4 ⊢
  generalize z.testBit (k + 1) = b at c2 c3 c4 ⊢
  generalize z.testBit k = a at c2 c3 c4 hk2 ⊢
  cases a <;> cases b <;>
    simp only [Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false, Bool.true_and,
      Bool.false_and, Bool.or_true, Bool.true_or, Bool.false_or, Bool.or_false,
      Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq,
      decide_eq_false_iff_not, Bool.true_beq, Bool.false_beq, Bool.xor_false, Bool.false_xor,
      Bool.xor_self, Bool.xor_true, Bool.true_xor, beq_self_eq_true] at c2 c3 c4 ⊢
  ·
    obtain ⟨hs, hm⟩ := c4
    rw [hs]
    by_cases hd : 2 ^ k ≤ z
    · have := hm.resolve_left (by omega)
      simp [hd, this]
    · simp [hd]
  ·
    obtain ⟨⟨hd, hs⟩, hm⟩ := c3
    rw [hs, hm]
    have : 2 ^ k + (z - 2 ^ k) = z := by omega
    rw [this]
    simp only [hd, decide_true, Bool.true_and]
    cases U.testBit z <;> cases U.testBit (z - 2 ^ k) <;> rfl
  ·
    obtain ⟨hs, hm⟩ := c2
    rw [hs]
    have hd := hk2 rfl
    have hm' := hm.resolve_left (by omega)
    rw [hm', Nat.add_comm]
    simp
  ·
    obtain ⟨hs, hm⟩ := c4
    rw [hs]
    by_cases hd : 2 ^ k ≤ z
    · have := hm.resolve_left (by omega)
      simp [hd, this]
    · simp [hd]

def trOK (n k : ℕ) : Bool :=
  decide (k + 1 < n) && (tr n k).length == n &&
  (List.range n).all (fun i => decide ((tr n k).getD i 0 < n) && (tr n k).getD ((tr n k).getD i 0) 0 == i) &&
  (List.range (2 ^ n)).all (fun z => decide (swb z k < 2 ^ n) && swb (swb z k) k == z &&
    (List.range n).all (fun i => (swb z k).testBit i == z.testBit ((tr n k).getD i 0)))

theorem trOK_perm {n k : ℕ} (h : trOK n k = true) : permPair n (tr n k) (tr n k) := by
  simp only [trOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq,
    decide_eq_true_eq] at h
  intro i hi
  exact ⟨(h.1.2 i hi).1, (h.1.2 i hi).1, (h.1.2 i hi).2, (h.1.2 i hi).2⟩

theorem trOK_code {n k : ℕ} (h : trOK n k = true) (x : Fin n → Bool) :
    tableIndex (fun i : Fin n => x ⟨(tr n k).getD i 0, (trOK_perm h i i.2).1⟩) = swb (tableIndex x) k := by
  simp only [trOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq,
    decide_eq_true_eq] at h
  have hz := h.2 (tableIndex x) (tableIndex_lt x)
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · rw [testBit_tableIndex _ ⟨i, hi⟩, hz.2 i hi]
    have := testBit_tableIndex x ⟨(tr n k).getD i 0, (h.1.2 i hi).1⟩
    exact this.symm
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (tableIndex_lt _) (Nat.pow_le_pow_right (by decide)
      (Nat.le_of_not_lt hi))), Nat.testBit_lt_two_pow (lt_of_lt_of_le hz.1.1 (Nat.pow_le_pow_right
      (by decide) (Nat.le_of_not_lt hi)))]

theorem trOK_invol {n k : ℕ} (h : trOK n k = true) (z : ℕ) (hz : z < 2 ^ n) : swb (swb z k) k = z := by
  simp only [trOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq,
    decide_eq_true_eq] at h
  exact (h.2 z hz).1.2

noncomputable def pop64 (v : ℕ) : ℕ :=
  pB (pA (Nat.sub v (Nat.land (Nat.shiftRight v 1) 0x5555555555555555)))
where
  pA (v : ℕ) : ℕ := Nat.add (Nat.land v 0x3333333333333333) (Nat.land (Nat.shiftRight v 2) 0x3333333333333333)
  pB (v : ℕ) : ℕ := Nat.land (Nat.shiftRight (Nat.mul (Nat.land (Nat.add v (Nat.shiftRight v 4))
    0x0f0f0f0f0f0f0f0f) 0x0101010101010101) 56) 0xff

noncomputable def invP (U : ℕ) (ms : List ℕ) : ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun m _ ih sh => Nat.lor (Nat.shiftLeft (pop64 (Nat.land U m)) sh) (ih (Nat.add sh 8))) ms

def fld (P sh : ℕ) : ℕ := Nat.land (Nat.shiftRight P sh) 255

def swP (P sh d : ℕ) : ℕ := Nat.xor (Nat.xor P (Nat.shiftLeft d sh)) (Nat.shiftLeft d (Nat.add sh 8))

noncomputable def bub (sc : List (ℕ × ℕ)) : ℕ → ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ U => U)
    (fun q _ ih P U =>
      Bool.rec (ih P U)
        (ih (swP P (Nat.mul 8 q.1) (Nat.xor (fld P (Nat.mul 8 q.1)) (fld P (Nat.add (Nat.mul 8 q.1) 8))))
          (dsw U (Nat.pow 2 q.1) q.2))
        (Nat.blt (fld P (Nat.add (Nat.mul 8 q.1) 8)) (fld P (Nat.mul 8 q.1)))) sc

theorem bub_cons (q : ℕ × ℕ) (rest : List (ℕ × ℕ)) (P U : ℕ) :
    bub (q :: rest) P U = bub rest P U ∨ ∃ P', bub (q :: rest) P U = bub rest P' (dsw U (2 ^ q.1) q.2) := by
  have h0 : bub (q :: rest) P U = Bool.rec (motive := fun _ => ℕ) (bub rest P U)
      (bub rest (swP P (Nat.mul 8 q.1) (Nat.xor (fld P (Nat.mul 8 q.1)) (fld P (Nat.add (Nat.mul 8 q.1) 8))))
        (dsw U (Nat.pow 2 q.1) q.2))
      (Nat.blt (fld P (Nat.add (Nat.mul 8 q.1) 8)) (fld P (Nat.mul 8 q.1))) := rfl
  rw [h0]
  cases Nat.blt (fld P (Nat.add (Nat.mul 8 q.1) 8)) (fld P (Nat.mul 8 q.1))
  · exact .inl rfl
  · exact .inr ⟨_, rfl⟩

def scOK (n : ℕ) (sc : List (ℕ × ℕ)) : Bool := sc.all (fun q => trOK n q.1 && dsOK n q.1 q.2)

theorem bub_fwd (n e top : ℕ) :
    ∀ (sc : List (ℕ × ℕ)) (P U : ℕ) (C : Circuit), scOK n sc = true → FanInTwo C →
      (∃ g ∈ C.gates, g.op = GateOp.not) → Comp n e top U C →
      ∃ C' : Circuit, FanInTwo C' ∧ (∃ g ∈ C'.gates, g.op = GateOp.not) ∧ C'.size = C.size ∧
        binaryCost C'.gates = binaryCost C.gates ∧ Comp n e top (bub sc P U) C' := by
  intro sc
  induction sc with
  | nil => intro P U C _ h1 h2 h3; exact ⟨C, h1, h2, rfl, rfl, h3⟩
  | cons q rest ih =>
    intro P U C hsc h1 h2 h3
    simp only [scOK, List.all_cons, Bool.and_eq_true] at hsc
    obtain ⟨⟨htr, hds⟩, hrest⟩ := hsc
    rcases bub_cons q rest P U with hb | ⟨P', hb⟩ <;> rw [hb]
    · exact ih P U C hrest h1 h2 h3
    · let C1 := relabel n (tr n q.1) C
      have hp := trOK_perm htr
      have hc1 : Comp n e top (dsw U (2 ^ q.1) q.2) C1 := by
        intro x he ht
        rw [relabel_eval n (tr n q.1) (fun i hi => (hp i hi).1)]
        rw [h3 _ (by rw [wt_perm _ _ hp]; exact he) (by rw [wt_perm _ _ hp]; exact ht)]
        rw [trOK_code htr x, dsw_testBit n q.1 q.2 U _ hds (tableIndex_lt x)]
      obtain ⟨C', a1, a2, a3, a4, a5⟩ := ih P' _ C1 hrest (relabel_fanInTwo _ _ _ h1)
        (relabel_hasNot _ _ _ h2) hc1
      exact ⟨C', a1, a2, a3.trans (relabel_size _ _ _), a4.trans (relabel_binaryCost _ _ _), a5⟩

theorem bub_back (n e top : ℕ) :
    ∀ (sc : List (ℕ × ℕ)) (P U : ℕ) (M : Circuit) (s : ℕ), scOK n sc = true → Monotone2 M → M.size ≤ s →
      Comp n e top (bub sc P U) M → ∃ M' : Circuit, Monotone2 M' ∧ M'.size ≤ s ∧ Comp n e top U M' := by
  intro sc
  induction sc with
  | nil => intro P U M s _ h1 h2 h3; exact ⟨M, h1, h2, h3⟩
  | cons q rest ih =>
    intro P U M s hsc h1 h2 h3
    simp only [scOK, List.all_cons, Bool.and_eq_true] at hsc
    obtain ⟨⟨htr, hds⟩, hrest⟩ := hsc
    rcases bub_cons q rest P U with hb | ⟨P', hb⟩ <;> rw [hb] at h3
    · exact ih P U M s hrest h1 h2 h3
    · obtain ⟨M1, a1, a2, a3⟩ := ih P' _ M s hrest h1 h2 h3
      have hp := trOK_perm htr
      refine ⟨relabel n (tr n q.1) M1, relabel_monotone2 _ _ _ a1, (relabel_size _ _ _).trans_le a2, ?_⟩
      intro x he ht
      rw [relabel_eval n (tr n q.1) (fun i hi => (hp i hi).1)]
      rw [a3 _ (by rw [wt_perm _ _ hp]; exact he) (by rw [wt_perm _ _ hp]; exact ht)]
      rw [trOK_code htr x, dsw_testBit n q.1 q.2 U _ hds (trOK_code htr x ▸ tableIndex_lt _),
        trOK_invol htr _ (tableIndex_lt x)]

inductive Tr where
  | lf : Tr
  | nd : Tr → ℕ → ℕ → Tr → Tr

noncomputable def look (t : Tr) (x : ℕ) : Bool :=
  Tr.rec (motive := fun _ => Bool) false
    (fun _ k _ _ ihl ihr => Bool.rec (Bool.rec true ihr (Nat.blt k x)) ihl (Nat.blt x k)) t

def Tr.Mem : Tr → ℕ → ℕ → Prop
  | .lf, _, _ => False
  | .nd l k v r, x, w => (k = x ∧ v = w) ∨ l.Mem x w ∨ r.Mem x w

theorem look_mem : ∀ (t : Tr) (x : ℕ), look t x = true → ∃ v, t.Mem x v := by
  intro t x
  induction t with
  | lf => intro h; exact Bool.noConfusion h
  | nd l k v r ihl ihr =>
    intro h
    have h0 : look (.nd l k v r) x = Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) true (look r x) (Nat.blt k x)) (look l x) (Nat.blt x k) := rfl
    rw [h0] at h
    cases h1 : Nat.blt x k
    · rw [h1] at h
      cases h2 : Nat.blt k x
      · have e1 : ¬ x < k := fun hh => by simp [Nat.blt_eq.mpr hh] at h1
        have e2 : ¬ k < x := fun hh => by simp [Nat.blt_eq.mpr hh] at h2
        exact ⟨v, .inl ⟨by omega, rfl⟩⟩
      · rw [h2] at h
        obtain ⟨w, hw⟩ := ihr h
        exact ⟨w, .inr (.inr hw)⟩
    · rw [h1] at h
      obtain ⟨w, hw⟩ := ihl h
      exact ⟨w, .inr (.inl hw)⟩

noncomputable def treeAll (p : ℕ → ℕ → Bool) (t : Tr) : Bool :=
  Tr.rec (motive := fun _ => Bool) true (fun _ k v _ ihl ihr => p k v && ihl && ihr) t

theorem treeAll_mem (p : ℕ → ℕ → Bool) : ∀ (t : Tr) (x w : ℕ), treeAll p t = true → t.Mem x w → p x w = true := by
  intro t x w
  induction t with
  | lf => intro _ h; exact h.elim
  | nd l k v r ihl ihr =>
    intro h hm
    have h0 : treeAll p (.nd l k v r) = (p k v && treeAll p l && treeAll p r) := rfl
    rw [h0] at h
    simp only [Bool.and_eq_true] at h
    rcases hm with ⟨rfl, rfl⟩ | hm | hm
    · exact h.1.1
    · exact ihl h.1.2 hm
    · exact ihr h.2 hm

def decT (n v : ℕ) : List ℕ := (List.range n).map (fun i => (v >>> (3 * i)) &&& 7)

def posOf (a : ℕ) (s : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun b _ ih => Bool.rec (Nat.succ ih) 0 (Nat.beq a b)) s

def invL (n : ℕ) (s : List ℕ) : List ℕ := (List.range n).map (fun i => posOf i s)

def permPairB (n : ℕ) (ρ ρ' : List ℕ) : Bool :=
  (List.range n).all (fun i => decide (ρ.getD i 0 < n) && decide (ρ'.getD i 0 < n) &&
    ρ'.getD (ρ.getD i 0) 0 == i && ρ.getD (ρ'.getD i 0) 0 == i)

theorem permPairB_spec {n : ℕ} {ρ ρ' : List ℕ} (h : permPairB n ρ ρ' = true) : permPair n ρ ρ' := by
  intro i hi
  have := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
  exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩

def pcode (z : ℕ) (s : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun a _ ih => Nat.add (Bool.rec 0 1 (bt z a)) (Nat.mul 2 ih)) s

theorem testBit_pcode (z : ℕ) : ∀ (s : List ℕ) (i : ℕ),
    (pcode z s).testBit i = (decide (i < s.length) && z.testBit (s.getD i 0)) := by
  intro s
  induction s with
  | nil => intro i; simp [pcode]
  | cons a as ih =>
    intro i
    have h0 : pcode z (a :: as) = Nat.add (Bool.rec 0 1 (bt z a)) (Nat.mul 2 (pcode z as)) := rfl
    rw [h0]
    have e : Nat.add (Bool.rec 0 1 (bt z a)) (Nat.mul 2 (pcode z as)) =
        2 * pcode z as + (if z.testBit a then 1 else 0) := by
      rw [bt_eq]; change (Bool.rec 0 1 (z.testBit a) : ℕ) + 2 * pcode z as = _
      cases z.testBit a <;> simp [Nat.add_comm]
    rw [e]
    cases i with
    | zero =>
      rw [Nat.testBit_zero]
      cases hz : z.testBit a <;> simp [hz]
    | succ i =>
      rw [Nat.testBit_succ]
      have : (2 * pcode z as + (if z.testBit a = true then 1 else 0)) / 2 = pcode z as := by
        split <;> omega
      rw [this, ih i]
      simp

theorem pcode_tableIndex {n : ℕ} (ρ : List ℕ) (hl : ρ.length = n) (hρ : ∀ i < n, ρ.getD i 0 < n)
    (x : Fin n → Bool) :
    pcode (tableIndex x) ρ = tableIndex (fun i : Fin n => x ⟨ρ.getD i 0, hρ i i.2⟩) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_pcode]
  by_cases hi : i < n
  · rw [testBit_tableIndex _ ⟨i, hi⟩, testBit_tableIndex x ⟨ρ.getD i 0, hρ i hi⟩]
    simp [hl, hi]
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (tableIndex_lt _) (Nat.pow_le_pow_right (by decide)
      (Nat.le_of_not_lt hi)))]
    simp [hl, hi]

structure Ent where
  T : ℕ
  need : ℕ
  cols : List ℕ
  gs : List (ℕ × ℕ × ℕ)
  out : ℕ

def ent0 : Ent := ⟨0, 0, [], [], 0⟩

def toGate (g : ℕ × ℕ × ℕ) : Gate :=
  if g.1 = 0 then ⟨GateOp.and, [g.2.1, g.2.2]⟩ else if g.1 = 1 then ⟨GateOp.or, [g.2.1, g.2.2]⟩ else ⟨GateOp.and, []⟩

def wc (d : Ent) : Circuit := ⟨d.gs.map toGate, d.out⟩

theorem wc_mono (d : Ent) : Monotone2 (wc d) := by
  intro g hg
  simp only [wc, List.mem_map] at hg
  obtain ⟨g0, _, rfl⟩ := hg
  unfold toGate
  split_ifs <;> simp

theorem wc_size (d : Ent) : (wc d).size = d.gs.length := by simp [wc, Circuit.size]

def tabStep (w : List ℕ) (g : ℕ × ℕ × ℕ) : List ℕ :=
  w ++ [if g.1 = 0 then Nat.land (w.getD g.2.1 0) (w.getD g.2.2 0) else
    if g.1 = 1 then Nat.lor (w.getD g.2.1 0) (w.getD g.2.2 0) else M120]

def tabs (cmF : List ℕ) (gs : List (ℕ × ℕ × ℕ)) : List ℕ := gs.foldl tabStep cmF

theorem getD_snocN (w : List ℕ) (v : ℕ) (k : ℕ) :
    (w ++ [v]).getD k 0 = if k < w.length then w.getD k 0 else if k = w.length then v else 0 := by
  split_ifs with h1 h2
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h1]
  · subst h2
    simp [List.getD_eq_getElem?_getD]
  · rw [List.getD_eq_default]
    simp; omega

theorem tabs_rel (c : ℕ) (hc : c < 64) : ∀ (gs : List (ℕ × ℕ × ℕ)) (w : List Bool) (W : List ℕ), w.length = W.length →
    (∀ j, w.getD j false = (W.getD j 0).testBit c) →
    ∀ j, ((gs.map toGate).foldl stp w).getD j false = ((gs.foldl tabStep W).getD j 0).testBit c := by
  intro gs
  induction gs with
  | nil => intro w W _ h; exact h
  | cons g gs ih =>
    intro w W hl h
    simp only [List.map_cons, List.foldl_cons]
    apply ih
    · simp [stp, tabStep, hl]
    · intro j
      simp only [stp, tabStep]
      rw [getD_snoc, getD_snocN, hl]
      rcases Nat.lt_trichotomy j W.length with hj | hj | hj
      · simp only [hj, ↓reduceIte]
        exact h j
      · subst hj
        simp only [lt_irrefl, ↓reduceIte]
        obtain ⟨o, a1, a2⟩ := g
        unfold toGate
        by_cases h0 : o = 0
        · simp only [h0, ↓reduceIte]
          show ([w.getD a1 false, w.getD a2 false].all id) = (Nat.land (W.getD a1 0) (W.getD a2 0)).testBit c
          simp only [List.all_cons, List.all_nil, id, Bool.and_true]
          rw [h a1, h a2]
          exact (Nat.testBit_and _ _ _).symm
        by_cases h1 : o = 1
        · simp only [h1, ↓reduceIte, one_ne_zero]
          show ([w.getD a1 false, w.getD a2 false].any id) = (Nat.lor (W.getD a1 0) (W.getD a2 0)).testBit c
          simp only [List.any_cons, List.any_nil, id, Bool.or_false]
          rw [h a1, h a2]
          exact (Nat.testBit_or _ _ _).symm
        · simp only [h0, h1, ↓reduceIte]
          show ([].all id) = M120.testBit c
          rw [show M120 = 2 ^ 64 - 1 from rfl, Nat.testBit_two_pow_sub_one]
          simp [hc]
      · simp only [show ¬ j < W.length by omega, show j ≠ W.length by omega, ↓reduceIte]
        exact (Nat.zero_testBit c).symm

def cmOK (n : ℕ) (cmF : List ℕ) : Bool :=
  decide (n ≤ 6) && cmF.length == n && (List.range n).all (fun i => (List.range (2 ^ n)).all (fun c =>
    (cmF.getD i 0).testBit c == c.testBit i))

theorem wc_eval {n : ℕ} {cmF : List ℕ} (hcm : cmOK n cmF = true) (d : Ent) (x : Fin n → Bool) :
    (wc d).eval (List.ofFn x) = ((tabs cmF d.gs).getD d.out 0).testBit (tableIndex x) := by
  simp only [cmOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hcm
  obtain ⟨⟨hn6, hlen⟩, hcm2⟩ := hcm
  have hc64 : tableIndex x < 64 := lt_of_lt_of_le (tableIndex_lt x)
    (by calc 2 ^ n ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide) hn6
         _ = 64 := by norm_num)
  have := tabs_rel (tableIndex x) hc64 d.gs (List.ofFn x) cmF (by simp [hlen]) (by
    intro j
    by_cases hj : j < n
    · have := hcm2 j hj (tableIndex x) (tableIndex_lt x)
      rw [this, testBit_tableIndex x ⟨j, hj⟩]
      simp [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hj]
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]
      simp) d.out
  exact this

def witOK (n : ℕ) (bc cmF : List ℕ) (d : Ent) : Bool :=
  decide (d.gs.length ≤ d.need + 1) && bc.all (fun z => bt ((tabs cmF d.gs).getD d.out 0) z == bt d.T z)

def pcol (cols : List ℕ) (k : ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun c _ ih => Nat.add (Bool.rec 0 1 (bt c k)) (Nat.mul 2 ih)) cols

theorem testBit_pcol (k : ℕ) : ∀ (cols : List ℕ) (i : ℕ),
    (pcol cols k).testBit i = (decide (i < cols.length) && (cols.getD i 0).testBit k) := by
  intro cols
  induction cols with
  | nil => intro i; simp [pcol]
  | cons a as ih =>
    intro i
    have h0 : pcol (a :: as) k = Nat.add (Bool.rec 0 1 (bt a k)) (Nat.mul 2 (pcol as k)) := rfl
    rw [h0]
    have e : Nat.add (Bool.rec 0 1 (bt a k)) (Nat.mul 2 (pcol as k)) =
        2 * pcol as k + (if a.testBit k then 1 else 0) := by
      rw [bt_eq]; change (Bool.rec 0 1 (a.testBit k) : ℕ) + 2 * pcol as k = _
      cases a.testBit k <;> simp [Nat.add_comm]
    rw [e]
    cases i with
    | zero =>
      rw [Nat.testBit_zero]
      cases hz : a.testBit k <;> simp [hz]
    | succ i =>
      rw [Nat.testBit_succ]
      have : (2 * pcol as k + (if a.testBit k = true then 1 else 0)) / 2 = pcol as k := by
        split <;> omega
      rw [this, ih i]
      simp

def insOf (cols : List ℕ) : List ℕ := cols.map (fun c => M120 - c)

noncomputable def srchOK (d : Ent) : Bool :=
  if d.need = 1 then (insOf d.cols).all (fun w => !(Nat.beq w M60) && !(Nat.beq w gN))
  else (rootsN (d.need - 1) (insOf d.cols)).all (fun ws => !nisGoal ws) &&
    (allKids (d.need - 2) (insOf d.cols)).all (dead (d.need - 2))

def sampOK (n : ℕ) (bc : List ℕ) (d : Ent) : Bool :=
  d.cols.length == n && d.cols.all (fun c => decide (c < 2 ^ 64)) &&
   (List.range 64).all (fun k => decide (pcol d.cols k ∈ bc) && (bt d.T (pcol d.cols k) == decide (k < 32))) &&
   decide (insOf d.cols).Nodup

noncomputable def boundOK (n : ℕ) (bc : List ℕ) (d : Ent) : Bool :=
  Nat.beq d.need 0 || (sampOK n bc d && srchOK d)

theorem ngoal_bit : ∀ k : Fin 64, (~~~goal)[k.val] = decide (k.val < 32) := by decide

theorem goal_toNat : goal.toNat = gN := by decide

theorem ngoal_toNat : (~~~goal).toNat = M60 := by decide

theorem legal_of_fanInTwo {C : Circuit} (h : FanInTwo C) : ∀ g ∈ C.gates, legal g := by
  intro g hg
  obtain ⟨h1, h2⟩ := h g hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
  exact ⟨h1, h2⟩

theorem entry_bound (n e top : ℕ) (bc : List ℕ)
    (hbc : ∀ c < 2 ^ n, c ∈ bc ↔ (e ≤ wt (dec n c) ∧ wt (dec n c) ≤ top))
    (d : Ent) (hok : boundOK n bc d = true) (C : Circuit) (hC : FanInTwo C) (hcomp : Comp n e top d.T C) :
    d.need ≤ binaryCost C.gates := by
  unfold boundOK at hok
  rcases Bool.eq_false_or_eq_true (Nat.beq d.need 0) with h0 | h0
  · have := Nat.eq_of_beq_eq_true h0
    omega
  rw [h0, Bool.false_or, Bool.and_eq_true] at hok
  obtain ⟨hsmp, hsrch⟩ := hok
  have hn0 : d.need ≠ 0 := fun h => by rw [h] at h0; exact Bool.noConfusion h0
  unfold sampOK at hsmp
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hsmp
  obtain ⟨⟨⟨hlen, hlt⟩, hsamp⟩, hnd⟩ := hsmp
  let colsW : List W := d.cols.map (BitVec.ofNat 64)
  let insW : List W := colsW.map (fun u => ~~~u)
  have hins : insW.map BitVec.toNat = insOf d.cols := by
    simp only [insW, colsW, insOf, List.map_map]
    apply List.map_congr_left
    intro c hc
    simp only [Function.comp, BitVec.toNat_not, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (hlt c hc)]
    rfl
  have hndW : insW.Nodup := by
    have : (insW.map BitVec.toNat).Nodup := hins ▸ hnd
    exact this.of_map _

  let xs (k : Fin 64) : Fin n → Bool := fun i => (colsW.getD i 0)[k.val]
  have hxs : ∀ (k : Fin 64) (i : Fin n), xs k i = (d.cols.getD i 0).testBit k := by
    intro k i
    simp only [xs, colsW]
    have hi : (i : ℕ) < d.cols.length := by rw [hlen]; exact i.2
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]
    simp only [Option.map_some, Option.getD_some]
    rw [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (hlt _ (List.getElem_mem hi)), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rfl
  have hcode : ∀ k : Fin 64, tableIndex (xs k) = pcol d.cols k := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    rw [testBit_pcol]
    by_cases hi : i < n
    · rw [testBit_tableIndex _ ⟨i, hi⟩, hxs k ⟨i, hi⟩]
      simp [hlen, hi]
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (tableIndex_lt _) (Nat.pow_le_pow_right (by decide)
        (Nat.le_of_not_lt hi)))]
      simp [hlen, hi]
  have hval : ∀ k : Fin 64, C.eval (List.ofFn (xs k)) = decide (k.val < 32) := by
    intro k
    have hs := hsamp k.val k.2
    rw [bt_eq] at hs
    obtain ⟨hmem, hT⟩ := hs
    have hlt2 : pcol d.cols k < 2 ^ n := by rw [← hcode k]; exact tableIndex_lt _
    have hx : xs k = dec n (pcol d.cols k) := by rw [← hcode k, dec_tableIndex]
    have hb := (hbc _ hlt2).mp hmem
    rw [← hx] at hb
    rw [hcomp (xs k) hb.1 hb.2, hcode k]
    exact hT
  have hof : ∀ k : Fin 64, List.ofFn (xs k) = colsW.map (bit k) := by
    intro k
    apply List.ext_getElem
    · simp [colsW, hlen]
    · intro i h1 h2
      simp only [List.getElem_ofFn, List.getElem_map, xs, bit]
      have hi : i < colsW.length := by simpa using h2
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  have he : ∀ k : Fin 64, (C.gates.foldl step (colsW.map (bit k))).getD C.output false = bit k (~~~goal) := by
    intro k
    have := hval k
    rw [hof k] at this
    exact this.trans (ngoal_bit k).symm
  have hw : ∀ u ∈ colsW, holds insW.toFinset u := by
    intro u hu
    exact .inr (.inr ⟨~~~u, List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, rfl⟩), .inr BitVec.not_not.symm⟩)
  obtain ⟨t, ht, run⟩ := compile C.gates C.output (legal_of_fanInTwo hC) colsW insW.toFinset hw he
  by_contra hlow
  have lift : ∀ {a b : ℕ}, a ≤ b → build basicOps t a insW.toFinset → build basicOps t b insW.toFinset := by
    intro a b h hr
    induction h with
    | refl => exact hr
    | step _ ih => exact Or.inl ih
  have hrun := lift (show binaryCost C.gates ≤ d.need - 1 by omega) run
  unfold srchOK at hsrch
  split_ifs at hsrch with h1
  · rw [h1] at hrun
    have hmem : t ∈ insW.toFinset := hrun
    have hmem2 : t.toNat ∈ insOf d.cols := by
      rw [← hins]; exact List.mem_map.mpr ⟨t, List.mem_toFinset.mp hmem, rfl⟩
    have := List.all_eq_true.mp hsrch _ hmem2
    rcases ht with rfl | rfl
    · rw [goal_toNat] at this; simp [Nat.beq_refl] at this
    · rw [ngoal_toNat] at this; simp [Nat.beq_refl] at this
  · rw [Bool.and_eq_true] at hsrch
    obtain ⟨hr0, hk0⟩ := hsrch
    have e1 : d.need - 1 = (d.need - 2) + 1 := by omega
    rw [e1] at hrun hr0
    rw [← hins] at hr0 hk0
    exact refute (d.need - 2) insW hndW hr0 hk0 t ht hrun

structure BD where
  n : ℕ
  e : ℕ
  top : ℕ
  smax : ℕ
  bc : List ℕ
  bcl : List (ℕ × ℕ)
  cms : List ℕ
  cmF : List ℕ
  sc : List (ℕ × ℕ)
  tree : Tr
  canon : List Ent

noncomputable def goodT (D : BD) (U : ℕ) : Bool := look D.tree (bub D.sc (invP U D.cms 0) U)

def WMB (l : List (ℕ × ℕ)) : Bool :=
  List.rec (motive := fun _ => Bool) true
    (fun p rest ih => (p.1 :: rest.map Prod.fst).all (fun i => !p.2.testBit i) && ih) l

theorem WMB_spec : ∀ l : List (ℕ × ℕ), WMB l = true → WM l := by
  intro l
  induction l with
  | nil => intro _; trivial
  | cons p rest ih =>
    intro h
    have h0 : WMB (p :: rest) = ((p.1 :: rest.map Prod.fst).all (fun i => !p.2.testBit i) && WMB rest) := rfl
    rw [h0, Bool.and_eq_true] at h
    refine ⟨?_, ih h.2⟩
    intro i hi
    have := List.all_eq_true.mp h.1 i hi
    simpa using this

def bclOK (D : BD) : Bool :=
  (D.bcl.map Prod.fst == D.bc) && decide D.bc.Nodup && D.bc.all (fun c => decide (c < 2 ^ D.n)) && WMB D.bcl &&
  D.bcl.all (fun p => decide (p.2 < 2 ^ (2 ^ D.n)) &&
    (List.range (2 ^ D.n)).all (fun y => !p.2.testBit y || (decide (y ∈ D.bc) && Nat.land y p.1 == y)))

noncomputable def nodeOK (D : BD) (key v : ℕ) : Bool :=
  decide (v >>> 18 < D.canon.length) && permPairB D.n (decT D.n v) (invL D.n (decT D.n v)) &&
  D.bc.all (fun z => bt (D.canon.getD (v >>> 18) ent0).T z == bt key (pcode z (decT D.n v)))

noncomputable def entOK (D : BD) (d : Ent) : Bool :=
  decide (d.need ≤ D.smax) && (decide (D.smax ≤ d.need) || witOK D.n D.bc D.cmF d) && boundOK D.n D.bc d

def bandP (D : BD) : Prop := ∀ c < 2 ^ D.n, c ∈ D.bc ↔ (D.e ≤ wt (dec D.n c) ∧ wt (dec D.n c) ≤ D.top)

theorem permPair_symm {n : ℕ} {ρ ρ' : List ℕ} (h : permPair n ρ ρ') : permPair n ρ' ρ :=
  fun i hi => ⟨(h i hi).2.1, (h i hi).1, (h i hi).2.2.2, (h i hi).2.2.1⟩

theorem size_of_not {C : Circuit} (h : ∃ g ∈ C.gates, g.op = GateOp.not) : binaryCost C.gates + 1 ≤ C.size := by
  obtain ⟨g, hg, ho⟩ := h
  have : (C.gates.filter isBinary).length < C.gates.length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨g, hg, by simp [isBinary, ho]⟩
  unfold binaryCost Circuit.size
  omega

theorem bandMain (D : BD) (hband : bandP D) (hbcl : bclOK D = true) (hsc : scOK D.n D.sc = true)
    (hcov : genOK (goodT D) D.bcl 0 = true) (htree : treeAll (nodeOK D) D.tree = true)
    (hcm : cmOK D.n D.cmF = true) (hcan : D.canon.all (entOK D) = true) :
    ∀ (s : ℕ) (f : (Fin D.n → Bool) → Bool), s ≤ D.smax →
      (∀ x y : Fin D.n → Bool, D.e ≤ wt x → wt y ≤ D.top → x ≤ y → f x = true → f y = true) →
      (∃ C : Circuit, FanInTwo C ∧ C.size ≤ s ∧
        ∀ x : Fin D.n → Bool, D.e ≤ wt x → wt x ≤ D.top → C.eval (List.ofFn x) = f x) →
      ∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧
        ∀ x : Fin D.n → Bool, D.e ≤ wt x → wt x ≤ D.top → C.eval (List.ofFn x) = f x := by
  intro s f hs hmono ⟨C, hC, hCs, hCe⟩
  by_cases hnot : ∃ g ∈ C.gates, g.op = GateOp.not
  swap
  · refine ⟨C, ?_, hCs, hCe⟩
    intro g hg
    obtain ⟨h1, h2⟩ := hC g hg
    refine ⟨?_, h2⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 ⊢
    rcases h1 with h | h | h
    · exact .inl h
    · exact .inr h
    · exact absurd ⟨g, hg, h⟩ hnot
  have hinb : ∀ x : Fin D.n → Bool, D.e ≤ wt x → wt x ≤ D.top → tableIndex x ∈ D.bc := by
    intro x h1 h2
    exact (hband _ (tableIndex_lt x)).mpr (by rw [dec_tableIndex]; exact ⟨h1, h2⟩)
  let U := tab D.n D.bc f
  have hU : ∀ x : Fin D.n → Bool, D.e ≤ wt x → wt x ≤ D.top → f x = U.testBit (tableIndex x) := by
    intro x h1 h2
    simp only [U]
    rw [testBit_tab, dec_tableIndex]
    simp [hinb x h1 h2]
  have hCU : Comp D.n D.e D.top U C := fun x h1 h2 => (hCe x h1 h2).trans (hU x h1 h2)

  unfold bclOK at hbcl
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hbcl
  obtain ⟨⟨⟨⟨hmap, hnd⟩, hbclt⟩, hwm⟩, hmask⟩ := hbcl
  have hbclt' : ∀ c ∈ D.bc, c < 2 ^ D.n := fun c hc => by simpa using List.all_eq_true.mp hbclt c hc
  have hgood : goodT D U = true := by
    apply genOK_complete (goodT D) D.bcl 0 U hcov (WMB_spec _ hwm) (hmap ▸ hnd)
    · intro p hp hne
      obtain ⟨y, hy⟩ := Nat.exists_testBit_of_ne_zero hne
      rw [Nat.testBit_and, Bool.and_eq_true] at hy
      have hm := List.all_eq_true.mp hmask p hp
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hm
      have hy2 : y < 2 ^ D.n := by
        by_contra hc
        have := hy.2
        rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hm.1 (Nat.pow_le_pow_right (by decide)
          (Nat.le_of_not_lt hc)))] at this
        exact Bool.noConfusion this
      have hm2 := hm.2 y hy2
      rw [hy.2] at hm2
      simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm2
      obtain ⟨hyb, hsub⟩ := hm2
      have hUy := hy.1
      simp only [U] at hUy
      rw [testBit_tab] at hUy
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hUy
      have hp1 : p.1 ∈ D.bc := hmap ▸ List.mem_map.mpr ⟨p, hp, rfl⟩
      have hyband := (hband y hy2).mp hyb
      have hp1band := (hband p.1 (hbclt' p.1 hp1)).mp hp1
      have hle : dec D.n y ≤ dec D.n p.1 := by
        intro i
        have key : y.testBit i = true → p.1.testBit i = true := by
          intro hyi
          have := congrArg (fun z => z.testBit i) hsub
          change (y &&& p.1).testBit i = y.testBit i at this
          rw [Nat.testBit_and, hyi, Bool.true_and] at this
          exact this
        change y.testBit i ≤ p.1.testBit i
        cases h : y.testBit i
        · exact Bool.false_le _
        · rw [key h]
      have hfp := hmono (dec D.n y) (dec D.n p.1) hyband.1 hp1band.2 hle hUy.2
      simp only [U]
      rw [testBit_tab]
      simp [hp1, hfp]
    · intro i hi
      simp only [U]
      rw [testBit_tab, Nat.zero_testBit]
      have : i ∉ D.bc := hmap ▸ hi
      simp [this]
    · intro i _
      exact Nat.zero_testBit i

  obtain ⟨v, hv⟩ := look_mem _ _ hgood
  have hnode := treeAll_mem _ _ _ _ htree hv
  unfold nodeOK at hnode
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hnode
  obtain ⟨⟨hcl, hpp⟩, hrel⟩ := hnode
  have hp := permPairB_spec hpp
  have hlenT : (decT D.n v).length = D.n := by simp [decT]
  let d := D.canon.getD (v >>> 18) ent0
  have hdmem : d ∈ D.canon := by
    simp only [d, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcl, Option.getD_some]
    exact List.getElem_mem hcl
  have hd := List.all_eq_true.mp hcan d hdmem
  unfold entOK at hd
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hd
  obtain ⟨⟨hns, hwit⟩, hbound⟩ := hd

  obtain ⟨C1, h1F, h1N, h1s, h1b, h1c⟩ := bub_fwd D.n D.e D.top D.sc (invP U D.cms 0) U C hsc hC hnot hCU
  have hrel' : ∀ x : Fin D.n → Bool, D.e ≤ wt x → wt x ≤ D.top →
      d.T.testBit (tableIndex x) =
        (bub D.sc (invP U D.cms 0) U).testBit (tableIndex (fun i : Fin D.n => x ⟨(decT D.n v).getD i 0, (hp i i.2).1⟩)) := by
    intro x h1 h2
    have := hrel _ (hinb x h1 h2)
    rw [bt_eq, bt_eq, pcode_tableIndex _ hlenT (fun i hi => (hp i hi).1)] at this
    exact this
  have hC2 : Comp D.n D.e D.top d.T (relabel D.n (decT D.n v) C1) := by
    intro x h1 h2
    rw [relabel_eval _ _ (fun i hi => (hp i hi).1)]
    rw [h1c _ (by rw [wt_perm _ _ hp]; exact h1) (by rw [wt_perm _ _ hp]; exact h2)]
    exact (hrel' x h1 h2).symm
  have hb := entry_bound D.n D.e D.top D.bc hband d hbound _ (relabel_fanInTwo _ _ _ h1F) hC2
  rw [relabel_binaryCost, h1b] at hb
  have hsz := size_of_not hnot
  rcases hwit with hbig | hwit
  · exfalso
    omega

  unfold witOK at hwit
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hwit
  obtain ⟨hwl, hwe⟩ := hwit
  have hW : Comp D.n D.e D.top d.T (wc d) := by
    intro x h1 h2
    rw [wc_eval hcm d x]
    have := hwe _ (hinb x h1 h2)
    rw [bt_eq, bt_eq] at this
    exact this
  have hp' := permPair_symm hp
  have hM1 : Comp D.n D.e D.top (bub D.sc (invP U D.cms 0) U) (relabel D.n (invL D.n (decT D.n v)) (wc d)) := by
    intro x h1 h2
    rw [relabel_eval _ _ (fun i hi => (hp' i hi).1)]
    have hy1 := wt_perm _ _ hp' x
    rw [hW _ (by rw [hy1]; exact h1) (by rw [hy1]; exact h2)]
    rw [hrel' _ (by rw [hy1]; exact h1) (by rw [hy1]; exact h2)]
    congr 2
    funext i
    congr 1
    ext
    exact (hp i i.2).2.2.1
  obtain ⟨M', hM'm, hM's, hM'c⟩ := bub_back D.n D.e D.top D.sc (invP U D.cms 0) U _ s hsc
    (relabel_monotone2 _ _ _ (wc_mono d)) (by rw [relabel_size, wc_size]; omega) hM1
  exact ⟨M', hM'm, hM's, fun x h1 h2 => (hM'c x h1 h2).trans (hU x h1 h2).symm⟩

noncomputable def expand (l : List (ℕ × ℕ)) : ℕ → List ℕ :=
  List.rec (motive := fun _ => ℕ → List ℕ) (fun T => [T])
    (fun p _ ih T => Bool.rec (ih (Nat.lor T (Nat.pow 2 p.1))) (ih T ++ ih (Nat.lor T (Nat.pow 2 p.1)))
      (Nat.beq (Nat.land T p.2) 0)) l

theorem genOK_expand (g : ℕ → Bool) : ∀ (l : List (ℕ × ℕ)) (T : ℕ), genOK g l T = (expand l T).all g := by
  intro l
  induction l with
  | nil => intro T; change g T = [T].all g; simp
  | cons p rest ih =>
    intro T
    have h1 : genOK g (p :: rest) T = Bool.rec (motive := fun _ => Bool)
        (genOK g rest (Nat.lor T (Nat.pow 2 p.1)))
        (Bool.rec (motive := fun _ => Bool) false (genOK g rest (Nat.lor T (Nat.pow 2 p.1)))
          (genOK g rest T)) (Nat.beq (Nat.land T p.2) 0) := rfl
    have h2 : expand (p :: rest) T = Bool.rec (motive := fun _ => List ℕ)
        (expand rest (Nat.lor T (Nat.pow 2 p.1)))
        (expand rest T ++ expand rest (Nat.lor T (Nat.pow 2 p.1))) (Nat.beq (Nat.land T p.2) 0) := rfl
    rw [h1, h2]
    cases Nat.beq (Nat.land T p.2) 0
    · exact ih _
    · show Bool.rec (motive := fun _ => Bool) false (genOK g rest (Nat.lor T (Nat.pow 2 p.1)))
          (genOK g rest T) = _
      rw [List.all_append, ih, ih]
      cases (expand rest T).all g <;> rfl

theorem genOK_append (good : ℕ → Bool) : ∀ (l1 l2 : List (ℕ × ℕ)) (T : ℕ),
    genOK good (l1 ++ l2) T = genOK (genOK good l2) l1 T := by
  intro l1 l2
  induction l1 with
  | nil => intro T; rfl
  | cons p rest ih =>
    intro T
    rw [List.cons_append, genOK_cons, genOK_cons, ih, ih]

theorem cov_of_parts (good : ℕ → Bool) (l : List (ℕ × ℕ)) (d : ℕ) (parts : List ℕ)
    (hp : expand (l.take d) 0 = parts) (h : parts.all (genOK good (l.drop d)) = true) :
    genOK good l 0 = true := by
  rw [← List.take_append_drop d l, genOK_append, genOK_expand, hp]
  exact h

theorem all_of_drop {α : Type} (p : α → Bool) (l : List α) (h : (l.drop 0).all p = true) : l.all p = true := h

def canon512 : List Ent := [
  ⟨0, 0, [], [], 200⟩,
  ⟨8, 0, [], [(0, 0, 1)], 5⟩,
  ⟨40, 1, [10664946843042971647, 5297430885566659059, 6945190645117863436, 9414962350311604224, 239031079099432960], [(1, 1, 2), (0, 0, 5)], 6⟩,
  ⟨104, 3, [144538113268629487, 13855888656301980147, 3473478216270726684, 6090742875358756864, 12184829090699673600], [(0, 0, 2), (1, 0, 2), (1, 1, 5), (0, 6, 7)], 8⟩,
  ⟨552, 2, [1267831396106239, 13916477725483738051, 1876396070110546956, 7517374880556716080, 13007727232427229184], [(1, 2, 3), (1, 1, 5), (0, 0, 6)], 7⟩,
  ⟨576, 2, [15006640695433354252, 4974372374805095411, 9948806318825808883, 2343438370643500044, 279288048083009536], [(0, 1, 2), (0, 0, 3), (1, 5, 6)], 7⟩,
  ⟨584, 3, [41167166984041459, 289781266895728591, 7505895601146547212, 11622828153723818032, 15136944693754986496], [(0, 1, 2), (1, 1, 3), (1, 0, 5), (0, 6, 7)], 8⟩,
  ⟨616, 4, [1171077901445021679, 9373401027435258771, 47934345399225372, 2680509020236681312, 5209744477635215360], [(0, 1, 2), (1, 2, 3), (1, 0, 5), (1, 1, 6), (0, 7, 8)], 9⟩,
  ⟨1632, 2, [591241013697984435, 4802113479049988172, 9244488201656315791, 1533846349231706224, 2419064119572299776], [(1, 0, 1), (1, 2, 3), (0, 5, 6)], 7⟩,
  ⟨1640, 4, [4620975952127672175, 613618278669935507, 169531537385016348, 10759825462372896992, 2426660645408604160], [(1, 2, 3), (0, 0, 5), (1, 0, 5), (1, 1, 6), (0, 7, 8)], 9⟩,
  ⟨5736, 6, [4616754926986608239, 586598879905769107, 182476087803988252, 10755035989722370528, 2449463417057050624], [(0, 0, 1), (1, 0, 1), (0, 2, 3), (1, 2, 3), (1, 6, 7), (0, 8, 9), (1, 5, 10)], 11⟩,
  ⟨131624, 3, [369367187455, 2630883943748994819, 5194155636195088396, 9307157159823384624, 1319049468985606336], [(1, 1, 2), (1, 4, 5), (1, 3, 6), (0, 0, 7)], 8⟩,
  ⟨131626, 0, [], [], 0⟩,
  ⟨131648, 3, [19792121951154236, 1300015551032070083, 2600066284259381187, 13880554781522653196, 9887701499725611056], [(0, 1, 2), (1, 3, 4), (0, 0, 6), (1, 5, 7)], 8⟩,
  ⟨131656, 4, [581599121387694067, 4622247953950695183, 9320860270630918156, 1336630247060021296, 2657462979501490368], [(0, 1, 2), (1, 1, 3), (1, 0, 5), (1, 4, 6), (0, 7, 8)], 9⟩,
  ⟨131688, 5, [4611686728170225647, 588430116531979795, 96079762602579996, 10563661592830419040, 2658870904139809152], [(0, 1, 2), (1, 2, 3), (1, 1, 4), (1, 6, 7), (0, 0, 8), (1, 5, 9)], 10⟩,
  ⟨131690, 1, [4294475763, 372257553880942093, 3050441122586793998, 6024033512038342672, 11305782326130114592], [(0, 1, 2), (1, 0, 5)], 6⟩,
  ⟨132192, 4, [2334627403824893891, 338422072107593788, 74744847633866511, 5353836713407815728, 10633342317670432960], [(1, 2, 3), (1, 2, 4), (0, 1, 5), (0, 0, 6), (1, 7, 8)], 9⟩,
  ⟨132200, 5, [20409710356242319, 2351446568709613171, 366295739842156572, 5357500423592222816, 10639249443888562560], [(1, 2, 3), (1, 2, 4), (1, 0, 5), (0, 0, 6), (0, 1, 7), (1, 8, 9)], 10⟩,
  ⟨132704, 4, [9301202691840290739, 1392899007683219532, 300347041266245135, 2929983121199489136, 5675161152854688128], [(1, 0, 1), (0, 0, 4), (1, 3, 6), (1, 2, 7), (0, 5, 8)], 9⟩,
  ⟨132712, 5, [1262712536943, 2351446981030167699, 368547539655809052, 5357498224573194464, 10657264941905478400], [(1, 2, 3), (1, 1, 4), (0, 1, 5), (1, 5, 6), (1, 0, 7), (0, 8, 9)], 10⟩,
  ⟨132714, 2, [4287168403, 622065358231503981, 6133155067521865742, 11986796944782008432, 4316197216323633280], [(1, 2, 3), (0, 1, 5), (1, 0, 6)], 7⟩,
  ⟨136256, 5, [2622970337714774112, 36488968337989519, 4695571136826460051, 744316633566140444, 10635556459210874976], [(0, 1, 2), (1, 1, 2), (0, 0, 4), (0, 3, 6), (1, 7, 8), (1, 5, 9)], 10⟩,
  ⟨136264, 6, [9338924668054146947, 145531457568751167, 1488600516936716364, 2977552392255332464, 5648983980028985728], [(0, 2, 3), (1, 2, 3), (0, 0, 4), (1, 1, 5), (1, 0, 6), (0, 8, 9), (1, 7, 10)], 11⟩,
  ⟨136296, 6, [83603591394303759, 9372562787233852531, 1460380726383333532, 3002111221420302560, 5680791751900529408], [(0, 1, 2), (1, 1, 2), (1, 0, 3), (0, 0, 4), (1, 5, 7), (0, 6, 9), (1, 8, 10)], 11⟩,
  ⟨136808, 7, [2362223640175, 2344695979629791379, 370510167917678876, 5355237628666552800, 10664026938416301568], [(1, 0, 2), (1, 2, 4), (0, 1, 5), (1, 1, 5), (0, 0, 6), (0, 3, 8), (1, 9, 10), (1, 7, 11)], 12⟩,
  ⟨136810, 4, [4286693139, 327085080727914605, 2964653377103220878, 5931628080945193200, 11528719166383063296], [(0, 2, 3), (1, 2, 3), (0, 1, 6), (1, 0, 7), (1, 5, 8)], 9⟩,
  ⟨394848, 3, [660063844543511987, 5271751728896131660, 1321269975130250255, 11876669653993939056, 3928459389589029760], [(1, 0, 1), (1, 2, 4), (1, 3, 6), (0, 5, 7)], 8⟩,
  ⟨394856, 5, [1262666398575, 2305848034849178771, 386843413141936156, 5384801297309933792, 10656979068886517504], [(1, 2, 4), (1, 3, 5), (0, 1, 6), (1, 1, 6), (1, 0, 7), (0, 8, 9)], 10⟩,
  ⟨394858, 3, [4241095827, 5660283896685, 3269147179490875406, 6249492494484512880, 11233440370945688448], [(1, 2, 3), (1, 4, 5), (0, 1, 6), (1, 0, 7)], 8⟩,
  ⟨394862, 0, [], [(1, 0, 1)], 5⟩,
  ⟨397864, 7, [643989454271, 9443782347502685699, 1537157149438595148, 3074384182286114928, 5544125755115471744], [(1, 0, 3), (0, 1, 4), (1, 3, 4), (0, 2, 5), (1, 1, 7), (1, 6, 8), (0, 0, 9), (1, 10, 11)], 12⟩,
  ⟨397866, 3, [4039376679, 3679173993660681409, 6148845098453766170, 12297756167601266716, 14767497379653353696], [(0, 2, 3), (0, 1, 4), (1, 0, 6), (1, 5, 7)], 8⟩,
  ⟨397888, 6, [4955514591670149324, 885673117370834691, 1266940940941794867, 12261657087737569340, 3688571790944125376], [(1, 1, 3), (0, 1, 4), (1, 3, 4), (0, 2, 5), (0, 0, 7), (1, 6, 8), (1, 9, 10)], 11⟩,
  ⟨397896, 5, [77973592705084851, 588293726372339215, 6004727977654571084, 12441871407229198448, 3945347888191669120], [(1, 0, 1), (1, 0, 2), (1, 1, 3), (0, 4, 5), (0, 6, 7), (1, 8, 9)], 10⟩,
  ⟨397928, 6, [1262477654895, 9374818847888460819, 1487402324140150940, 3123994284374139104, 5612947486428694272], [(1, 0, 1), (1, 0, 2), (1, 1, 3), (1, 2, 4), (0, 6, 7), (0, 5, 8), (1, 9, 10)], 11⟩,
  ⟨397930, 4, [4052352147, 1304369359585938189, 11863695459727315054, 6582758866914123888, 7918791045398135680], [(1, 1, 3), (0, 1, 4), (0, 2, 5), (1, 6, 7), (1, 0, 8)], 9⟩,
  ⟨398944, 5, [655846667694127923, 5267536201303671884, 1316195179224799375, 11862727846553772272, 3955622824353269504], [(1, 0, 1), (1, 2, 4), (1, 2, 5), (0, 5, 6), (1, 3, 8), (0, 7, 9)], 10⟩,
  ⟨398952, 7, [2362177500783, 2305852432893003923, 384020966796513564, 5380007426612896224, 10664018142327606784], [(0, 0, 1), (1, 0, 1), (1, 3, 4), (1, 3, 6), (0, 6, 7), (0, 2, 8), (1, 5, 10), (1, 9, 11)], 12⟩,
  ⟨398954, 5, [4240685331, 9223383192815011437, 1537012297370980494, 3074094117374419184, 5764102847260002048], [(1, 1, 2), (1, 2, 4), (0, 1, 6), (1, 3, 7), (0, 5, 8), (1, 0, 9)], 10⟩,
  ⟨398958, 2, [3865082693, 2038932618, 768476248196909107, 13066297306307629116, 6917276964631871680], [(1, 0, 1), (0, 2, 3), (1, 5, 6)], 7⟩,
  ⟨1447464, 5, [1193741136703, 9596067181651121219, 1525621348521904268, 3085212172800286960, 5391690562548207360], [(1, 3, 4), (0, 0, 5), (1, 0, 5), (1, 1, 6), (1, 2, 8), (0, 7, 9)], 10⟩,
  ⟨1447466, 3, [4035426439, 1525621903490290457, 6137443266156840034, 12308654801737490556, 3085636996857612160], [(1, 1, 2), (1, 3, 4), (0, 5, 6), (1, 0, 7)], 8⟩,
  ⟨1447528, 7, [4611688377423505007, 576470178805237907, 72146693010051356, 10590672195478462944, 2665607611883593216], [(0, 0, 1), (1, 3, 4), (0, 2, 6), (1, 2, 6), (1, 1, 7), (1, 0, 9), (0, 8, 10), (1, 5, 11)], 12⟩,
  ⟨1447530, 5, [2133274899, 1152941457117021805, 144406055887095950, 11959977657151021296, 5331317478333124352], [(0, 1, 2), (1, 1, 2), (1, 3, 4), (0, 6, 7), (1, 0, 8), (1, 5, 9)], 10⟩,
  ⟨1447534, 3, [2660299845, 1730619530, 9223421598500389683, 3169777864795754556, 6196551490647098304], [(1, 0, 1), (1, 3, 4), (0, 2, 6), (1, 5, 7)], 8⟩,
  ⟨1447550, 1, [1252269257, 2496227602, 655536676, 13942932546477294599, 4611620841226764344], [(1, 0, 1), (1, 2, 5)], 6⟩,
  ⟨18224744, 8, [288232737912915567, 2341881229868189843, 4616278713385177372, 657983221069881824, 10542368175768354304], [], 0⟩,
  ⟨18224746, 7, [1946034451, 1188987846291097197, 11534290984707868814, 370509377905447152, 5352955867153145600], [(0, 3, 4), (1, 3, 4), (0, 2, 6), (1, 2, 6), (0, 1, 8), (1, 0, 9), (1, 7, 10), (1, 5, 11)], 12⟩,
  ⟨18224750, 5, [3329861701, 429797514, 5332324713142158131, 9271368108449219644, 3843051252652984256], [(0, 2, 3), (1, 2, 3), (1, 4, 5), (0, 6, 7), (1, 0, 8), (1, 1, 9)], 10⟩,
  ⟨18224766, 3, [613832969, 1227532818, 2454533156, 2269883786847060167, 16176860286861443320], [(1, 1, 2), (0, 3, 4), (1, 5, 6), (1, 0, 7)], 8⟩,
  ⟨18225022, 2, [314854161, 625513762, 1234249284, 2384607368, 18446744073441361935], [(1, 1, 3), (1, 2, 5), (1, 0, 6)], 7⟩,
  ⟨18290558, 0, [], [(2, 0, 0)], 5⟩]

noncomputable def tree512 : Tr :=
  (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf 0 18056 .lf) 266240 1324100 (.nd .lf 397312 3408995 .lf)) 397888 8668808 (.nd (.nd .lf 398368 8668360 .lf) 1049600 1320516 .lf)) 1180672 3409163 (.nd (.nd (.nd .lf 1181248 8665224 .lf) 1184768 4460707 (.nd .lf 1184776 8668248 .lf)) 1311232 3409177 (.nd (.nd .lf 1312288 8661192 .lf) 1315328 4457123 .lf))) 1315336 8661080 (.nd (.nd (.nd (.nd .lf 1315840 2110532 .lf) 1446912 4981460 (.nd .lf 1447424 7082266 .lf)) 1447488 9703636 (.nd (.nd .lf 16777216 266522 .lf) 16777280 1319620 .lf)) 16908352 3410059 (.nd (.nd (.nd .lf 16909408 8664328 .lf) 16912448 4461603 (.nd .lf 16912456 8667800 .lf)) 17039392 3410073 (.nd (.nd .lf 17039968 8660744 .lf) 17043456 1577172 .lf)))) 17043488 4457571 (.nd (.nd (.nd (.nd (.nd .lf 17043496 8659736 .lf) 17043520 2110084 (.nd .lf 17174528 3670691 .lf)) 17174592 4982356 (.nd (.nd .lf 17175104 8917204 .lf) 17175584 8917218 .lf)) 17175648 9704980 (.nd (.nd (.nd .lf 17825792 525411 .lf) 17825800 3410129 (.nd .lf 17826368 4465187 .lf)) 17826376 8657048 (.nd (.nd .lf 17826816 1573588 .lf) 17826848 4464739 .lf))) 17826856 8656152 (.nd (.nd (.nd (.nd .lf 17826880 2102916 .lf) 17829888 795171 (.nd .lf 17829896 5780576 .lf)) 17957888 3670803 (.nd (.nd .lf 17957952 4982412 .lf) 17958464 8913620 .lf)) 17961984 4722851 (.nd (.nd (.nd .lf 17961992 8917274 .lf) 17962048 6292572 .lf) 17962056 9705092 (.nd (.nd .lf 18087936 1050252 .lf) 18088448 3670810 .lf))))) 18088512 6033620 (.nd (.nd (.nd (.nd (.nd (.nd .lf 18088992 6034964 .lf) 18089504 8913634 (.nd .lf 18089568 9712148 .lf)) 18092032 1836124 (.nd (.nd .lf 18092040 6035076 .lf) 18092544 4719267 .lf)) 18092552 8913690 (.nd (.nd (.nd .lf 18092608 6299740 .lf) 18092616 9712260 (.nd .lf 18093056 2363604 .lf)) 18093088 6300188 (.nd (.nd .lf 18093096 9712708 .lf) 18093120 2634820 .lf))) 18219008 2885841 (.nd (.nd (.nd (.nd .lf 18219584 8128721 .lf) 18220064 8128273 (.nd .lf 18220640 10750161 .lf)) 18223104 3933283 (.nd (.nd .lf 18223112 8128161 .lf) 18223680 9176163 .lf)) 18223688 10750105 (.nd (.nd (.nd .lf 18224128 5243604 .lf) 18224160 9175715 .lf) 18224168 10749209 (.nd (.nd .lf 18224192 6555276 .lf) 18224640 7344410 .lf)))) 18224704 9965780 (.nd (.nd (.nd (.nd (.nd .lf 18224736 11280931 .lf) 18224744 12338824 (.nd .lf 18284544 3147985 .lf)) 18285120 8390865 (.nd (.nd .lf 18285600 8390417 .lf) 18286176 11012305 .lf)) 18288640 4195427 (.nd (.nd (.nd .lf 18288648 8390305 .lf) 18289216 9438307 (.nd .lf 18289224 11012249 .lf)) 18289664 5505748 (.nd (.nd .lf 18289696 9437859 .lf) 18289704 11011353 .lf))) 18289728 6817420 (.nd (.nd (.nd (.nd .lf 18290176 7602970 .lf) 18290240 10224340 (.nd .lf 18290272 11535459 .lf)) 18290280 12585169 (.nd (.nd .lf 18290432 7868698 .lf) 18290496 10490068 .lf)) 18290528 11800739 (.nd (.nd (.nd .lf 18290536 12849434 .lf) 18290544 12067363 .lf) 18290552 13115939 (.nd (.nd .lf 18290556 13382724 .lf) 18290558 13649544 .lf))))))

noncomputable def D512 : BD where
  n := 5
  e := 1
  top := 2
  smax := 8
  bc := [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 16, 17, 18, 20, 24]
  bcl := [(1, 0), (2, 0), (3, 6), (4, 0), (5, 18), (6, 20), (8, 0), (9, 258), (10, 260), (12, 272), (16, 0), (17, 65538), (18, 65540), (20, 65552), (24, 65792)]
  cms := [131626, 263244, 1052784, 16783104, 18284544]
  cmF := [2863311530, 3435973836, 4042322160, 4278255360, 4294901760]
  sc := [(0, 572662306), (1, 202116108), (2, 15728880), (3, 65280), (0, 572662306), (1, 202116108), (2, 15728880), (0, 572662306), (1, 202116108), (0, 572662306)]
  tree := tree512
  canon := canon512

set_option maxRecDepth 100000 in
theorem band512 : bandP D512 := by
  unfold bandP
  decide +kernel

set_option maxRecDepth 100000 in
theorem bcl512 : bclOK D512 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem sc512 : scOK D512.n D512.sc = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem tree512ok : treeAll (nodeOK D512) D512.tree = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem cm512 : cmOK D512.n D512.cmF = true := by decide +kernel

def parts512 : List ℕ := [0]

set_option maxRecDepth 100000 in
theorem parts512eq : expand (D512.bcl.take 0) 0 = parts512 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cov512_0 : ((parts512.drop 0).take 1).all (genOK (goodT D512) (D512.bcl.drop 0)) = true := by
  decide +kernel

theorem cov512_end : (parts512.drop 1).all (genOK (goodT D512) (D512.bcl.drop 0)) = true := by decide +kernel

theorem cov512_0_up : (parts512.drop 0).all (genOK (goodT D512) (D512.bcl.drop 0)) = true :=
  all_chunk _ _ 0 1 cov512_0 cov512_end

theorem cov512 : genOK (goodT D512) D512.bcl 0 = true :=
  cov_of_parts _ _ 0 _ parts512eq (all_of_drop _ _ cov512_0_up)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem can512_0 : ((D512.canon.drop 0).take 48).all (entOK D512) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem can512_1 : ((D512.canon.drop 48).take 5).all (entOK D512) = true := by
  decide +kernel

theorem can512_end : (D512.canon.drop 53).all (entOK D512) = true := by decide +kernel

theorem can512_1_up : (D512.canon.drop 48).all (entOK D512) = true :=
  all_chunk _ _ 48 5 can512_1 can512_end

theorem can512_0_up : (D512.canon.drop 0).all (entOK D512) = true :=
  all_chunk _ _ 0 48 can512_0 can512_1_up

theorem can512 : D512.canon.all (entOK D512) = true := all_of_drop _ _ can512_0_up

theorem main512 : ∀ (s : ℕ) (f : (Fin 5 → Bool) → Bool), s ≤ 8 →
    (∀ x y : Fin 5 → Bool, 1 ≤ wt x → wt y ≤ 2 → x ≤ y → f x = true → f y = true) →
    (∃ C : Circuit, FanInTwo C ∧ C.size ≤ s ∧
      ∀ x : Fin 5 → Bool, 1 ≤ wt x → wt x ≤ 2 → C.eval (List.ofFn x) = f x) →
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧
      ∀ x : Fin 5 → Bool, 1 ≤ wt x → wt x ≤ 2 → C.eval (List.ofFn x) = f x :=
  bandMain D512 band512 bcl512 sc512 cov512 tree512ok cm512 can512

def canon523 : List Ent := [
  ⟨0, 0, [], [], 200⟩,
  ⟨128, 1, [10869599174249152511, 3128072570562150399, 5598618337102790655, 8198678017820590080, 10234414485158756352], [(0, 0, 1), (0, 2, 5)], 6⟩,
  ⟨2176, 2, [12207089648496803839, 5958426881568014335, 9735980602913843143, 7268309454737250360, 17881506036590837760], [(0, 0, 1), (1, 2, 3), (0, 5, 6)], 7⟩,
  ⟨10368, 4, [10639919441543954431, 2625927534272298815, 8706106542724468679, 5718570631641723128, 9342715227956838400], [(0, 2, 3), (1, 2, 3), (0, 1, 6), (1, 5, 7), (0, 0, 8)], 9⟩,
  ⟨26752, 6, [10504811452484812543, 2761035523097607999, 14601318456830447559, 9024211656975872504, 1137156706887794688], [(0, 0, 1), (1, 0, 1), (1, 2, 3), (0, 3, 6), (0, 2, 8), (1, 5, 9), (0, 7, 10)], 11⟩,
  ⟨526464, 3, [3073753870061535231, 6147507422295490559, 16176259185695366663, 9772501339033198648, 1866594161262592448], [(0, 0, 1), (1, 3, 4), (1, 2, 6), (0, 5, 7)], 8⟩,
  ⟨526472, 0, [], [(0, 0, 1)], 5⟩,
  ⟨532480, 3, [430118898562498559, 14576447648756691000, 5986052762990251975, 12406657789630844871, 17345172168362192952], [(0, 2, 3), (0, 1, 4), (1, 5, 6), (0, 0, 7)], 8⟩,
  ⟨532608, 4, [6262302406239846399, 16238176255139356615, 9922094285920894527, 1035236586423083064, 3721936470282371520], [(0, 2, 3), (1, 2, 4), (1, 1, 5), (0, 0, 6), (0, 7, 8)], 9⟩,
  ⟨534656, 5, [10792968161595490303, 3040120161539915583, 4860290849959524551, 8988561089557807352, 10360519947901208320], [(1, 1, 3), (1, 3, 4), (0, 1, 6), (1, 2, 7), (0, 0, 8), (0, 5, 9)], 10⟩,
  ⟨534664, 2, [3319248265056092159, 15125525213116039055, 11208116225915959411, 16552356371778355324, 9099511504243261824], [(0, 2, 3), (1, 1, 5), (0, 0, 6)], 7⟩,
  ⟨548864, 5, [14616747890618875847, 13644155729147970040, 1273228065333247551, 2771037818925809215, 5163088351108071872], [(0, 0, 1), (1, 0, 1), (0, 2, 3), (0, 4, 5), (0, 6, 7), (1, 8, 9)], 10⟩,
  ⟨548992, 6, [6228578460440657727, 12308669585003593671, 984793458281543935, 17536393182323785976, 4442790038324905728], [(0, 2, 3), (1, 2, 4), (0, 1, 5), (1, 1, 5), (0, 0, 6), (0, 8, 9), (1, 7, 10)], 11⟩,
  ⟨551040, 7, [12162065746730417919, 5985472118819061567, 2117590978548937159, 16626657261602587128, 9207605042125737472], [(1, 0, 1), (0, 2, 5), (0, 3, 6), (1, 3, 6), (1, 4, 8), (0, 0, 9), (0, 1, 10), (1, 7, 11)], 12⟩,
  ⟨551048, 4, [5062148466732957567, 11072278401673789327, 16875890310572093683, 3809412430956445948, 18376932785148396288], [(0, 0, 1), (1, 0, 1), (0, 2, 3), (1, 5, 7), (0, 6, 8)], 9⟩,
  ⟨2631680, 3, [6185741212574547967, 1059288493530249671, 17056150109432612408, 12926720948408088639, 4273323960428988352], [(1, 1, 2), (1, 3, 4), (0, 5, 6), (0, 0, 7)], 8⟩,
  ⟨2631808, 5, [5951660134823362559, 10187535079377856319, 2982078699246614727, 17793617330554503416, 4582366442419134208], [(1, 3, 4), (0, 1, 5), (1, 1, 5), (1, 2, 6), (0, 0, 7), (0, 8, 9)], 10⟩,
  ⟨2631816, 3, [10687207624178401279, 7757838529672901007, 5407268802834624115, 13202197218494742652, 18214753171723521920], [(1, 3, 4), (0, 2, 5), (1, 1, 6), (0, 0, 7)], 8⟩,
  ⟨2631848, 1, [2927494423858118655, 15427487641127218791, 10899400567422087577, 7957759515578302494, 17985065604863754720], [(1, 1, 2), (0, 0, 5)], 6⟩,
  ⟨2639872, 5, [12490864150693871559, 1651010569240572415, 15914377653801127480, 7725608735485194303, 8333855587255193536], [(0, 0, 1), (0, 1, 3), (0, 0, 4), (1, 2, 5), (1, 6, 7), (0, 8, 9)], 10⟩,
  ⟨2640000, 7, [6084551233294958399, 3137114950161393663, 12889997879344265415, 15956148682604118264, 17264502996298899200], [(0, 0, 1), (0, 1, 3), (0, 0, 4), (0, 2, 5), (1, 2, 5), (1, 6, 7), (0, 9, 10), (1, 8, 11)], 12⟩,
  ⟨2640008, 5, [11768106512725966735, 6676939642064859647, 10883645948777623155, 16949192108601213052, 8991381134734528384], [(0, 0, 1), (0, 1, 3), (0, 0, 4), (1, 6, 7), (0, 2, 8), (1, 5, 9)], 10⟩,
  ⟨2648064, 6, [6120509661540384575, 17123430999809517511, 14892058615446444280, 3696822757123678463, 13499493707783610112], [(0, 0, 1), (1, 0, 1), (0, 0, 4), (1, 2, 5), (1, 3, 7), (0, 6, 8), (0, 9, 10)], 11⟩,
  ⟨2648192, 7, [10432753858564325119, 7715030294368472895, 5558129988701155783, 13168385328987210232, 18430959488946159104], [(0, 1, 2), (1, 1, 2), (0, 3, 5), (1, 3, 5), (0, 0, 6), (1, 4, 8), (0, 9, 10), (1, 7, 11)], 12⟩,
  ⟨2648200, 6, [9601864852052639615, 6532825899178255247, 7508191979375320307, 13033277048987025660, 18376897600776314624], [(0, 0, 2), (0, 2, 3), (1, 0, 6), (1, 4, 6), (0, 1, 7), (0, 5, 8), (1, 9, 10)], 11⟩,
  ⟨2648232, 4, [761269460844150687, 12709555509963643367, 15351201239694730873, 7619950237763731582, 18322850555883423616], [(0, 0, 2), (0, 2, 3), (1, 1, 5), (1, 0, 6), (0, 7, 8)], 9⟩,
  ⟨6842368, 5, [12939065050313252671, 15465754494271088583, 11153859817623927032, 7858641394218287359, 7887938203140767488], [(0, 0, 2), (1, 0, 2), (1, 3, 4), (0, 1, 6), (1, 5, 8), (0, 7, 9)], 10⟩,
  ⟨6842496, 7, [5929154231084760831, 2634969914669387583, 9881585631111049671, 18320503302808109560, 18430889120092945920], [(0, 0, 2), (1, 0, 2), (1, 3, 4), (0, 1, 6), (0, 7, 8), (1, 7, 8), (0, 5, 10), (1, 9, 11)], 12⟩,
  ⟨6842504, 5, [10736807141844705151, 3074026200784298895, 4670924215010606323, 17518862278720454908, 18187676046615133952], [(0, 0, 1), (1, 0, 1), (1, 3, 4), (0, 2, 6), (0, 7, 8), (1, 5, 9)], 10⟩,
  ⟨6842536, 5, [3071598476155938719, 4702172963904797159, 10671961228980149881, 16604631496112701566, 17985010212940029824], [(0, 0, 1), (1, 3, 4), (0, 1, 6), (1, 0, 7), (0, 2, 8), (1, 5, 9)], 10⟩,
  ⟨6842600, 3, [2378565417546800623, 5215346845265358451, 10851705915285648284, 16478657979312095263, 18110605639474480096], [(0, 0, 1), (1, 0, 1), (1, 2, 5), (0, 6, 7)], 8⟩,
  ⟨36186240, 7, [4627496291260170239, 10935730751781701439, 3298210281722583239, 18072629402024173816, 4555204107168677632], [(0, 2, 4), (1, 2, 4), (0, 1, 6), (1, 1, 6), (0, 3, 8), (1, 7, 9), (1, 5, 10), (0, 0, 11)], 12⟩,
  ⟨36186248, 5, [47383135771426815, 13786504764729835919, 7932468778192178803, 15449229551893098620, 17982641869054033792], [(0, 2, 4), (1, 2, 4), (1, 1, 5), (0, 3, 6), (1, 7, 8), (0, 0, 9)], 10⟩,
  ⟨36186280, 3, [94618108056043519, 8947474080349270119, 16034451922685903257, 12452077065753464350, 17525491734685945824], [(0, 3, 4), (1, 1, 5), (1, 2, 6), (0, 0, 7)], 8⟩,
  ⟨36186792, 2, [40541918588829695, 13694274469479763483, 7954749221690994789, 15512478520223138182, 17995972863424725496], [(1, 2, 3), (1, 1, 5), (0, 0, 6)], 7⟩,
  ⟨36192256, 6, [14757300750144770040, 6160273567268204607, 12382314323069104583, 4515819629599522311, 3689448307873812472], [(0, 1, 2), (1, 1, 2), (0, 0, 4), (0, 3, 5), (1, 3, 6), (1, 7, 8), (0, 9, 10)], 11⟩,
  ⟨36192384, 6, [7257791334848266183, 12381311668325958143, 6729932750779827775, 17777651875713529912, 11191222427198177216], [(0, 1, 2), (1, 1, 2), (0, 0, 4), (0, 0, 6), (1, 5, 7), (1, 3, 8), (0, 9, 10)], 11⟩,
  ⟨36194432, 8, [10444035672560107327, 3389809110501263359, 17709729087814998215, 15766786394202988792, 8013968624160112384], [], 0⟩,
  ⟨36194440, 6, [9703241267713671055, 8742332652422939135, 12544154797559090803, 15449229550148268156, 8759269831796604800], [(0, 2, 3), (1, 2, 3), (0, 0, 4), (1, 0, 5), (0, 6, 7), (0, 1, 8), (1, 9, 10)], 11⟩,
  ⟨36202624, 8, [56389948358524671, 13480130398074900287, 7864747052481982919, 15437988437096841720, 18430889120210419200], [], 0⟩,
  ⟨36202632, 7, [189341630848302975, 15945841701656691599, 7518078787865353459, 12798773208949874940, 18313706468506894080], [(1, 0, 1), (0, 3, 5), (0, 2, 6), (1, 2, 6), (0, 4, 8), (1, 1, 9), (0, 0, 10), (1, 7, 11)], 12⟩,
  ⟨36202664, 6, [382835150749695903, 12728229615458009575, 15712430391829563001, 7151197644382943358, 18214588242966101888], [(0, 1, 2), (0, 3, 4), (0, 3, 5), (1, 1, 6), (1, 0, 7), (1, 2, 8), (0, 9, 10)], 11⟩,
  ⟨36203176, 5, [162170546748915655, 15572269504864628987, 7612440361832858429, 13055662873849039934, 18363057773039587264], [(0, 1, 2), (1, 1, 2), (1, 0, 5), (0, 0, 6), (1, 3, 8), (0, 7, 9)], 10⟩,
  ⟨36317864, 0, [], [], 0⟩,
  ⟨36323328, 3, [7370016171715691000, 12379469702844677663, 6815453001436659303, 17681815513061162887, 11076727876223992312], [(0, 1, 2), (0, 0, 4), (0, 3, 5), (1, 6, 7)], 8⟩,
  ⟨36323456, 4, [2620590599346487239, 6677379045610090751, 16821335136187052863, 13122851803575716920, 15826153220952428480], [(0, 1, 2), (1, 0, 3), (0, 0, 4), (0, 5, 6), (1, 7, 8)], 9⟩,
  ⟨36325504, 6, [9454275096489623359, 7263606279820264447, 12210046692693298375, 15184854469842776312, 8990216202416832256], [(0, 1, 2), (0, 1, 3), (0, 2, 6), (1, 5, 6), (1, 4, 8), (0, 0, 9), (1, 7, 10)], 11⟩,
  ⟨36325512, 4, [347996555413684111, 14639408787756937471, 5894881315769205619, 12030043056440020092, 18087487999410704256], [(0, 2, 3), (0, 0, 4), (1, 0, 5), (0, 1, 7), (1, 6, 8)], 9⟩,
  ⟨36333696, 7, [435769838540947199, 14471621608222066495, 6008533928581437895, 11942245145966764536, 17997461636629429760], [(0, 1, 3), (1, 1, 3), (0, 2, 6), (1, 4, 7), (0, 5, 7), (1, 5, 8), (0, 0, 10), (1, 9, 11)], 12⟩,
  ⟨36333704, 5, [595647462017335167, 10640248395370455439, 11904886090287974131, 5682162207112763644, 17799304352436068096], [(1, 0, 1), (1, 1, 4), (0, 2, 5), (0, 0, 6), (0, 3, 7), (1, 8, 9)], 10⟩,
  ⟨36333736, 5, [23646144193626015, 14637183560960284903, 6163995436803350905, 12033343730272110206, 18375765654495299456], [(0, 1, 2), (1, 1, 2), (0, 3, 5), (1, 4, 6), (1, 0, 7), (0, 8, 9)], 10⟩,
  ⟨36334248, 2, [4265607111, 13316421010758116987, 7742315225748224189, 15401115790575124798, 18430899840537067968], [(0, 1, 3), (0, 2, 5), (1, 0, 6)], 7⟩,
  ⟨37775488, 7, [14756519562179506431, 6148125069721964351, 12296247303705825223, 3692477464623084024, 18430959489009090048], [(0, 1, 2), (1, 1, 2), (0, 0, 3), (1, 0, 3), (1, 5, 7), (0, 6, 8), (1, 4, 10), (0, 9, 11)], 12⟩,
  ⟨37775552, 5, [7361604383878913151, 12268616369204093855, 6175845088199828451, 11015264657045593340, 18376897601313185536], [(0, 0, 3), (1, 2, 4), (1, 2, 5), (0, 5, 6), (0, 1, 7), (1, 8, 9)], 10⟩,
  ⟨37776064, 2, [3535864568025179711, 5918496054432135631, 11951499197913266675, 14874831468253644412, 17908413834901587840], [(0, 1, 2), (0, 0, 3), (1, 5, 6)], 7⟩,
  ⟨38297600, 6, [11221229484781597127, 12516848447287201784, 6544656242654563903, 16530093230440575039, 8525082651701821376], [(0, 1, 2), (1, 1, 3), (0, 2, 3), (1, 0, 5), (1, 4, 7), (0, 6, 8), (0, 9, 10)], 11⟩,
  ⟨38297728, 7, [3306102938310797119, 6148695272795774919, 12288942872759081215, 15514584812922757368, 18066002992451059456], [(1, 1, 3), (1, 2, 4), (1, 3, 4), (0, 5, 6), (0, 2, 7), (0, 0, 8), (0, 1, 9), (1, 10, 11)], 12⟩,
  ⟨38297792, 4, [7933602634559894431, 12296171281613967331, 6148267082287402111, 13431616968625893500, 15388570132553416576], [(0, 0, 3), (0, 0, 4), (1, 1, 5), (1, 2, 6), (0, 7, 8)], 9⟩,
  ⟨38299776, 8, [2993000784449228543, 5931833543556808511, 12476433073056854471, 15437988434949358072, 18430889120210419200], [], 0⟩,
  ⟨38299784, 7, [5377756682550502271, 10757426649954492303, 7518078787865353459, 12798773208949874940, 18313706468506894080], [(0, 1, 2), (1, 2, 4), (0, 3, 6), (1, 1, 7), (1, 4, 7), (0, 0, 8), (0, 5, 9), (1, 10, 11)], 12⟩,
  ⟨38299840, 6, [5217881068902770559, 10557156151757348767, 7878221137318877411, 12798773672806342908, 18313709767041777408], [(0, 0, 3), (0, 0, 4), (1, 2, 6), (0, 1, 7), (1, 1, 7), (0, 5, 9), (1, 8, 10)], 11⟩,
  ⟨38299848, 5, [10399331177238854079, 2711733520249374663, 15712430357469824633, 7151197747462158462, 18214588242966101888], [(1, 0, 2), (1, 2, 4), (0, 0, 6), (0, 3, 7), (1, 1, 8), (0, 5, 9)], 10⟩,
  ⟨38300352, 4, [5913738234298872767, 9557560682673262543, 5430365002286287987, 12424904057272873084, 17403807816740781952], [(0, 1, 2), (0, 1, 4), (1, 3, 6), (0, 0, 7), (1, 5, 8)], 9⟩,
  ⟨38300360, 3, [2882853814726016207, 4808157282002727923, 11909155884156371773, 15451296421017750590, 17984755401119240128], [(1, 0, 2), (0, 0, 3), (1, 1, 6), (0, 5, 7)], 8⟩,
  ⟨40396800, 7, [6021676760160526143, 8584746843784292295, 15802348690321717496, 12398058712375214335, 12463313949580918528], [(0, 1, 2), (0, 3, 4), (1, 3, 4), (1, 0, 5), (1, 1, 6), (1, 2, 9), (0, 8, 10), (0, 7, 11)], 12⟩,
  ⟨40396928, 8, [164546704829300479, 6094015906150764351, 12187991590781612487, 18176388114732253688, 18430748382638243328], [], 0⟩,
  ⟨40396936, 7, [756971105080041343, 13054284450273895311, 4707727067947220211, 16581902449734762748, 17935192992514113280], [(1, 0, 1), (0, 3, 4), (1, 3, 4), (1, 1, 6), (0, 2, 7), (0, 0, 8), (0, 5, 9), (1, 10, 11)], 12⟩,
  ⟨40396968, 7, [1540269049733703583, 4792843090808969703, 12113992719007555193, 14757838989007151230, 17525291207229472640], [(0, 1, 2), (0, 3, 4), (1, 3, 4), (1, 2, 6), (0, 5, 7), (1, 1, 8), (1, 0, 9), (0, 10, 11)], 12⟩,
  ⟨40396992, 7, [119709532496519039, 12250676737541875615, 6148566202592344291, 16581902913591230716, 17935222679328063232], [(0, 1, 2), (0, 3, 4), (1, 3, 4), (1, 2, 6), (0, 0, 7), (1, 1, 8), (1, 5, 9), (0, 10, 11)], 12⟩,
  ⟨40397000, 7, [99543851494469567, 6233563822282215879, 12113990485624561273, 14757839092086366334, 17525297804299239296], [(0, 0, 3), (1, 2, 3), (1, 1, 5), (0, 4, 6), (0, 2, 7), (1, 1, 8), (0, 0, 10), (1, 9, 11)], 12⟩,
  ⟨40397032, 5, [163374942550195695, 5810068287160951411, 12473283256107582364, 14497074142732033055, 17785590002303901664], [(0, 1, 2), (1, 1, 2), (0, 3, 4), (1, 0, 5), (1, 6, 7), (0, 8, 9)], 10⟩,
  ⟨40397312, 5, [11117599148202782607, 13300135426081887219, 15664958062357912700, 7315605470864466047, 7367443690320068480], [(0, 1, 2), (1, 1, 2), (1, 0, 5), (0, 4, 6), (1, 3, 8), (0, 7, 9)], 10⟩,
  ⟨40397440, 7, [657889671298670463, 11694482217410111391, 5013694847290980583, 17734753465850118392, 17935257863700152064], [(0, 1, 2), (1, 1, 2), (0, 4, 6), (1, 3, 7), (0, 0, 8), (1, 0, 8), (0, 5, 10), (1, 9, 11)], 12⟩,
  ⟨40397448, 6, [1225443682032283551, 5103160460836508135, 9830683143038574203, 17045632373394202748, 17525315396485283712], [(1, 1, 3), (1, 3, 4), (0, 2, 6), (0, 1, 7), (1, 5, 7), (0, 0, 9), (1, 8, 10)], 11⟩,
  ⟨40397480, 6, [657544514855498695, 11552802438993562875, 5083655977640431421, 17624591085118894142, 18117484048925867968], [(1, 2, 3), (1, 3, 4), (0, 0, 5), (0, 2, 6), (1, 0, 8), (0, 1, 9), (1, 7, 10)], 11⟩,
  ⟨40397504, 5, [5211128315965304767, 1334071323930563535, 3273004438213401715, 12794234410988691580, 14282738508185501568], [(0, 1, 2), (1, 1, 2), (0, 4, 6), (1, 3, 7), (0, 0, 8), (1, 5, 9)], 10⟩,
  ⟨40397512, 5, [2315363978772445135, 10003067147782899955, 1517085448832061245, 15678754590378373182, 16604277870516780992], [(0, 1, 2), (0, 2, 4), (1, 0, 5), (1, 1, 6), (1, 3, 8), (0, 7, 9)], 10⟩,
  ⟨40397544, 4, [585488088989941491, 11607404779187034429, 5100925306704650702, 17620311618359625231, 18121103847362922480], [(0, 1, 2), (1, 2, 3), (1, 0, 5), (1, 1, 6), (0, 7, 8)], 9⟩,
  ⟨40528384, 3, [1379406082055075727, 2832106327186704883, 6607500129347440252, 10143039202231840895, 17013285479838916480], [(0, 1, 2), (1, 3, 4), (1, 0, 5), (0, 6, 7)], 8⟩,
  ⟨40528512, 5, [1190152256604335999, 2678889287339545503, 6544324982900137191, 10312012037514584312, 17033645136655171328], [(1, 3, 4), (0, 0, 5), (1, 0, 5), (0, 2, 7), (0, 1, 8), (1, 6, 9)], 10⟩,
  ⟨40528520, 5, [1232595281507231, 10799927565758311655, 3043983901452799867, 14937191279808467068, 18200060397708648320], [(0, 0, 1), (0, 1, 2), (1, 3, 4), (1, 0, 6), (0, 7, 8), (1, 5, 9)], 10⟩,
  ⟨40528552, 3, [1023408327, 5844954729617627003, 12025232975993120701, 18134808458850191422, 18399331762158440384], [(1, 3, 4), (0, 2, 5), (0, 1, 6), (1, 0, 7)], 8⟩,
  ⟨40528576, 3, [9521843915465414591, 2973899459814566351, 15472686283280232051, 8704209483255763068, 7139222459786731392], [(0, 1, 2), (1, 3, 4), (0, 0, 6), (1, 5, 7)], 8⟩,
  ⟨40528584, 4, [1249620300650959, 3078494371930781299, 6144728127917664189, 11415367463693699134, 17983875245819563968], [(0, 1, 2), (1, 1, 3), (1, 0, 5), (1, 4, 6), (0, 7, 8)], 9⟩,
  ⟨40528616, 1, [1016065843, 5847561645923276509, 12022650210296338670, 18128671916951724303, 18405021940990476784], [(0, 1, 2), (1, 0, 5)], 6⟩,
  ⟨106981504, 7, [6091758803509759743, 6130297590605099327, 12133853837429456839, 12267172822437970424, 18430607645149888000], [(0, 0, 1), (1, 0, 1), (0, 2, 3), (1, 2, 3), (1, 4, 5), (0, 8, 9), (1, 7, 10), (0, 6, 11)], 12⟩,
  ⟨106981536, 7, [12259679090996896639, 11622537845152586911, 6130550018980913123, 5088188486649700604, 17935122623769935616], [(0, 0, 1), (1, 3, 4), (1, 4, 5), (0, 1, 6), (0, 3, 7), (1, 0, 8), (1, 2, 9), (0, 10, 11)], 12⟩,
  ⟨106981600, 5, [4702770211349510591, 6058399555353527887, 12289203121402382321, 10154606144824047742, 17525256022857383808], [(0, 0, 1), (1, 0, 1), (1, 4, 5), (0, 3, 7), (1, 2, 8), (0, 6, 9)], 10⟩,
  ⟨106982080, 6, [5207165676057736127, 1338629349384506447, 3263995589688135667, 12802713844665184380, 14282391062511124352], [(1, 3, 4), (0, 0, 5), (1, 1, 6), (1, 4, 6), (0, 3, 8), (1, 2, 9), (0, 7, 10)], 11⟩,
  ⟨106982112, 4, [11539282466463763663, 9981086282543641399, 1536856293551490041, 6457062615881235518, 16603979902865653696], [(1, 2, 3), (1, 2, 4), (0, 1, 6), (1, 0, 7), (0, 5, 8)], 9⟩,
  ⟨106983136, 2, [4756901900439632695, 5783690938784859339, 9922574212088002813, 12478368514564884238, 17788277277441132528], [(1, 0, 1), (1, 2, 3), (0, 5, 6)], 7⟩,
  ⟨107505792, 8, [164546706708217599, 329408380969045823, 17376138359432049095, 17888157740996461048, 18430185432617844224], [], 0⟩,
  ⟨107505800, 7, [2918980400607321983, 6136473947656102799, 9535867344001973491, 11105243828462665980, 16421420565667118848], [(0, 3, 4), (1, 3, 4), (1, 2, 5), (0, 6, 7), (0, 1, 8), (1, 1, 8), (1, 0, 9), (0, 10, 11)], 12⟩,
  ⟨107505824, 7, [2918978167224328063, 372432726864242591, 15299907448102336739, 11105243880002273532, 16421423864202002176], [(0, 3, 4), (1, 3, 4), (1, 2, 5), (0, 1, 6), (0, 0, 8), (1, 0, 8), (1, 7, 9), (0, 10, 11)], 12⟩,
  ⟨107505832, 7, [6133940672860219295, 739603423155558887, 11537954178967936633, 3714590487020888190, 14768525285337923456], [(0, 3, 4), (1, 3, 4), (1, 2, 5), (0, 0, 7), (0, 6, 7), (1, 1, 8), (1, 0, 9), (0, 10, 11)], 12⟩,
  ⟨107505888, 7, [370180925098913727, 5783627751090721743, 12257681223607852145, 3714590615869907070, 14768533531675131776], [(0, 0, 1), (1, 0, 1), (0, 3, 4), (1, 3, 4), (1, 2, 7), (0, 5, 8), (1, 9, 10), (0, 6, 11)], 12⟩,
  ⟨107505896, 5, [649869255818796527, 4801156417161355891, 12977686414322795420, 2652607119532637215, 15812731890545213408], [(0, 0, 1), (1, 0, 1), (0, 3, 4), (1, 2, 7), (0, 6, 8), (1, 5, 9)], 10⟩,
  ⟨107506336, 7, [4900802076948787103, 1250754601858667503, 3108636520953486451, 12865869723720409212, 14768551123861176192], [(0, 2, 3), (1, 2, 3), (0, 0, 6), (1, 0, 6), (0, 4, 8), (1, 5, 9), (0, 1, 10), (1, 7, 11)], 12⟩,
  ⟨107506344, 7, [2630121151103742919, 95644985377475835, 11100676186753011517, 15160910984663953470, 17130632778433986496], [(0, 2, 3), (1, 2, 3), (1, 0, 5), (0, 0, 6), (0, 4, 6), (1, 7, 9), (0, 1, 10), (1, 8, 11)], 12⟩,
  ⟨107506368, 7, [2383289962038980543, 5351282191947633615, 13054822829252222067, 14307021672930009212, 1798197391173681024], [(1, 1, 2), (0, 3, 4), (0, 4, 5), (1, 2, 6), (1, 3, 7), (0, 1, 8), (0, 0, 9), (1, 10, 11)], 12⟩,
  ⟨107506376, 7, [9260407187153795023, 3121074334206642419, 6057206452660801341, 7378127895525748798, 11077798177782923200], [(1, 0, 2), (0, 1, 4), (0, 2, 4), (0, 1, 5), (1, 0, 6), (1, 3, 7), (0, 9, 10), (1, 8, 11)], 12⟩,
  ⟨107506400, 6, [9260406628808046543, 3031988350156884471, 6146292161832652345, 7378127904115683390, 11077799002416644032], [(1, 2, 3), (1, 2, 4), (0, 1, 6), (0, 5, 7), (1, 5, 7), (1, 0, 8), (0, 9, 10)], 11⟩,
  ⟨107506408, 6, [2350881550019028723, 307855720500214077, 11171812789504098766, 15138828225625660943, 17148044850727755760], [(1, 2, 3), (1, 2, 4), (0, 1, 5), (1, 1, 5), (0, 6, 7), (1, 0, 9), (0, 8, 10)], 11⟩,
  ⟨107507424, 5, [586493465670807031, 4684784110766035579, 2795680988551504781, 13012104443986385934, 15815551038353055728], [(1, 2, 3), (0, 0, 4), (0, 0, 5), (1, 5, 6), (0, 1, 8), (1, 7, 9)], 10⟩,
  ⟨107507432, 4, [144137815144750525, 621499259954308686, 16235450422503618675, 17588783069854548867, 18444800123194573820], [(0, 0, 1), (1, 0, 1), (1, 2, 3), (1, 5, 7), (0, 6, 8)], 9⟩,
  ⟨107637408, 7, [1548687625393055, 2485324740688375279, 6179517521794338419, 11424066928544280700, 17956514723599253376], [(0, 2, 3), (1, 2, 3), (1, 4, 5), (0, 1, 6), (1, 4, 6), (0, 7, 8), (1, 0, 10), (0, 9, 11)], 12⟩,
  ⟨107637416, 5, [3153578183, 17402362519385979, 17132473280981272509, 17821649957280233534, 18351656937911500736], [(0, 2, 4), (1, 2, 4), (1, 3, 5), (0, 1, 6), (0, 7, 8), (1, 0, 9)], 10⟩,
  ⟨107637440, 5, [596026112761862079, 1343666764054587855, 12491303330562870899, 17404847306069209212, 14281579622930087808], [(0, 3, 4), (1, 3, 4), (1, 2, 5), (0, 0, 6), (0, 1, 7), (1, 8, 9)], 10⟩,
  ⟨107637448, 6, [1619056041347535, 5005771129822443123, 12288007455723653053, 4382627210151540798, 17521869255384776640], [(0, 3, 4), (1, 3, 4), (1, 2, 5), (1, 1, 6), (0, 1, 7), (0, 0, 8), (1, 9, 10)], 11⟩,
  ⟨107637472, 6, [1618772573505999, 4993879383283906295, 12299899202262189881, 4382627218741475390, 17521869530262683584], [(1, 2, 3), (1, 2, 4), (1, 3, 6), (0, 5, 6), (0, 0, 7), (0, 1, 8), (1, 9, 10)], 11⟩,
  ⟨107637480, 3, [3139416371, 22190709900336861, 17127506774077038830, 17808916345614601999, 18364287234137526256], [(0, 3, 4), (1, 2, 5), (0, 1, 6), (1, 0, 7)], 8⟩,
  ⟨107637984, 4, [9517733631300622815, 1226635802814555879, 5395881008399828793, 17057973186677389374, 8307513487681929152], [(1, 2, 3), (1, 2, 4), (0, 1, 5), (0, 0, 6), (1, 7, 8)], 9⟩,
  ⟨107637992, 5, [1883480333955895, 1317307632914848985, 12227625573063942382, 14778556744334413583, 18368228983188885488], [(1, 0, 3), (1, 2, 4), (1, 2, 5), (0, 0, 6), (0, 1, 7), (1, 8, 9)], 10⟩,
  ⟨107638496, 4, [1636158690734711, 2604721825278676411, 5970120866610704845, 11210068654035275278, 18260425097632550896], [(1, 2, 3), (0, 1, 5), (1, 4, 5), (1, 0, 6), (0, 7, 8)], 9⟩,
  ⟨107638504, 2, [2921836109, 20550509351818166, 18092925817189997627, 18277565807483740611, 18444927665434591740], [(1, 2, 3), (0, 1, 5), (1, 0, 6)], 7⟩,
  ⟨107900640, 3, [1884647321726647, 1884646042014043, 16967606730720091757, 17719770678642729358, 18415581581977977328], [(1, 0, 1), (1, 2, 3), (1, 4, 6), (0, 5, 7)], 8⟩,
  ⟨107900648, 0, [], [(1, 0, 1)], 5⟩,
  ⟨375941248, 8, [4776232725672214271, 9552780419702869823, 1235237297083675079, 16735236234779001336, 4594001474476310016], [], 0⟩,
  ⟨375941256, 8, [11566454637058121599, 5848243571303195535, 1465416809807756531, 7645916362742415612, 10367456766775787264], [], 0⟩,
  ⟨375941288, 8, [6061883078771894175, 2902175669978569191, 9304168763037130361, 14882673138019721342, 3742587497678503808], [], 0⟩,
  ⟨375941352, 7, [2595635402660748783, 730183827560768115, 15030835263018320796, 10614971260748725279, 7921862393463865312], [(0, 3, 4), (0, 0, 5), (1, 0, 5), (1, 1, 6), (0, 2, 8), (1, 2, 8), (0, 7, 10), (1, 9, 11)], 12⟩,
  ⟨375941800, 8, [10520427700391719879, 366846123378822395, 7515247931982253885, 5306612786719420478, 13184353604963205056], [], 0⟩,
  ⟨375941824, 7, [9517836195113234367, 2902168421148562383, 15359821415146265715, 1912271071915925628, 7201391044161830784], [(0, 1, 2), (1, 1, 2), (0, 0, 3), (1, 0, 3), (0, 6, 8), (0, 4, 9), (1, 7, 10), (1, 5, 11)], 12⟩,
  ⟨375941832, 8, [146106702251767759, 12470547162225920243, 5786990476540940093, 11070094425952940094, 7419749380463853504], [], 0⟩,
  ⟨375941864, 7, [9403518567917733619, 1227047439897024829, 7793655670777946574, 5212894646102015503, 13256371822732525552], [(0, 0, 3), (0, 3, 4), (1, 1, 5), (1, 0, 6), (0, 2, 8), (1, 2, 8), (0, 7, 10), (1, 9, 11)], 12⟩,
  ⟨375942880, 7, [2343988037312220663, 290361588552897147, 11189299978636485517, 15163663981391281166, 7906174561529921520], [(1, 0, 1), (1, 0, 2), (1, 1, 3), (1, 2, 3), (0, 6, 7), (0, 5, 8), (0, 4, 9), (1, 10, 11)], 12⟩,
  ⟨375942888, 7, [9835879816598303165, 2467975107924939342, 364769732184403059, 5780340449817759619, 18444523043045249020], [(1, 2, 3), (0, 2, 4), (0, 0, 5), (1, 0, 5), (0, 3, 6), (0, 1, 8), (1, 9, 10), (1, 7, 11)], 12⟩,
  ⟨375946984, 6, [1009514660992623, 5783792433097452179, 2416252703667571996, 10245689430605525472, 18446744069418254847], [(0, 1, 2), (0, 0, 3), (1, 0, 3), (1, 2, 6), (1, 1, 8), (0, 7, 9), (1, 5, 10)], 11⟩,
  ⟨376072872, 7, [4291266759, 4670113360892180347, 10885699124426000317, 17105366508235290686, 4232309152799293376], [(0, 1, 4), (1, 1, 4), (0, 2, 6), (0, 3, 7), (1, 3, 7), (0, 5, 9), (1, 0, 10), (1, 8, 11)], 12⟩,
  ⟨376072896, 7, [2379873779410409407, 5343285443867273679, 13067341868656332403, 14305948549583138940, 1797038505918267264], [(0, 3, 4), (1, 3, 4), (0, 2, 5), (1, 2, 5), (0, 0, 6), (1, 1, 7), (0, 8, 10), (1, 9, 11)], 12⟩,
  ⟨376072904, 8, [2111637595523535, 10792896650654889587, 3033110221132220349, 8313777104512251966, 14751592533527920576], [], 0⟩,
  ⟨376072936, 5, [4234633523, 9306590042269200093, 6253336776964624622, 7824435969672158991, 13509125357501554672], [(0, 1, 2), (1, 1, 2), (0, 3, 4), (0, 6, 7), (1, 5, 8), (1, 0, 9)], 10⟩,
  ⟨376073440, 7, [1173056100866759135, 4902065682080540391, 3139085013005485881, 12891650952099690558, 14787630399370330048], [(0, 1, 3), (0, 0, 4), (0, 3, 4), (1, 2, 6), (1, 1, 7), (1, 5, 8), (1, 0, 9), (0, 10, 11)], 12⟩,
  ⟨376073448, 7, [2076994122965815, 2963373296976243929, 5100485646470664430, 10689288282901651215, 18138263926949421040], [(1, 0, 1), (1, 1, 2), (1, 1, 4), (0, 2, 5), (0, 3, 6), (1, 0, 9), (0, 7, 10), (1, 8, 11)], 12⟩,
  ⟨376073952, 6, [2181515999265399, 5802822918937415099, 10047584971183944141, 3339447763578076686, 17701450977720942576], [(1, 0, 1), (0, 2, 3), (1, 2, 3), (1, 0, 6), (0, 5, 7), (0, 4, 8), (1, 9, 10)], 11⟩,
  ⟨376073960, 5, [4237776973, 5845963227135388086, 2618550898719864379, 9984184896296110019, 18444789125057415164], [(0, 1, 2), (0, 2, 4), (1, 1, 6), (0, 3, 7), (1, 0, 8), (1, 5, 9)], 10⟩,
  ⟨376077504, 5, [2634540631653486079, 650438527967089263, 4796651992898167699, 12999653557139258396, 15812203437769244640], [(0, 2, 3), (1, 2, 3), (0, 0, 4), (0, 1, 6), (1, 7, 8), (1, 5, 9)], 10⟩,
  ⟨376077512, 6, [5199372989541525119, 9421539835160357267, 1227074103053472237, 7798130133341937166, 13247371086323654640], [(1, 0, 2), (0, 0, 4), (1, 1, 6), (1, 2, 7), (0, 5, 7), (0, 3, 8), (1, 9, 10)], 11⟩,
  ⟨376077544, 6, [2208111275481295, 5228715540412263221, 10547434900476048442, 2670593635234138051, 18444535963243317244], [(0, 1, 2), (1, 1, 2), (1, 0, 3), (0, 0, 4), (1, 6, 8), (0, 7, 9), (1, 5, 10)], 11⟩,
  ⟨376078056, 4, [3481520915, 1641733904766317, 5949856034789959310, 12495246306843769072, 18446744072661516543], [(0, 2, 3), (1, 2, 3), (0, 1, 6), (1, 0, 7), (1, 5, 8)], 9⟩,
  ⟨376336096, 6, [2199108295766199, 2199108940284251, 15382086775807180397, 7768757237572538254, 13738245920024563696], [(1, 2, 3), (0, 2, 4), (1, 4, 5), (0, 3, 6), (1, 1, 8), (1, 0, 9), (0, 7, 10)], 11⟩,
  ⟨376336104, 3, [2662312469, 3881292842, 3035424840931117007, 15412900618102184435, 18445162686103839228], [(0, 3, 4), (0, 2, 5), (1, 0, 6), (1, 1, 7)], 8⟩,
  ⟨376339112, 3, [3296114835, 5230782739146673007, 10459571057943270525, 7987173014817630094, 13215961335437559792], [(0, 2, 3), (0, 1, 4), (1, 5, 6), (1, 0, 7)], 8⟩,
  ⟨376339136, 6, [2348557764164486623, 371204389789260399, 7552857160526947251, 10891986657448934460, 15728882175490015168], [(0, 2, 3), (1, 2, 4), (1, 3, 4), (0, 1, 6), (0, 0, 7), (1, 8, 9), (1, 5, 10)], 11⟩,
  ⟨376339144, 5, [1671350432125111, 9320763525020136267, 3037102309347732605, 15409641762465042318, 9124309202301816816], [(1, 0, 1), (1, 0, 2), (1, 1, 3), (0, 4, 5), (0, 6, 7), (1, 8, 9)], 10⟩,
  ⟨376339176, 4, [1016550933, 2174987797367403, 6136229864479075726, 12310514213204406771, 18444569085150020092], [(0, 2, 3), (1, 2, 4), (1, 0, 5), (0, 1, 6), (1, 7, 8)], 9⟩,
  ⟨376340192, 5, [2174866104161839, 2174866718271575, 12288147006803562393, 6156422206478250466, 18444569205476000252], [(1, 0, 1), (1, 2, 4), (1, 2, 5), (0, 5, 6), (1, 3, 8), (0, 7, 9)], 10⟩,
  ⟨376340200, 2, [1800857925, 3047649930, 1731560199506470131, 16715183873659094844, 18446744069937961023], [(0, 2, 3), (1, 1, 5), (1, 0, 6)], 7⟩,
  ⟨377388712, 3, [3334967753, 3460992980609050199, 3460992981990721703, 14985751091172970298, 14985751091381432380], [(1, 1, 2), (1, 3, 4), (0, 5, 6), (1, 0, 7)], 8⟩,
  ⟨377388776, 1, [2991437385, 3566656146, 1764191524, 18446744071326666303, 18446744071800648135], [(1, 0, 1), (1, 2, 5)], 6⟩,
  ⟨394165992, 0, [], [(2, 0, 0)], 5⟩]

noncomputable def tree523 : Tr :=
  (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf 0 18056 .lf) 37748736 1837265 .lf) 37765120 2887892 (.nd .lf 38297600 14435976 .lf)) 39864320 14432392 (.nd (.nd (.nd .lf 69206016 1836817 .lf) 69222400 2889236 .lf) 69754880 14435528 (.nd .lf 71311360 2896404 .lf))) 73410560 14428360 (.nd (.nd (.nd (.nd .lf 102776832 4984995 .lf) 102776960 14431496 .lf) 104865792 4981411 (.nd .lf 104865920 14427912 .lf)) 106954752 3934417 (.nd (.nd (.nd .lf 106971136 5768284 .lf) 106979328 6824483 .lf) 107503616 16778339 (.nd .lf 268435456 270883 .lf)))) 268959744 1836705 (.nd (.nd (.nd (.nd (.nd .lf 268976128 2889348 .lf) 271075328 14435416 .lf) 272631808 2896516 (.nd .lf 273164288 14428248 .lf)) 302530560 4985107 (.nd (.nd (.nd .lf 302530688 14434968 .lf) 306184192 2098275 .lf) 306186240 4981523 (.nd .lf 306186368 14424216 .lf))) 306200576 3149980 (.nd (.nd (.nd (.nd .lf 306708480 3934361 .lf) 306724864 5768396 .lf) 306733056 14681187 (.nd .lf 308299776 14688355 .lf)) 308824064 16778507 (.nd (.nd .lf 335544320 528596 .lf) 335544448 2896964 (.nd .lf 336076800 4985114 .lf))))) 336076928 14426904 (.nd (.nd (.nd (.nd (.nd (.nd .lf 337641472 2097827 .lf) 337643520 4981530 .lf) 337643648 14423320 (.nd .lf 337657856 3150876 .lf)) 338165760 3933465 (.nd (.nd (.nd .lf 338182144 5768844 .lf) 338190336 14680739 .lf) 339738624 788108 (.nd .lf 339746816 3154460 .lf))) 339755008 1061956 (.nd (.nd (.nd (.nd .lf 340271104 9438307 .lf) 340287488 13644868 .lf) 340553728 14169156 (.nd .lf 341837824 9438475 .lf)) 341846016 14684323 (.nd (.nd (.nd .lf 341854208 13641284 .lf) 342370304 16778521 .lf) 342386688 22295620 (.nd .lf 342652928 23082052 .lf)))) 342903808 14165572 (.nd (.nd (.nd (.nd (.nd .lf 343436288 23078468 .lf) 343702528 23606340 .lf) 369098752 1315098 (.nd .lf 369098880 9191633 .lf)) 371212288 5247139 (.nd (.nd (.nd .lf 371212416 14688803 .lf) 371736576 9700052 .lf) 371736704 16779403 (.nd .lf 373293056 2360020 .lf))) 373293184 9439371 (.nd (.nd (.nd (.nd .lf 373301248 5243555 .lf) 373301376 14685219 .lf) 373309440 3412180 (.nd .lf 373309568 13640388 .lf)) 373825536 9700066 (.nd (.nd .lf 373825664 16779417 .lf) 373841920 15208660 (.nd .lf 373842048 22295172 .lf)))))) 374108160 16257236 (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf 374108288 23081604 .lf) 375390208 4195427 .lf) 375392256 9700122 (.nd .lf 375392384 16779473 .lf)) 375406592 6030428 (.nd (.nd (.nd .lf 375408640 15205076 .lf) 375408768 22288004 .lf) 375414784 7086627 (.nd .lf 375914496 8128721 .lf))) 375930880 10225292 (.nd (.nd (.nd (.nd .lf 375939072 17040483 .lf) 375941120 23859482 .lf) 375941248 30688904 (.nd .lf 375943168 17826915 .lf)) 376061952 12584588 (.nd (.nd (.nd .lf 376184832 12584609 .lf) 376201216 18875484 .lf) 376205312 19661916 (.nd .lf 376207360 25956564 .lf)))) 376207488 31994948 (.nd (.nd (.nd (.nd (.nd .lf 376332288 20710499 .lf) 376336384 21496931 .lf) 376338432 28050083 (.nd .lf 376338560 33817699 .lf)) 376339136 37504648 (.nd (.nd (.nd .lf 376339616 37504200 .lf) 376440832 12059418 .lf) 376457216 15732892 (.nd .lf 376458240 16253652 .lf))) 376458368 23074436 (.nd (.nd (.nd (.nd .lf 376465408 17834083 .lf) 376965120 12584721 .lf) 376981504 18875596 (.nd .lf 376989696 24380067 .lf)) 376990720 25952980 (.nd (.nd .lf 376990848 31991364 .lf) 376993792 24907939 (.nd .lf 377112576 20710667 .lf))))) 377121792 28050195 (.nd (.nd (.nd (.nd (.nd (.nd .lf 377121920 33817867 .lf) 377122496 37501064 .lf) 377125888 29102243 (.nd .lf 377126016 34607267 .lf)) 377126024 37504088 (.nd (.nd (.nd .lf 377235456 20710681 .lf) 377251840 25428692 .lf) 377252352 28050202 (.nd .lf 377252480 33817881 .lf))) 377253536 37497032 (.nd (.nd (.nd (.nd .lf 377255936 26477212 .lf) 377256448 29098659 .lf) 377256576 34603683 (.nd .lf 377256584 37496920 .lf)) 377256960 27005140 (.nd (.nd (.nd .lf 377257088 32781380 .lf) 377382912 27525914 .lf) 377387008 28574371 (.nd .lf 377388032 29622996 .lf)))) 377388160 35128020 (.nd (.nd (.nd (.nd (.nd .lf 377388544 30150938 .lf) 377388672 36704538 .lf) 377388736 38277332 (.nd .lf 385875968 1577242 .lf)) 385876096 11550929 (.nd (.nd (.nd .lf 387989504 5509283 .lf) 387989632 14950947 .lf) 388513792 9962196 (.nd .lf 388513920 18613900 .lf))) 390070272 2622164 (.nd (.nd (.nd (.nd .lf 390070400 11798667 .lf) 390078464 5505699 .lf) 390078592 14947363 (.nd .lf 390086656 3674324 .lf)) 390086784 13902532 (.nd (.nd .lf 390086848 14164676 .lf) 390602752 9962210 (.nd .lf 390602880 18613921 .lf))))))) 390619136 15470804 (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf 390619264 22552780 .lf) 390619328 23077572 .lf) 390885376 16519380 (.nd .lf 390885504 23339212 .lf)) 390885568 23605892 (.nd (.nd (.nd .lf 392167424 4457123 .lf) 392167552 12060762 .lf) 392169472 9962266 (.nd .lf 392169600 18614033 .lf))) 392183808 6292124 (.nd (.nd (.nd (.nd .lf 392183936 15733788 .lf) 392185856 15467220 .lf) 392185984 22545612 (.nd .lf 392186048 23073988 .lf)) 392192000 7344291 (.nd (.nd (.nd .lf 392192128 17834531 .lf) 392691712 8389402 .lf) 392691840 12585169 (.nd .lf 392708096 10486484 .lf)))) 392708224 18876044 (.nd (.nd (.nd (.nd (.nd .lf 392716288 17302179 .lf) 392716416 24380515 .lf) 392718336 24121626 (.nd .lf 392718464 30937370 .lf)) 392718528 31990468 (.nd (.nd (.nd .lf 392720384 18088611 .lf) 392720512 24908835 .lf) 392839168 12845780 (.nd .lf 392839296 20711563 .lf))) 392849600 33818763 (.nd (.nd (.nd (.nd .lf 392850656 37500168 .lf) 392853696 34608163 .lf) 392853704 37503640 (.nd .lf 392962048 12845794 .lf)) 392962176 20711577 (.nd (.nd .lf 392978432 19137180 .lf) 392978560 25429588 (.nd .lf 392980640 33818777 .lf))))) 392981216 37496584 (.nd (.nd (.nd (.nd (.nd (.nd .lf 392982528 19923612 .lf) 392982656 26477660 .lf) 392984576 26218708 (.nd .lf 392984704 32248020 .lf)) 392984736 34604131 (.nd (.nd (.nd .lf 392984744 37495576 .lf) 392984768 32780932 .lf) 393109504 20972195 (.nd .lf 393109632 27527258 .lf))) 393113600 21758627 (.nd (.nd (.nd (.nd .lf 393113728 28574819 .lf) 393115648 28312227 .lf) 393115776 34079395 (.nd .lf 393115840 35128916 .lf)) 393116352 37753044 (.nd (.nd (.nd .lf 393116832 37753058 .lf) 393116896 38278676 .lf) 393216000 4719715 (.nd .lf 393218048 12321562 .lf)))) 393218176 20449489 (.nd (.nd (.nd (.nd (.nd .lf 393232384 6554716 .lf) 393234432 15995036 .lf) 393234560 22815260 (.nd .lf 393235456 16515796 .lf)) 393235584 23332044 (.nd (.nd (.nd .lf 393235648 23598724 .lf) 393240576 7603299 .lf) 393242624 18092195 (.nd .lf 393242752 24912419 .lf))) 393244672 7873059 (.nd (.nd (.nd (.nd .lf 393740288 8651875 .lf) 393742336 12845850 .lf) 393742464 20711633 (.nd .lf 393756672 10749020 .lf)) 393758720 19137236 (.nd (.nd .lf 393758848 25429644 .lf) 393764864 17564771 (.nd .lf 393766912 24642211 .lf)))))) 393767040 31196259 (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf 393767048 33818833 .lf) 393767616 34611747 .lf) 393767624 37492888 (.nd .lf 393767936 26215124 .lf)) 393768064 32244436 (.nd (.nd (.nd .lf 393768096 34611299 .lf) 393768104 37491992 .lf) 393768128 32773764 (.nd .lf 393768960 18351203 .lf))) 393771008 25170083 (.nd (.nd (.nd (.nd .lf 393771136 31466019 .lf) 393771144 35664992 .lf) 393887744 13108316 (.nd .lf 393889792 20972307 .lf)) 393889920 27527370 (.nd (.nd (.nd .lf 393899008 28312339 .lf) 393899136 34079507 .lf) 393899200 35128972 (.nd .lf 393899712 37749460 .lf)))) 393903104 29364387 (.nd (.nd (.nd (.nd (.nd .lf 393903232 34869411 .lf) 393903240 37753114 .lf) 393903296 36176988 (.nd .lf 393903304 38278788 .lf)) 394002432 8914572 (.nd (.nd (.nd .lf 394010624 13108323 .lf) 394012672 20972314 .lf) 394012800 27527377 (.nd .lf 394018816 11011724 .lf))) 394027008 19399772 (.nd (.nd (.nd (.nd .lf 394029056 25690836 .lf) 394029184 31721100 .lf) 394029568 28312346 (.nd .lf 394029696 34079514 .lf)) 394029760 35918036 (.nd (.nd .lf 394030240 35919380 .lf) 394030752 37749474 (.nd .lf 394030816 38285844 .lf))))) 394031104 20186204 (.nd (.nd (.nd (.nd (.nd (.nd .lf 394033152 26739356 .lf) 394033280 32506972 .lf) 394033288 35919492 (.nd .lf 394033664 29360803 .lf)) 394033792 34865827 (.nd (.nd (.nd .lf 394033800 37749530 .lf) 394033856 36184156 .lf) 394033864 38285956 (.nd .lf 394034176 27267284 .lf))) 394034304 33034452 (.nd (.nd (.nd (.nd .lf 394034336 36184604 .lf) 394034344 38286404 .lf) 394034368 33305668 (.nd .lf 394133504 11274449 .lf)) 394149888 13371020 (.nd (.nd .lf 394158080 21234787 .lf) 394160128 27788058 (.nd .lf 394160256 33556689 .lf)))) 394160832 37226705 (.nd (.nd (.nd (.nd (.nd .lf 394161312 37226257 .lf) 394161888 38799569 .lf) 394162176 22021219 (.nd .lf 394164224 28836515 .lf)) 394164352 34341987 (.nd (.nd (.nd .lf 394164360 37226145 .lf) 394164928 38012003 .lf) 394164936 38799513 (.nd .lf 394165248 29885140 .lf))) 394165376 35390164 (.nd (.nd (.nd (.nd .lf 394165408 38011555 .lf) 394165416 38798617 .lf) 394165440 36439692 (.nd .lf 394165760 30413082 .lf)) 394165888 36966682 (.nd (.nd .lf 394165952 38539476 .lf) 394165984 39068195 (.nd .lf 394165992 39339656 .lf))))))))

noncomputable def D523 : BD where
  n := 5
  e := 2
  top := 3
  smax := 8
  bc := [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 24, 25, 26, 28]
  bcl := [(3, 0), (5, 0), (6, 0), (7, 104), (9, 0), (10, 0), (11, 1544), (12, 0), (13, 4640), (14, 5184), (17, 0), (18, 0), (19, 393224), (20, 0), (21, 1179680), (22, 1310784), (24, 0), (25, 16908800), (26, 17040384), (28, 17829888)]
  cms := [36317864, 72109256, 275804384, 385908224, 394133504]
  cmF := [2863311530, 3435973836, 4042322160, 4278255360, 4294901760]
  sc := [(0, 572662306), (1, 202116108), (2, 15728880), (3, 65280), (0, 572662306), (1, 202116108), (2, 15728880), (0, 572662306), (1, 202116108), (0, 572662306)]
  tree := tree523
  canon := canon523

set_option maxRecDepth 100000 in
theorem band523 : bandP D523 := by
  unfold bandP
  decide +kernel

set_option maxRecDepth 100000 in
theorem bcl523 : bclOK D523 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem sc523 : scOK D523.n D523.sc = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem tree523ok : treeAll (nodeOK D523) D523.tree = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem cm523 : cmOK D523.n D523.cmF = true := by decide +kernel

def parts523 : List ℕ := [0, 128, 192, 160, 224, 136, 200, 168, 232]

set_option maxRecDepth 100000 in
theorem parts523eq : expand (D523.bcl.take 4) 0 = parts523 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cov523_0 : ((parts523.drop 0).take 7).all (genOK (goodT D523) (D523.bcl.drop 4)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cov523_1 : ((parts523.drop 7).take 2).all (genOK (goodT D523) (D523.bcl.drop 4)) = true := by
  decide +kernel

theorem cov523_end : (parts523.drop 9).all (genOK (goodT D523) (D523.bcl.drop 4)) = true := by decide +kernel

theorem cov523_1_up : (parts523.drop 7).all (genOK (goodT D523) (D523.bcl.drop 4)) = true :=
  all_chunk _ _ 7 2 cov523_1 cov523_end

theorem cov523_0_up : (parts523.drop 0).all (genOK (goodT D523) (D523.bcl.drop 4)) = true :=
  all_chunk _ _ 0 7 cov523_0 cov523_1_up

theorem cov523 : genOK (goodT D523) D523.bcl 0 = true :=
  cov_of_parts _ _ 4 _ parts523eq (all_of_drop _ _ cov523_0_up)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem can523_0 : ((D523.canon.drop 0).take 39).all (entOK D523) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem can523_1 : ((D523.canon.drop 39).take 26).all (entOK D523) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem can523_2 : ((D523.canon.drop 65).take 34).all (entOK D523) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem can523_3 : ((D523.canon.drop 99).take 22).all (entOK D523) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem can523_4 : ((D523.canon.drop 121).take 9).all (entOK D523) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem can523_5 : ((D523.canon.drop 130).take 21).all (entOK D523) = true := by
  decide +kernel

theorem can523_end : (D523.canon.drop 151).all (entOK D523) = true := by decide +kernel

theorem can523_5_up : (D523.canon.drop 130).all (entOK D523) = true :=
  all_chunk _ _ 130 21 can523_5 can523_end

theorem can523_4_up : (D523.canon.drop 121).all (entOK D523) = true :=
  all_chunk _ _ 121 9 can523_4 can523_5_up

theorem can523_3_up : (D523.canon.drop 99).all (entOK D523) = true :=
  all_chunk _ _ 99 22 can523_3 can523_4_up

theorem can523_2_up : (D523.canon.drop 65).all (entOK D523) = true :=
  all_chunk _ _ 65 34 can523_2 can523_3_up

theorem can523_1_up : (D523.canon.drop 39).all (entOK D523) = true :=
  all_chunk _ _ 39 26 can523_1 can523_2_up

theorem can523_0_up : (D523.canon.drop 0).all (entOK D523) = true :=
  all_chunk _ _ 0 39 can523_0 can523_1_up

theorem can523 : D523.canon.all (entOK D523) = true := all_of_drop _ _ can523_0_up

theorem main523 : ∀ (s : ℕ) (f : (Fin 5 → Bool) → Bool), s ≤ 8 →
    (∀ x y : Fin 5 → Bool, 2 ≤ wt x → wt y ≤ 3 → x ≤ y → f x = true → f y = true) →
    (∃ C : Circuit, FanInTwo C ∧ C.size ≤ s ∧
      ∀ x : Fin 5 → Bool, 2 ≤ wt x → wt x ≤ 3 → C.eval (List.ofFn x) = f x) →
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧
      ∀ x : Fin 5 → Bool, 2 ≤ wt x → wt x ≤ 3 → C.eval (List.ofFn x) = f x :=
  bandMain D523 band523 bcl523 sc523 cov523 tree523ok cm523 can523

def canon502 : List Ent := [
  ⟨0, 0, [], [], 200⟩,
  ⟨8, 0, [], [(0, 0, 1)], 5⟩,
  ⟨40, 1, [5766297773053837311, 2742976543684326387, 9334005072104229900, 766268070216859648, 956006668653559808], [(1, 1, 2), (0, 0, 5)], 6⟩,
  ⟨104, 3, [1154611752731115503, 166636016360813555, 9340619595284712476, 11831612354666168320, 5243433513910272000], [(0, 0, 2), (1, 0, 2), (1, 1, 5), (0, 6, 7)], 8⟩,
  ⟨552, 2, [9572442720698367, 651057680269461443, 15010806005514868748, 4798630621322420272, 11827145313800421376], [(1, 2, 3), (1, 1, 5), (0, 0, 6)], 7⟩,
  ⟨576, 2, [4686435649864579084, 1450865658825295859, 2901731316793362419, 9373716545855272972, 1117022449959960576], [(0, 1, 2), (0, 0, 3), (1, 5, 6)], 7⟩,
  ⟨584, 3, [329047073392977907, 2316544582177251279, 4706570058443757580, 748205709286973488, 10413577980759506944], [(0, 1, 2), (1, 1, 3), (1, 0, 5), (0, 6, 7)], 8⟩,
  ⟨616, 4, [288795688328986607, 2389165177598429075, 743261102409750556, 5987581059569557600, 9539316703096209408], [(0, 1, 2), (1, 1, 3), (1, 0, 5), (1, 2, 6), (0, 7, 8)], 9⟩,
  ⟨1632, 2, [9413091743356710835, 3036008085225181260, 309633516206776207, 6072156456460787824, 1767799193184763904], [(1, 0, 1), (1, 2, 3), (0, 5, 6)], 7⟩,
  ⟨1640, 4, [145243449200115567, 1161933733209163667, 5282889523041048604, 12182562723422347488, 3631156941939539968], [(1, 2, 3), (0, 1, 5), (1, 1, 5), (0, 0, 7), (1, 6, 8)], 9⟩,
  ⟨5736, 6, [74313952985382511, 297247000954523283, 11547388910011060508, 5189026657050239456, 7883687487153897472], [(0, 0, 1), (1, 0, 1), (1, 3, 5), (0, 6, 7), (1, 6, 7), (0, 2, 9), (1, 8, 10)], 11⟩,
  ⟨131624, 3, [369367187455, 5198576746739273475, 9316032315073343500, 1336535689060040752, 2657238679129424064], [(1, 1, 2), (1, 3, 5), (1, 4, 6), (0, 0, 7)], 8⟩,
  ⟨131626, 0, [], [], 0⟩,
  ⟨131648, 3, [158049938649899068, 10399526776442200003, 2352309478939959235, 362053822103150604, 5314344456939896880], [(0, 1, 2), (1, 3, 4), (0, 0, 6), (1, 5, 7)], 8⟩,
  ⟨131656, 4, [9300217254559371251, 154824461127237391, 1536063959999164428, 2909980805658329136, 5621733134090371264], [(0, 1, 2), (1, 1, 3), (1, 0, 5), (1, 4, 6), (0, 7, 8)], 9⟩,
  ⟨131688, 5, [712960475119, 329901947916029459, 2965813903033872412, 5876164247695671392, 11254610918023102848], [(0, 1, 2), (1, 1, 3), (1, 2, 6), (1, 4, 7), (0, 0, 8), (1, 5, 9)], 10⟩,
  ⟨131690, 1, [4286840807, 5271477150690380826, 10543120327628435484, 16363922842036748320, 4062363688005271616], [(0, 1, 2), (1, 0, 5)], 6⟩,
  ⟨132192, 4, [446144718607228867, 5373113299741171772, 1172651187427065615, 11845113670276759600, 4072503659164860608], [(1, 2, 3), (1, 2, 4), (0, 1, 5), (0, 0, 6), (1, 7, 8)], 9⟩,
  ⟨132200, 5, [613057472781041551, 1301549305365843571, 11612725187585224732, 5299140545472381024, 8228191970007187840], [(1, 2, 3), (1, 1, 4), (0, 1, 5), (1, 2, 6), (0, 0, 8), (1, 7, 9)], 10⟩,
  ⟨132704, 4, [2387475777310449587, 7287427021776330828, 9388905754390380047, 739936278827548784, 14702125232391455104], [(1, 0, 1), (1, 2, 3), (0, 0, 4), (1, 6, 7), (0, 5, 8)], 9⟩,
  ⟨132712, 5, [1262464696175, 2598586408406715539, 4803282551000969244, 9982598285115867360, 17019219544092181248], [(1, 0, 1), (1, 2, 3), (1, 1, 4), (0, 5, 6), (0, 0, 7), (1, 8, 9)], 10⟩,
  ⟨132714, 2, [3783786279, 5197165283440724186, 9606371605135241244, 1518083198054056160, 15591581760482181376], [(1, 2, 3), (0, 1, 5), (1, 0, 6)], 7⟩,
  ⟨136256, 5, [5130183954745278560, 650212718456291215, 1319565766482759571, 11862674966916870172, 4090443016005763168], [(0, 2, 3), (1, 2, 3), (0, 0, 4), (0, 1, 6), (1, 7, 8), (1, 5, 9)], 10⟩,
  ⟨136264, 6, [3571931206809296771, 4621836804268457535, 10557040368296632396, 2670854618928955504, 14277660967646003584], [(1, 0, 3), (1, 1, 3), (0, 0, 4), (0, 1, 5), (0, 2, 6), (1, 8, 9), (1, 7, 10)], 11⟩,
  ⟨136296, 6, [4937081012342898447, 9299951037487570035, 585644458041647260, 6090353511336329440, 11038448034768749312], [(1, 0, 3), (0, 0, 4), (0, 1, 5), (1, 1, 5), (1, 2, 7), (1, 6, 9), (0, 8, 10)], 11⟩,
  ⟨136808, 7, [2361699630703, 4688265431406450835, 9809017044618617116, 1297951761767809504, 15794251440295249408], [(1, 0, 2), (1, 2, 4), (0, 1, 5), (1, 1, 5), (0, 0, 6), (0, 3, 8), (1, 9, 10), (1, 7, 11)], 12⟩,
  ⟨136810, 4, [3230629415, 9376516732370555098, 1171253748823531804, 2594848129811530208, 13141637856306921984], [(0, 1, 2), (1, 1, 2), (1, 0, 5), (0, 3, 6), (1, 7, 8)], 9⟩,
  ⟨394848, 3, [2469107918610398643, 2469109783133651532, 4942753410548907023, 10126572598266478704, 14416410538844160896], [(1, 0, 1), (1, 2, 4), (1, 3, 6), (0, 5, 7)], 8⟩,
  ⟨394856, 5, [1259377818479, 5028454304915, 10570141873848758300, 2779090681002541280, 12980044832335595264], [(0, 0, 1), (1, 0, 1), (1, 2, 4), (1, 5, 7), (1, 3, 8), (0, 6, 9)], 10⟩,
  ⟨394858, 3, [1905260839, 11315333826266, 2693346177121267740, 5557812063536955616, 7512678183108347648], [(1, 2, 3), (1, 4, 5), (0, 1, 6), (1, 0, 7)], 8⟩,
  ⟨394862, 0, [], [(1, 0, 1)], 5⟩,
  ⟨397864, 7, [640421887423, 13894759349995249155, 5279388952953266252, 10561169962107977840, 1945943170856584064], [(1, 1, 3), (0, 2, 3), (1, 2, 5), (1, 0, 6), (1, 1, 8), (0, 7, 8), (0, 4, 9), (1, 10, 11)], 12⟩,
  ⟨397866, 3, [943717967, 9342746575849527682, 10558737790911914036, 2675367049008529464, 3891498484691370432], [(0, 2, 3), (0, 1, 4), (1, 0, 5), (1, 6, 7)], 8⟩,
  ⟨397888, 6, [10098772701663412428, 9532454658543501059, 1775588210897862195, 2398254934337208380, 3567097749499314624], [(1, 0, 1), (1, 0, 2), (0, 1, 2), (0, 4, 5), (0, 3, 6), (1, 8, 9), (1, 7, 10)], 11⟩,
  ⟨397896, 5, [2388043125310381491, 164401203379125775, 7287994386956066892, 9964443011682189424, 14700137315368502144], [(1, 0, 1), (1, 0, 2), (1, 1, 3), (0, 4, 5), (0, 6, 7), (1, 8, 9)], 10⟩,
  ⟨397928, 6, [1260317342575, 184669654415481875, 2603257090851840156, 5373164066502164704, 7791898061470566144], [(1, 0, 1), (1, 0, 2), (1, 1, 3), (1, 2, 4), (0, 6, 7), (0, 5, 8), (1, 9, 10)], 11⟩,
  ⟨397930, 4, [3784309031, 369323799703983642, 5206337452389179612, 10745958834536202464, 15583128715087841024], [(1, 1, 3), (0, 1, 4), (0, 2, 5), (1, 0, 6), (1, 7, 8)], 9⟩,
  ⟨398944, 5, [4704028579265018675, 4704032093139534924, 9804372166334822543, 1297529411865788656, 11102043787319445248], [(1, 0, 1), (1, 2, 4), (1, 2, 5), (0, 5, 6), (1, 3, 8), (0, 7, 9)], 10⟩,
  ⟨398952, 7, [2359820842607, 9425334409363, 2603257640590680348, 5261119433585410528, 7864520804485303808], [(0, 0, 1), (1, 0, 1), (0, 2, 3), (1, 2, 3), (1, 4, 5), (1, 6, 7), (1, 8, 9), (0, 10, 11)], 12⟩,
  ⟨398954, 5, [3768545831, 22308117286106, 5206479014477209884, 10521183473446732256, 15727812350675258880], [(1, 1, 2), (1, 2, 4), (0, 1, 6), (1, 3, 7), (0, 5, 8), (1, 0, 9)], 10⟩,
  ⟨398958, 2, [1883831573, 2176258602, 2603401968671531212, 5260979177133195504, 7864528501066433280], [(1, 0, 1), (0, 2, 3), (1, 5, 6)], 7⟩,
  ⟨1447464, 5, [1190514946879, 9552174678790026307, 9552179374470269068, 2954854074469695728, 2956122777209671424], [(1, 1, 2), (1, 3, 4), (0, 5, 6), (1, 5, 6), (1, 0, 7), (0, 8, 9)], 10⟩,
  ⟨1447466, 3, [1618964751, 657580600693630514, 657851293568633028, 5909356751894888696, 5910065218565738240], [(1, 1, 2), (1, 3, 4), (0, 5, 6), (1, 0, 7)], 8⟩,
  ⟨1447528, 7, [2358344967791, 9424796493971, 159465797751068, 6125810561906328032, 6128347963896634880], [(0, 0, 2), (1, 3, 4), (0, 1, 6), (1, 1, 6), (1, 0, 7), (1, 5, 8), (1, 2, 9), (0, 10, 11)], 12⟩,
  ⟨1447530, 5, [817783335, 39903522983130, 581727758160156, 12251128680041988576, 12252405629125205504], [(0, 1, 2), (1, 1, 2), (1, 3, 4), (0, 6, 7), (1, 0, 8), (1, 5, 9)], 10⟩,
  ⟨1447534, 3, [408023317, 1638801962, 585268854787276, 6126233255407534320, 6127511235547107072], [(1, 3, 4), (0, 2, 5), (1, 0, 6), (1, 1, 7)], 8⟩,
  ⟨1447550, 1, [1124621897, 2352064658, 818295076, 16907289496892489784, 16907997068025397696], [(1, 0, 1), (1, 2, 5)], 6⟩,
  ⟨18224744, 8, [2361235883631, 9426535041171, 4611845482282127644, 9224251921631748576, 7885698402893312], [], 0⟩,
  ⟨18224746, 7, [2306621991, 75087078231258, 9224516714975301916, 2428410060251616, 5359021687258624], [(0, 3, 4), (1, 1, 5), (0, 2, 6), (1, 2, 6), (1, 4, 7), (1, 3, 9), (0, 8, 10), (1, 0, 11)], 12⟩,
  ⟨18224750, 5, [3299041557, 3378266666, 4612851827478629580, 9225923660341088496, 5219382703726336], [(1, 0, 1), (0, 3, 4), (1, 3, 4), (0, 2, 7), (1, 6, 8), (1, 5, 9)], 10⟩,
  ⟨18224766, 3, [2022750281, 2569228434, 3796656420, 12107094408964343352, 5767569332607387584], [(1, 1, 2), (0, 3, 4), (1, 5, 6), (1, 0, 7)], 8⟩,
  ⟨18225022, 2, [314840849, 625519138, 1234259012, 2384621704, 1135894398823563504], [(1, 1, 3), (1, 2, 5), (1, 0, 6)], 7⟩,
  ⟨18290558, 3, [1152420193, 2303791778, 308421828, 595871496, 1007187984], [(1, 0, 3), (1, 1, 5), (1, 2, 6), (1, 4, 7)], 8⟩,
  ⟨18290559, 0, [], [(2, 0, 0)], 5⟩]

noncomputable def tree502 : Tr :=
  (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf 0 18056 .lf) 266240 1324100 (.nd .lf 397312 3408995 .lf)) 397888 8668808 (.nd (.nd .lf 398368 8668360 .lf) 1049600 1320516 .lf)) 1180672 3409163 (.nd (.nd (.nd .lf 1181248 8665224 .lf) 1184768 4460707 (.nd .lf 1184776 8668248 .lf)) 1311232 3409177 (.nd (.nd .lf 1312288 8661192 .lf) 1315328 4457123 .lf))) 1315336 8661080 (.nd (.nd (.nd (.nd .lf 1315840 2110532 .lf) 1446912 4981460 (.nd .lf 1447424 7082266 .lf)) 1447488 9703636 (.nd (.nd .lf 16777216 266522 .lf) 16777280 1319620 .lf)) 16908352 3410059 (.nd (.nd (.nd .lf 16909408 8664328 .lf) 16912448 4461603 (.nd .lf 16912456 8667800 .lf)) 17039392 3410073 (.nd (.nd .lf 17039968 8660744 .lf) 17043456 1577172 .lf)))) 17043488 4457571 (.nd (.nd (.nd (.nd (.nd .lf 17043496 8659736 .lf) 17043520 2110084 (.nd .lf 17174528 3670691 .lf)) 17174592 4982356 (.nd (.nd .lf 17175104 8917204 .lf) 17175584 8917218 .lf)) 17175648 9704980 (.nd (.nd (.nd .lf 17825792 525411 .lf) 17825800 3410129 (.nd .lf 17826368 4465187 .lf)) 17826376 8657048 (.nd (.nd .lf 17826816 1573588 .lf) 17826848 4464739 .lf))) 17826856 8656152 (.nd (.nd (.nd (.nd .lf 17826880 2102916 .lf) 17829888 795171 (.nd .lf 17829896 5780576 .lf)) 17957888 3670803 (.nd (.nd .lf 17957952 4982412 .lf) 17958464 8913620 .lf)) 17961984 4722851 (.nd (.nd (.nd .lf 17961992 8917274 .lf) 17962048 6292572 .lf) 17962056 9705092 (.nd (.nd .lf 18087936 1050252 .lf) 18088448 3670810 .lf))))) 18088512 6033620 (.nd (.nd (.nd (.nd (.nd (.nd .lf 18088992 6034964 .lf) 18089504 8913634 (.nd .lf 18089568 9712148 .lf)) 18092032 1836124 (.nd (.nd .lf 18092040 6035076 .lf) 18092544 4719267 .lf)) 18092552 8913690 (.nd (.nd (.nd .lf 18092608 6299740 .lf) 18092616 9712260 (.nd .lf 18093056 2363604 .lf)) 18093088 6300188 (.nd (.nd .lf 18093096 9712708 .lf) 18093120 2634820 .lf))) 18219008 2885841 (.nd (.nd (.nd (.nd .lf 18219584 8128721 .lf) 18220064 8128273 (.nd .lf 18220640 10750161 .lf)) 18223104 3933283 (.nd (.nd .lf 18223112 8128161 .lf) 18223680 9176163 .lf)) 18223688 10750105 (.nd (.nd (.nd .lf 18224128 5243604 .lf) 18224160 9175715 (.nd .lf 18224168 10749209 .lf)) 18224192 6555276 (.nd (.nd .lf 18224640 7344410 .lf) 18224704 9965780 .lf)))) 18224736 11280931 (.nd (.nd (.nd (.nd (.nd .lf 18224744 12338824 .lf) 18284544 3147985 (.nd .lf 18285120 8390865 .lf)) 18285600 8390417 (.nd (.nd .lf 18286176 11012305 .lf) 18288640 4195427 .lf)) 18288648 8390305 (.nd (.nd (.nd .lf 18289216 9438307 .lf) 18289224 11012249 (.nd .lf 18289664 5505748 .lf)) 18289696 9437859 (.nd (.nd .lf 18289704 11011353 .lf) 18289728 6817420 .lf))) 18290176 7602970 (.nd (.nd (.nd (.nd .lf 18290240 10224340 .lf) 18290272 11535459 (.nd .lf 18290280 12585169 .lf)) 18290432 7868698 (.nd (.nd .lf 18290496 10490068 .lf) 18290528 11800739 .lf)) 18290536 12849434 (.nd (.nd (.nd .lf 18290544 12067363 .lf) 18290552 13115939 .lf) 18290556 13382724 (.nd (.nd .lf 18290558 13649544 .lf) 18290559 13911688 .lf))))))

noncomputable def D502 : BD where
  n := 5
  e := 0
  top := 2
  smax := 8
  bc := [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 16, 17, 18, 20, 24]
  bcl := [(0, 0), (1, 1), (2, 1), (3, 7), (4, 1), (5, 19), (6, 21), (8, 1), (9, 259), (10, 261), (12, 273), (16, 1), (17, 65539), (18, 65541), (20, 65553), (24, 65793)]
  cms := [131626, 263244, 1052784, 16783104, 18284544]
  cmF := [2863311530, 3435973836, 4042322160, 4278255360, 4294901760]
  sc := [(0, 572662306), (1, 202116108), (2, 15728880), (3, 65280), (0, 572662306), (1, 202116108), (2, 15728880), (0, 572662306), (1, 202116108), (0, 572662306)]
  tree := tree502
  canon := canon502

set_option maxRecDepth 100000 in
theorem band502 : bandP D502 := by
  unfold bandP
  decide +kernel

set_option maxRecDepth 100000 in
theorem bcl502 : bclOK D502 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem sc502 : scOK D502.n D502.sc = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem tree502ok : treeAll (nodeOK D502) D502.tree = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem cm502 : cmOK D502.n D502.cmF = true := by decide +kernel

def parts502 : List ℕ := [0]

set_option maxRecDepth 100000 in
theorem parts502eq : expand (D502.bcl.take 0) 0 = parts502 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cov502_0 : ((parts502.drop 0).take 1).all (genOK (goodT D502) (D502.bcl.drop 0)) = true := by
  decide +kernel

theorem cov502_end : (parts502.drop 1).all (genOK (goodT D502) (D502.bcl.drop 0)) = true := by decide +kernel

theorem cov502_0_up : (parts502.drop 0).all (genOK (goodT D502) (D502.bcl.drop 0)) = true :=
  all_chunk _ _ 0 1 cov502_0 cov502_end

theorem cov502 : genOK (goodT D502) D502.bcl 0 = true :=
  cov_of_parts _ _ 0 _ parts502eq (all_of_drop _ _ cov502_0_up)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem can502_0 : ((D502.canon.drop 0).take 48).all (entOK D502) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem can502_1 : ((D502.canon.drop 48).take 6).all (entOK D502) = true := by
  decide +kernel

theorem can502_end : (D502.canon.drop 54).all (entOK D502) = true := by decide +kernel

theorem can502_1_up : (D502.canon.drop 48).all (entOK D502) = true :=
  all_chunk _ _ 48 6 can502_1 can502_end

theorem can502_0_up : (D502.canon.drop 0).all (entOK D502) = true :=
  all_chunk _ _ 0 48 can502_0 can502_1_up

theorem can502 : D502.canon.all (entOK D502) = true := all_of_drop _ _ can502_0_up

theorem main502 : ∀ (s : ℕ) (f : (Fin 5 → Bool) → Bool), s ≤ 8 →
    (∀ x y : Fin 5 → Bool, 0 ≤ wt x → wt y ≤ 2 → x ≤ y → f x = true → f y = true) →
    (∃ C : Circuit, FanInTwo C ∧ C.size ≤ s ∧
      ∀ x : Fin 5 → Bool, 0 ≤ wt x → wt x ≤ 2 → C.eval (List.ofFn x) = f x) →
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧
      ∀ x : Fin 5 → Bool, 0 ≤ wt x → wt x ≤ 2 → C.eval (List.ofFn x) = f x :=
  bandMain D502 band502 bcl502 sc502 cov502 tree502ok cm502 can502

def canon513 : List Ent := [
  ⟨0, 0, [], [], 200⟩,
  ⟨128, 1, [14632360992244236287, 6134231815822508031, 11980223338413817855, 13903863019047223296, 70806349805518848], [(0, 0, 1), (0, 2, 5)], 6⟩,
  ⟨2176, 2, [13043720140699467775, 6487765864039841791, 10129219012444176327, 7828318489430573112, 1224336983854153728], [(0, 0, 1), (1, 2, 3), (0, 5, 6)], 7⟩,
  ⟨10368, 4, [3677524841931472895, 2022778332482633535, 5198399471338946503, 9892025400321081592, 1224820768970375168], [(0, 1, 3), (1, 1, 3), (1, 2, 5), (0, 0, 7), (0, 6, 8)], 9⟩,
  ⟨26752, 6, [7568636019390545663, 3608039904295780159, 9521851814643531719, 524529379297427960, 2377742273577222144], [(0, 0, 1), (1, 0, 1), (0, 2, 6), (0, 5, 7), (1, 5, 7), (0, 3, 9), (1, 8, 10)], 11⟩,
  ⟨526464, 3, [6125549548023578623, 12251098778219577343, 14749561484303465991, 925261231420801080, 13902261859266331072], [(0, 0, 1), (1, 3, 4), (1, 2, 6), (0, 5, 7)], 8⟩,
  ⟨526472, 0, [], [(0, 0, 1)], 5⟩,
  ⟨532480, 3, [9151513849558466559, 10609650766078509112, 14219088352102088647, 767984709336596423, 3228641337805865016], [(0, 2, 3), (0, 1, 4), (1, 5, 6), (0, 0, 7)], 8⟩,
  ⟨532608, 4, [13043078575664660479, 14713459294342807495, 1892893028203888191, 10139626069293465656, 1215621708696256960], [(1, 1, 3), (0, 1, 4), (0, 2, 5), (1, 6, 7), (0, 0, 8)], 9⟩,
  ⟨534656, 5, [1370373413880725503, 10090690092112805695, 12128722416542283975, 14528120576890765560, 71360503668016896], [(0, 2, 3), (1, 3, 4), (1, 1, 5), (1, 2, 6), (0, 0, 8), (0, 7, 9)], 10⟩,
  ⟨534664, 2, [5910018854930612223, 12468571994825162303, 95113580588949964, 476890837949481456, 647838848157484544], [(0, 2, 3), (1, 1, 5), (0, 0, 6)], 7⟩,
  ⟨548864, 5, [14560395722302291911, 16865463116765200888, 6000285835232017983, 11279740488234565183, 1219843833348489664], [(1, 0, 1), (0, 2, 3), (0, 0, 4), (0, 1, 7), (1, 6, 8), (0, 5, 9)], 10⟩,
  ⟨548992, 6, [1874846662236569407, 2887183144500461511, 6145619565123467519, 9916434558463377656, 1224282008274863872], [(1, 0, 1), (0, 2, 3), (1, 2, 4), (0, 5, 6), (0, 0, 7), (0, 1, 9), (1, 8, 10)], 11⟩,
  ⟨551040, 7, [2955652577242382079, 1299617440265666367, 4922928927721255367, 9772249001643344376, 71367100737785344], [(0, 2, 3), (1, 2, 3), (1, 4, 6), (0, 0, 7), (0, 5, 8), (1, 5, 8), (0, 1, 10), (1, 9, 11)], 12⟩,
  ⟨551048, 4, [5189471501803322879, 13044968975454174783, 455377363989021644, 1990029940830897136, 2377245294323567616], [(0, 0, 1), (1, 0, 1), (0, 2, 3), (0, 6, 7), (1, 5, 8)], 9⟩,
  ⟨2631680, 3, [7422260785264459775, 10692303378479053255, 1471733870029964856, 4074561627101329471, 2430542474451617728], [(1, 1, 2), (1, 3, 4), (0, 5, 6), (0, 0, 7)], 8⟩,
  ⟨2631808, 5, [2812545641429860351, 1734806341528053567, 5774627127200839879, 10501550666269065464, 214508121547087616], [(0, 1, 2), (1, 1, 2), (1, 3, 4), (0, 6, 7), (1, 5, 8), (0, 0, 9)], 10⟩,
  ⟨2631816, 3, [12252142661430935551, 6130248100509369919, 82165732462541260, 485546192411558384, 1799810374720044544], [(1, 3, 4), (0, 2, 5), (1, 1, 6), (0, 0, 7)], 8⟩,
  ⟨2631848, 1, [12108150412498960383, 509791119641405043, 6062743506749954460, 1854711051887313376, 7132186682735992320], [(1, 1, 2), (0, 0, 5)], 6⟩,
  ⟨2639872, 5, [12250730810667696071, 15209888897891824127, 9960073587089477176, 2064759924121923647, 1222179196046938048], [(0, 0, 1), (0, 1, 3), (0, 0, 4), (1, 2, 5), (1, 6, 7), (0, 8, 9)], 10⟩,
  ⟨2640000, 7, [1587847739106918207, 2959504243850995711, 5774627127200839879, 10501550666269065464, 214508121547087616], [(0, 0, 1), (0, 1, 3), (0, 2, 5), (1, 2, 5), (1, 4, 7), (0, 0, 9), (1, 6, 10), (0, 8, 11)], 12⟩,
  ⟨2640008, 5, [12252423311771827775, 6129967450168477695, 82165732462541260, 485546192411558384, 1799810374720044544], [(0, 0, 1), (0, 1, 3), (0, 0, 4), (1, 6, 7), (0, 2, 8), (1, 5, 9)], 10⟩,
  ⟨2648064, 6, [3315400409205440319, 5198497323044825031, 9887820558617811192, 3573325615283036415, 2519225230853938944], [(1, 1, 2), (0, 1, 3), (1, 3, 4), (0, 2, 6), (0, 5, 7), (0, 0, 9), (1, 8, 10)], 11⟩,
  ⟨2648192, 7, [6415472622225587967, 2455177773180768063, 9521508767139885511, 557321213957636600, 646877875131137536], [(0, 1, 2), (1, 1, 2), (0, 3, 5), (1, 4, 5), (1, 3, 8), (0, 6, 9), (0, 0, 10), (1, 7, 11)], 12⟩,
  ⟨2648200, 6, [12108126429351247359, 6129973222602411583, 442429513983554508, 1998474190134182896, 6988016519078771712], [(0, 0, 1), (1, 0, 1), (0, 0, 4), (1, 3, 7), (0, 2, 8), (1, 5, 9), (0, 6, 10)], 11⟩,
  ⟨2648232, 4, [11675908202347624959, 2022844461840572019, 5846449778172520348, 7474855941188093920, 9870614949712132096], [(0, 1, 2), (1, 1, 2), (0, 3, 5), (1, 0, 7), (0, 6, 8)], 9⟩,
  ⟨6842368, 5, [12827741697047781183, 2596788925914671047, 2968215653022972152, 13956093081007669503, 10298630637384384256], [(0, 0, 1), (1, 0, 1), (1, 3, 4), (1, 2, 5), (0, 7, 8), (0, 6, 9)], 10⟩,
  ⟨6842496, 7, [5262621485557595903, 10525276464929034047, 2603768630850351559, 557321213152330232, 4105079439803579904], [(0, 0, 1), (1, 0, 1), (1, 3, 4), (0, 6, 7), (0, 5, 8), (1, 5, 8), (0, 2, 10), (1, 9, 11)], 12⟩,
  ⟨6842504, 5, [11531806414334819839, 6129551010137345599, 1883581392795923404, 7186620960864994288, 10157987706995538944], [(0, 0, 1), (1, 0, 1), (1, 3, 4), (0, 6, 7), (0, 2, 8), (1, 5, 9)], 10⟩,
  ⟨6842536, 5, [10666820410806270463, 7499503084505112179, 4837643460869744540, 10213044514629355488, 3673098912530561024], [(0, 0, 1), (1, 3, 4), (1, 2, 5), (0, 1, 6), (1, 0, 8), (0, 7, 9)], 10⟩,
  ⟨6842600, 3, [11532474711380311535, 1733967573120175731, 5125132698068874140, 7691167261783753696, 10734747526327467008], [(0, 0, 1), (1, 0, 1), (1, 2, 5), (0, 6, 7)], 8⟩,
  ⟨36186240, 7, [5692738340621647871, 3471436579556263743, 11551197336211265735, 2410658013832569080, 497742316933512960], [(0, 1, 3), (0, 2, 4), (1, 2, 4), (1, 1, 6), (1, 5, 7), (1, 3, 8), (0, 0, 10), (0, 9, 11)], 12⟩,
  ⟨36186248, 5, [6125276843370086399, 12262180468132087359, 166397120856603084, 897555187436143088, 3596324413596827136], [(0, 2, 3), (1, 2, 3), (0, 4, 6), (1, 5, 7), (1, 1, 8), (0, 0, 9)], 10⟩,
  ⟨36186280, 3, [5909402922260627455, 949419846808831603, 12127368170521237916, 3564214138562470368, 14332949905696423424], [(1, 1, 2), (0, 3, 4), (1, 5, 6), (0, 0, 7)], 8⟩,
  ⟨36186792, 2, [1441761173409103871, 11761577666362967699, 5358317191049255196, 9254125104359563744, 1005004205330562560], [(1, 2, 3), (1, 1, 5), (0, 0, 6)], 7⟩,
  ⟨36192256, 6, [15214081864007421944, 5714311648085274687, 16507488437182394823, 9951699559981776391, 908616278680276984], [(1, 1, 2), (0, 2, 3), (1, 3, 5), (0, 1, 6), (0, 4, 7), (0, 0, 9), (1, 8, 10)], 11⟩,
  ⟨36192384, 6, [6414914516048412615, 12261755176179712511, 3768675258882573887, 1762640491833210936, 2443261624966987712], [(0, 1, 2), (1, 1, 2), (0, 0, 4), (0, 0, 6), (1, 5, 7), (1, 3, 8), (0, 9, 10)], 11⟩,
  ⟨36194432, 8, [3315963359156764479, 5848211561021147135, 11551197336211265735, 2410658013832569080, 497742316933512960], [], 0⟩,
  ⟨36194440, 6, [6126401918639013439, 12261055392863160319, 166397120856603084, 897555187436143088, 3596324413596827136], [(0, 2, 3), (1, 2, 3), (0, 0, 4), (1, 0, 5), (0, 6, 7), (0, 1, 8), (1, 9, 10)], 11⟩,
  ⟨36202624, 8, [13331031325029695231, 4767635445150322495, 309677203259339207, 536140221955228152, 1794873567918226944], [], 0⟩,
  ⟨36202632, 7, [6053599680305036799, 12189003571206688319, 742622574500672460, 3706886561341735920, 14188990848338885632], [(1, 0, 1), (0, 2, 5), (0, 3, 6), (1, 3, 6), (0, 4, 8), (1, 1, 9), (0, 0, 10), (1, 7, 11)], 12⟩,
  ⟨36202664, 6, [5332728864684636671, 3759404330923073139, 11622738512474302364, 14371696558036191200, 1795660817841256448], [(0, 1, 2), (1, 1, 2), (0, 3, 4), (0, 3, 5), (1, 6, 7), (1, 0, 8), (0, 9, 10)], 11⟩,
  ⟨36203176, 5, [5767228921963606527, 9742454305700200083, 3194330975141154588, 676118012350369760, 3673793803850084352], [(0, 1, 2), (1, 1, 2), (1, 0, 5), (0, 0, 6), (0, 3, 7), (1, 8, 9)], 10⟩,
  ⟨36317864, 3, [4755803568735256575, 10761853317431281811, 2998923565658411292, 3524807508417847776, 69027339991793152], [(1, 1, 2), (1, 4, 5), (1, 3, 6), (0, 0, 7)], 8⟩,
  ⟨36317866, 0, [], [], 0⟩,
  ⟨36323328, 3, [4067210785224394744, 12796600538545256551, 10532566600837495175, 2615964687645277703, 14343407708671051768], [(0, 1, 2), (0, 0, 4), (0, 3, 5), (1, 6, 7)], 8⟩,
  ⟨36323456, 4, [7820031552994148295, 13054390630992560959, 6506870428856732735, 933986955969966136, 10405613672050212800], [(0, 1, 2), (1, 0, 3), (0, 0, 4), (1, 5, 7), (0, 6, 8)], 9⟩,
  ⟨36325504, 6, [9946574826720198463, 1536304089472634111, 12149639525754155207, 14549090462660083960, 58733712132603648], [(0, 2, 3), (1, 2, 3), (0, 0, 4), (1, 0, 5), (0, 1, 6), (1, 7, 9), (0, 8, 10)], 11⟩,
  ⟨36325512, 4, [12252414515672514111, 6147986246724422143, 9339675405136441804, 9721232761110446576, 59298861109280256], [(0, 1, 3), (1, 1, 4), (0, 2, 5), (0, 0, 6), (1, 7, 8)], 9⟩,
  ⟨36333696, 7, [2955111617521516287, 1320708272302201151, 4942808097956454855, 9791248562575737336, 58920629109390848], [(0, 1, 2), (1, 1, 2), (0, 3, 5), (1, 4, 5), (0, 3, 6), (1, 8, 9), (0, 0, 10), (1, 7, 11)], 12⟩,
  ⟨36333704, 5, [12106419987304939007, 6148559367151948351, 475801890380604364, 2009029503910773744, 60050927062744064], [(0, 2, 3), (1, 0, 5), (1, 4, 5), (0, 1, 6), (0, 0, 7), (1, 8, 9)], 10⟩,
  ⟨36333736, 5, [5908872957639260671, 10112312150282610291, 2997782276514269084, 4026646738996660192, 62329115155494912], [(0, 1, 3), (1, 1, 4), (1, 0, 5), (0, 0, 6), (1, 2, 8), (0, 7, 9)], 10⟩,
  ⟨36334248, 6, [576478507698221567, 6005064746986262163, 12005060692955139868, 14258693016752558048, 71459459712544768], [(0, 1, 2), (1, 2, 3), (1, 1, 4), (0, 3, 5), (1, 6, 7), (0, 0, 9), (1, 8, 10)], 11⟩,
  ⟨36334250, 2, [4294966847, 12346095928301979093, 6240380936624015846, 7341027615846699512, 71246154456636928], [(0, 2, 3), (0, 1, 5), (1, 0, 6)], 7⟩,
  ⟨37775488, 7, [7569618982777385215, 3613302166942355263, 9532444509666774983, 536017076787114488, 2372389850981629440], [(0, 0, 2), (0, 1, 2), (0, 0, 3), (0, 1, 3), (1, 6, 7), (1, 5, 8), (1, 4, 10), (0, 9, 11)], 12⟩,
  ⟨37775552, 5, [364422944610218492, 5198709048773414527, 13134758805827981199, 1977171908255314928, 2372671325958339584], [(0, 0, 3), (1, 1, 4), (1, 1, 5), (0, 5, 6), (0, 2, 7), (1, 8, 9)], 10⟩,
  ⟨37776064, 2, [9376108894507394044, 11828014776237137103, 6577528191589523215, 963847975437625328, 1224266615118395392], [(0, 1, 2), (0, 0, 3), (1, 5, 6)], 7⟩,
  ⟨38297600, 6, [6128643469618442695, 10692960969075724280, 2745377374785752639, 4059485123672797247, 2438749229246595008], [(1, 0, 2), (0, 0, 3), (0, 2, 3), (1, 1, 6), (1, 4, 7), (0, 5, 9), (0, 8, 10)], 11⟩,
  ⟨38297728, 7, [7785777194269140799, 11692767149508501447, 5848513931038923007, 2410658013832569080, 5109428335360900864], [(0, 1, 2), (1, 0, 4), (1, 2, 4), (1, 0, 5), (0, 1, 6), (1, 3, 9), (0, 8, 10), (0, 7, 11)], 12⟩,
  ⟨38297792, 4, [220472133526933116, 6072288835386949519, 12261086660216697343, 897555393594573296, 3596331010666593792], [(0, 0, 3), (0, 0, 4), (1, 1, 5), (1, 2, 6), (0, 7, 8)], 9⟩,
  ⟨38299776, 8, [12756804780219682559, 5341861989960335167, 309677203259339207, 536140221955228152, 1794873567918226944], [], 0⟩,
  ⟨38299784, 7, [6055798703560560127, 12186804547951164991, 742622574500672460, 3706886561341735920, 14188990848338885632], [(1, 2, 4), (1, 3, 4), (0, 0, 5), (0, 2, 6), (0, 3, 7), (1, 0, 8), (1, 1, 9), (0, 10, 11)], 12⟩,
  ⟨38299840, 6, [940844111349259772, 5774237415149305471, 12270129249948427151, 3706888416767607792, 14189004042478418944], [(0, 0, 3), (0, 1, 5), (1, 1, 5), (1, 4, 6), (0, 0, 8), (1, 2, 9), (0, 7, 10)], 11⟩,
  ⟨38299848, 5, [3030229518112496627, 6061902577983585407, 11622737962718488476, 14371698207303632864, 1795660817841256448], [(1, 0, 2), (0, 0, 3), (1, 2, 4), (0, 1, 5), (0, 6, 7), (1, 8, 9)], 10⟩,
  ⟨38300352, 4, [152305848565840892, 6063090596002462927, 12344510661879711503, 964340554498508784, 3527426815960545280], [(0, 1, 2), (0, 1, 4), (1, 3, 6), (0, 0, 7), (1, 5, 8)], 9⟩,
  ⟨38300360, 3, [9519784091696706547, 3107594273864613023, 6076634736658272028, 1829040616468844512, 7132558317670625280], [(1, 0, 2), (0, 0, 3), (1, 1, 6), (0, 5, 7)], 8⟩,
  ⟨40396800, 7, [8216055678620393279, 4906150372334053319, 5288413885783619832, 9320411320811503871, 2220439543549591296], [(0, 1, 2), (1, 1, 2), (0, 4, 6), (1, 4, 6), (1, 3, 7), (0, 0, 8), (1, 5, 10), (0, 9, 11)], 12⟩,
  ⟨40396928, 8, [14484304672552107775, 1307252451555823423, 2614464679968141767, 536351327382503928, 8710291534844657152], [], 0⟩,
  ⟨40396936, 7, [5766072991393742335, 11898662132528221759, 3048043371450397644, 14083602315469849584, 2081344725532802048], [(1, 0, 1), (0, 3, 4), (1, 3, 4), (1, 1, 6), (0, 2, 7), (0, 0, 8), (1, 9, 10), (0, 5, 11)], 12⟩,
  ⟨40396968, 7, [3171141781001501183, 14999685314941394547, 9460025527340492700, 1834660357922490336, 7414464303040296960], [(0, 1, 2), (0, 3, 4), (1, 3, 4), (1, 2, 6), (0, 5, 7), (1, 1, 8), (0, 0, 10), (1, 9, 11)], 12⟩,
  ⟨40396992, 7, [3822760845041696252, 4621984413343587967, 12267912634305405839, 14083604170895721456, 2081463472788601856], [(0, 1, 2), (1, 1, 2), (0, 4, 6), (1, 4, 6), (0, 3, 8), (1, 7, 9), (0, 0, 10), (1, 5, 11)], 12⟩,
  ⟨40397000, 7, [12396837135317924851, 5773918492369165439, 9459989793212589980, 1834662007189932000, 7414569856156563456], [(0, 1, 2), (0, 2, 3), (1, 2, 3), (1, 0, 5), (1, 1, 6), (0, 4, 7), (1, 9, 10), (0, 8, 11)], 12⟩,
  ⟨40397032, 5, [5768430138299497967, 2891392677888937587, 9745825915216622492, 14588993041050338272, 3811026049203174400], [(0, 1, 2), (1, 1, 2), (0, 3, 4), (1, 0, 5), (1, 6, 7), (0, 8, 9)], 10⟩,
  ⟨40397312, 5, [5263184135668612671, 1305563182128713676, 3199932261220774384, 12704937857614053887, 14398478599806123520], [(0, 1, 2), (1, 1, 2), (1, 0, 5), (0, 4, 6), (1, 3, 8), (0, 7, 9)], 10⟩,
  ⟨40397440, 7, [7207215895469325823, 12189157752479456871, 5931490874438247303, 9467130813610132472, 2081604210276957184], [(0, 1, 2), (1, 1, 2), (0, 0, 5), (1, 0, 5), (0, 4, 6), (1, 3, 7), (1, 9, 10), (0, 8, 11)], 12⟩,
  ⟨40397448, 6, [11532144789172451839, 6494496649018678863, 961979819381352332, 1253132506214303728, 7414851331133274112], [(1, 0, 1), (1, 1, 3), (1, 3, 4), (0, 0, 6), (0, 2, 7), (1, 8, 9), (0, 5, 10)], 11⟩,
  ⟨40397480, 6, [4901130418607944191, 1887895077568855699, 12777146557070036764, 2479246713159421920, 14839061705049239552], [(0, 1, 2), (1, 2, 3), (1, 3, 4), (1, 1, 6), (0, 5, 7), (1, 0, 9), (0, 8, 10)], 11⟩,
  ⟨40397504, 5, [727992541495360508, 5776197225956326607, 12484192619072177935, 3558976889817532400, 14332617853285955584], [(0, 1, 2), (1, 1, 2), (0, 4, 6), (1, 3, 7), (0, 0, 8), (1, 5, 9)], 10⟩,
  ⟨40397512, 5, [1447011388927898611, 12259401297890000031, 5859547160684777244, 7090933831098437600, 10227586792854384640], [(0, 1, 2), (1, 1, 3), (0, 2, 4), (1, 0, 5), (1, 6, 7), (0, 8, 9)], 10⟩,
  ⟨40397544, 4, [1160002519426890223, 4910210652854591123, 12339938883873597212, 14440237776431679456, 3957529376501004288], [(0, 1, 2), (1, 2, 3), (1, 0, 5), (1, 1, 6), (0, 7, 8)], 9⟩,
  ⟨40528384, 3, [11822558245728255551, 665011898595973580, 1644061737353273840, 6387513480395555327, 262708512298237440], [(0, 1, 2), (1, 3, 4), (1, 0, 5), (0, 6, 7)], 8⟩,
  ⟨40528512, 5, [3459983511186767359, 6145498576154604135, 12290819838625825671, 14114845629333242872, 928489191346797568], [(0, 1, 2), (1, 3, 4), (0, 0, 6), (1, 0, 6), (0, 5, 8), (1, 7, 9)], 10⟩,
  ⟨40528520, 5, [11531546654913919487, 6648199576335099471, 9771055874290468748, 712700553085585392, 1361969451406718976], [(0, 0, 1), (0, 1, 2), (1, 4, 5), (1, 0, 6), (1, 3, 7), (0, 8, 9)], 10⟩,
  ⟨40528552, 6, [2305860764608033279, 5139529196453187219, 11283077380878864156, 713835659238313952, 1364274027745505280], [(0, 1, 2), (1, 1, 2), (1, 0, 5), (0, 0, 6), (1, 4, 8), (1, 3, 9), (0, 7, 10)], 11⟩,
  ⟨40528554, 3, [4294938175, 12056475768546424277, 6670492294799456742, 9936209307322319352, 1362600571047050752], [(1, 3, 4), (0, 2, 5), (0, 1, 6), (1, 0, 7)], 8⟩,
  ⟨40528576, 3, [295171990358457340, 12126615748203930831, 6305465036556699407, 1865623429934483440, 7126752896301398016], [(0, 1, 2), (1, 3, 4), (0, 0, 6), (1, 5, 7)], 8⟩,
  ⟨40528584, 4, [9516265654487479283, 3117129238693956767, 6094930610148052764, 1866758263356788704, 7129022288268095488], [(0, 1, 2), (1, 1, 3), (1, 0, 5), (1, 4, 6), (0, 7, 8)], 9⟩,
  ⟨40528616, 5, [4512556899006959, 12127246648734492307, 6305396858245203740, 1938245210859505632, 7272169906110724096], [(0, 1, 2), (1, 1, 2), (1, 3, 4), (1, 6, 7), (0, 0, 8), (1, 5, 9)], 10⟩,
  ⟨40528618, 1, [2281688691, 2908362899931805101, 15528456917248653774, 1938027713715519984, 7271763086808219136], [(0, 1, 2), (1, 0, 5)], 6⟩,
  ⟨106981504, 7, [10453495044185706239, 2455923245140881727, 884987864262000583, 5143604115730973176, 8705647197728931328], [(0, 2, 3), (1, 2, 3), (1, 4, 5), (0, 1, 7), (1, 1, 7), (1, 0, 8), (0, 6, 10), (0, 9, 11)], 12⟩,
  ⟨106981536, 7, [4905691810879081983, 2962860976031560316, 11691444734984486799, 15232161164296422384, 2076559650928720896], [(0, 0, 1), (1, 4, 5), (0, 3, 6), (1, 3, 6), (1, 2, 7), (0, 1, 8), (1, 0, 10), (0, 9, 11)], 12⟩,
  ⟨106981600, 5, [12112863793243724787, 9375408882059601148, 5854769722676510495, 2118529933552093152, 7409397753459505152], [(0, 0, 1), (1, 0, 1), (1, 4, 5), (0, 3, 7), (1, 2, 8), (0, 6, 9)], 10⟩,
  ⟨106982080, 6, [592532708919557116, 5921183227266778319, 12195935854551170831, 3838763016766556144, 14331562322123290624], [(0, 0, 3), (0, 0, 4), (0, 3, 4), (1, 1, 6), (1, 2, 7), (0, 8, 9), (1, 5, 10)], 11⟩,
  ⟨106982112, 4, [1454962507263456243, 12699101555281677724, 5350463321519750687, 7153421825698893792, 10226531261691719680], [(1, 2, 3), (1, 2, 4), (0, 1, 6), (1, 0, 7), (0, 5, 8)], 9⟩,
  ⟨106983136, 2, [9814620333724769139, 2893036734384334236, 6073198702703181343, 1389648832022939616, 7418545690135230464], [(1, 0, 1), (1, 2, 3), (0, 5, 6)], 7⟩,
  ⟨107505792, 8, [5261495583503138559, 10523306139016122175, 2616716479782744519, 532410677707637240, 17924656374592306688], [], 0⟩,
  ⟨107505800, 7, [1155512871262322175, 11890780833180323391, 9968950098812531660, 4856852580504372208, 8989866555530017792], [(0, 0, 1), (1, 0, 1), (0, 2, 4), (1, 2, 4), (0, 3, 8), (1, 7, 9), (1, 5, 10), (0, 6, 11)], 12⟩,
  ⟨107505824, 7, [1155503937730346495, 11897549639361273468, 9962176825865593743, 4856852786662802416, 8989879749669551104], [(0, 3, 4), (1, 3, 4), (1, 2, 5), (0, 1, 6), (0, 7, 8), (1, 7, 8), (1, 0, 9), (0, 10, 11)], 12⟩,
  ⟨107505832, 7, [11818053065149676031, 5195348928303308403, 238905288151918492, 8173476833848592352, 11440682370312697856], [(0, 3, 4), (1, 3, 4), (1, 2, 5), (0, 1, 6), (1, 1, 7), (0, 7, 8), (1, 0, 10), (0, 9, 11)], 12⟩,
  ⟨107505888, 7, [11822610317508541427, 583546778791001340, 4846016182325724959, 8173478895432894432, 11440814311708030976], [(0, 0, 1), (1, 0, 1), (0, 3, 4), (1, 3, 4), (1, 2, 7), (0, 5, 8), (1, 9, 10), (0, 6, 11)], 12⟩,
  ⟨107505896, 5, [4618886333010263535, 12106883418617040499, 522453875141145500, 3633986947873473504, 15907694648723241984], [(0, 0, 1), (1, 0, 1), (0, 3, 4), (1, 2, 7), (0, 6, 8), (1, 5, 9)], 10⟩,
  ⟨107506336, 7, [9228535712305314303, 3114567673496288972, 7224203758181402383, 5858063400479623152, 11441095786684741632], [(0, 2, 3), (1, 4, 5), (0, 1, 6), (0, 0, 7), (1, 0, 7), (1, 2, 8), (1, 3, 10), (0, 9, 11)], 12⟩,
  ⟨107506344, 7, [1154135528533979647, 7652502601408396947, 13934571660498947868, 10112848081652027360, 4021415400207020032], [(0, 0, 1), (0, 2, 3), (1, 2, 3), (1, 4, 6), (0, 1, 8), (1, 0, 9), (0, 7, 10), (1, 5, 11)], 12⟩,
  ⟨107506368, 7, [2464130197845638140, 5195232874025532623, 11907731866367674127, 15081436536846026736, 2217934856062498816], [(0, 2, 4), (1, 3, 5), (0, 0, 6), (1, 0, 6), (0, 4, 8), (1, 2, 9), (0, 1, 10), (1, 7, 11)], 12⟩,
  ⟨107506376, 7, [5774970631534539763, 12254897698262629535, 4711129254899994396, 10112849181163655136, 4021626506439553024], [(0, 2, 4), (0, 3, 4), (1, 1, 5), (1, 2, 6), (1, 3, 7), (0, 1, 8), (1, 0, 10), (0, 9, 11)], 12⟩,
  ⟨107506400, 6, [5774934897406637043, 13993341089685339548, 2972668271291239967, 10112849730919469024, 4021679282997686272], [(1, 0, 3), (1, 2, 3), (0, 4, 5), (0, 0, 6), (1, 2, 7), (0, 1, 9), (1, 8, 10)], 11⟩,
  ⟨107506408, 6, [5197479588517870063, 1160963960250080915, 11763478131168569116, 2618288754649925600, 16054197975686051840], [(0, 0, 1), (1, 0, 1), (1, 0, 4), (1, 2, 5), (0, 3, 7), (1, 8, 9), (0, 6, 10)], 11⟩,
  ⟨107507424, 5, [2887468378505018227, 11536297640002665884, 5935891690583868959, 5000128358324766688, 11443629061072484352], [(0, 0, 1), (1, 0, 1), (1, 2, 3), (0, 4, 5), (0, 6, 7), (1, 8, 9)], 10⟩,
  ⟨107507432, 4, [2320642596533026159, 1153564249142218387, 14215650744909460252, 9964499224121017312, 8991432258208660480], [(0, 0, 1), (1, 0, 1), (1, 2, 5), (1, 3, 7), (0, 6, 8)], 9⟩,
  ⟨107637408, 7, [4620737567395215871, 1110527414781044428, 13295619006173251343, 1268895379858655216, 2780638518469195776], [(0, 2, 3), (1, 2, 3), (1, 0, 5), (0, 1, 6), (0, 6, 7), (1, 0, 8), (1, 4, 9), (0, 10, 11)], 12⟩,
  ⟨107637416, 8, [4611703773801804287, 10327675966716333715, 4090828775901073180, 1348843206711185376, 2715353915976577024], [], 0⟩,
  ⟨107637418, 5, [4277964351, 5712029795165107669, 13314990597111577062, 1338556141558530552, 2711991609414909440], [(0, 3, 4), (1, 3, 4), (1, 2, 5), (0, 1, 6), (0, 7, 8), (1, 0, 9)], 10⟩,
  ⟨107637440, 5, [603668562682706940, 6064770649765340367, 12358302935680255759, 3574739488583976944, 14309994302026020864], [(0, 3, 4), (1, 3, 4), (1, 2, 5), (0, 0, 6), (0, 1, 7), (1, 8, 9)], 10⟩,
  ⟨107637448, 6, [594634790566228979, 6274152577482771615, 12161279308149002012, 3654687315436507104, 14244709699533402112], [(1, 1, 4), (0, 3, 4), (1, 3, 5), (1, 2, 6), (0, 0, 7), (0, 1, 8), (1, 9, 10)], 11⟩,
  ⟨107637472, 6, [594563872066237427, 6436424061092810140, 11999007824538963487, 3654687865192320992, 14244780068277579776], [(1, 2, 3), (0, 3, 4), (1, 4, 5), (1, 2, 6), (0, 0, 7), (0, 1, 8), (1, 9, 10)], 11⟩,
  ⟨107637480, 7, [18023353766017519, 5921286362119382675, 12502349945476597532, 3798231856959064032, 14599526499844356096], [(1, 2, 3), (1, 2, 4), (0, 1, 5), (1, 1, 5), (1, 0, 7), (0, 0, 8), (0, 6, 9), (1, 10, 11)], 12⟩,
  ⟨107637482, 3, [268193395, 5937315124215002541, 12502037967625271758, 3795058872558010864, 14597149355703270912], [(0, 3, 4), (1, 2, 5), (0, 1, 6), (1, 0, 7)], 8⟩,
  ⟨107637984, 4, [1317394773490399123, 5792403954124376572, 12431355587789786655, 2853047131520372704, 14535262244242976768], [(1, 2, 3), (1, 2, 4), (0, 1, 5), (0, 0, 6), (1, 7, 8)], 9⟩,
  ⟨107637992, 5, [315825391223077775, 4758229146742138099, 13367042173443360540, 3221771104655640544, 15176550202101200896], [(1, 0, 1), (1, 0, 3), (1, 1, 4), (0, 6, 7), (1, 2, 8), (0, 5, 9)], 10⟩,
  ⟨107638496, 4, [4908968887533763443, 10676171684187956636, 3081172476858959391, 708197913378686944, 3647862921614063616], [(1, 0, 1), (0, 0, 4), (1, 2, 6), (1, 3, 7), (0, 5, 8)], 9⟩,
  ⟨107638504, 5, [27026158029192559, 5767510865015132819, 12506675424219161372, 762519285368554464, 3787518490526088192], [(1, 0, 1), (1, 2, 3), (1, 1, 4), (0, 0, 7), (1, 6, 8), (0, 5, 9)], 10⟩,
  ⟨107638506, 2, [3355332243, 1182920740793070957, 17118227858409404814, 9984834212626285040, 3786962137642040832], [(1, 2, 3), (0, 1, 5), (1, 0, 6)], 7⟩,
  ⟨107900640, 3, [2596405663755852659, 4902275486954382748, 11002722746390644255, 708760863334860768, 1362215742011340800], [(1, 0, 1), (1, 2, 4), (1, 3, 6), (0, 5, 7)], 8⟩,
  ⟨107900648, 5, [47292356822478191, 2305861230606766739, 15656310042646176540, 9967454713390662624, 1465332340552236032], [(1, 2, 4), (1, 3, 5), (0, 0, 6), (1, 0, 6), (0, 1, 8), (1, 7, 9)], 10⟩,
  ⟨107900650, 3, [1744786067, 47573831122464109, 17962098633533698446, 14578928046077690352, 1465070656717651456], [(1, 2, 3), (1, 4, 5), (0, 1, 6), (1, 0, 7)], 8⟩,
  ⟨107900654, 0, [], [(1, 0, 1)], 5⟩,
  ⟨375941248, 8, [5262621483409719039, 10525557938833739583, 2604331580805378503, 524529378357903864, 17906641976083086848], [], 0⟩,
  ⟨375941256, 8, [1157764668927999487, 2667408794181733951, 9959942901702652876, 4850097183209227248, 18195224196023319552], [], 0⟩,
  ⟨375941288, 8, [9512210054324320767, 588166507895823987, 2535741099718338460, 15086502263471867872, 9116824964201183232], [], 0⟩,
  ⟨375941352, 7, [13955712412794351, 9801040407796403827, 2812534287267034012, 15158698395923612640, 8972151224183815168], [(0, 3, 4), (0, 2, 5), (1, 2, 5), (0, 1, 7), (1, 1, 7), (1, 6, 8), (1, 0, 10), (0, 9, 11)], 12⟩,
  ⟨375941800, 8, [4612900041949770239, 11696735069607771795, 675974354699538204, 3762772607460184032, 16109076800474181632], [], 0⟩,
  ⟨375941824, 7, [9395170024366734332, 588050453618048207, 11894221067485562639, 5844553702716606448, 9117449486805760000], [(0, 0, 3), (1, 0, 3), (0, 4, 6), (0, 1, 7), (1, 1, 7), (1, 2, 8), (0, 9, 10), (1, 5, 11)], 12⟩,
  ⟨375941832, 8, [4631056328998908915, 11678436945558650015, 675903985955360540, 3762773706971811808, 16109287906706714624], [], 0⟩,
  ⟨375941864, 7, [2324183025851791855, 4624232074909097619, 10020585074167179036, 10679732088042620896, 9118654549939189760], [(0, 1, 2), (1, 1, 2), (0, 3, 6), (1, 3, 6), (0, 4, 7), (0, 0, 8), (1, 5, 9), (1, 10, 11)], 12⟩,
  ⟨375942880, 7, [11547890463411731315, 9243965428060470684, 5922380891701757471, 2095306598803965920, 7975857348134565888], [(1, 0, 1), (1, 0, 2), (1, 1, 3), (1, 2, 3), (0, 6, 7), (0, 5, 8), (0, 4, 9), (1, 10, 11)], 12⟩,
  ⟨375942888, 7, [9255060124655009135, 2306485751873949331, 4975390209180726044, 6486594412151276512, 13590733377930001408], [(1, 2, 3), (0, 3, 4), (0, 1, 5), (1, 1, 5), (0, 2, 6), (1, 0, 9), (0, 8, 10), (1, 7, 11)], 12⟩,
  ⟨375946984, 6, [9240342061465263727, 4630022102938625683, 649100025261603100, 3891251091327926752, 17908561720163696128], [(0, 1, 3), (1, 1, 3), (0, 0, 6), (1, 0, 6), (0, 2, 8), (1, 7, 9), (1, 5, 10)], 11⟩,
  ⟨376072872, 8, [17755269558783, 4148737275048971923, 16340619762042638108, 5510169262497992672, 10893890839386255360], [], 0⟩,
  ⟨376072874, 7, [4177038911, 4145903021831976405, 16326772847605479910, 5487497298366136824, 10899535732075396608], [(1, 3, 4), (0, 2, 5), (0, 1, 6), (1, 1, 6), (0, 3, 8), (0, 4, 9), (1, 0, 10), (1, 7, 11)], 12⟩,
  ⟨376072896, 7, [2360072417353006076, 4920856344016872655, 12331281337916032783, 15076932937284585456, 2168289707039913984], [(0, 1, 2), (1, 1, 2), (0, 0, 3), (0, 3, 6), (1, 5, 7), (1, 0, 8), (0, 4, 10), (1, 9, 11)], 12⟩,
  ⟨376072904, 8, [2342031446283777011, 6418267765462158495, 11728933743615250204, 14733542398864396256, 1670659540019834880], [], 0⟩,
  ⟨376072936, 8, [36037752978045423, 5209717620296492691, 12907673911837181724, 15309432504612423648, 3322513033011394560], [], 0⟩,
  ⟨376072938, 5, [1022905971, 5244886680808437165, 13043595822661646798, 15156514832549134832, 3108466706331729408], [(0, 1, 2), (1, 1, 2), (0, 3, 4), (1, 0, 5), (0, 6, 7), (1, 8, 9)], 10⟩,
  ⟨376073440, 7, [5226519250748438419, 4657496847221705212, 12845686753507872287, 11337828829582856160, 2825903213184544768], [(1, 0, 1), (0, 1, 3), (0, 0, 4), (0, 3, 4), (1, 6, 7), (1, 5, 8), (0, 2, 10), (1, 9, 11)], 12⟩,
  ⟨376073448, 7, [1207538118950288271, 578888691038659827, 16366439525169350428, 13003589495398729696, 5628918992178509824], [(1, 0, 1), (1, 1, 4), (0, 2, 5), (1, 2, 5), (0, 3, 8), (1, 0, 9), (0, 6, 10), (1, 7, 11)], 12⟩,
  ⟨376073952, 6, [1188995592265988979, 5803276887171753372, 12421638104025368095, 2824889738274277344, 14582602816909473792], [(1, 0, 1), (0, 2, 3), (1, 2, 3), (1, 0, 6), (0, 5, 7), (0, 4, 8), (1, 9, 10)], 11⟩,
  ⟨376073960, 7, [54047752906161519, 4621344759454552723, 13337589555463250716, 3318312073965798368, 15291963738712701952], [(1, 0, 1), (0, 2, 3), (1, 2, 3), (1, 1, 4), (1, 0, 6), (0, 5, 7), (0, 8, 9), (1, 10, 11)], 12⟩,
  ⟨376073962, 5, [519589523, 4677151103431849325, 13404447017779214734, 3243508518271566320, 15075234603663359488], [(0, 1, 3), (0, 3, 4), (1, 0, 5), (1, 1, 6), (0, 2, 8), (1, 7, 9)], 10⟩,
  ⟨376077504, 5, [2477638179218718412, 4659308435096547583, 11822163473724457743, 1947244576542426096, 15861018181094079488], [(0, 1, 2), (1, 1, 2), (0, 0, 4), (0, 3, 6), (1, 5, 7), (1, 8, 9)], 10⟩,
  ⟨376077512, 6, [2901530445018365587, 5805456746446266623, 11557014105485461276, 1084246833099442144, 15437125661893851136], [(1, 0, 3), (1, 1, 3), (0, 0, 4), (0, 2, 6), (1, 1, 7), (0, 5, 9), (1, 8, 10)], 11⟩,
  ⟨376077544, 6, [1180231746594225807, 5225389646722945267, 11605953299623240476, 1597373516601033696, 17014309121205206016], [(0, 1, 2), (1, 0, 5), (1, 3, 6), (0, 4, 6), (1, 1, 8), (1, 2, 9), (0, 7, 10)], 11⟩,
  ⟨376078056, 7, [31527557752462959, 11567821729228875923, 5837880116039151900, 1009510279100727776, 8651410486266953216], [(1, 0, 2), (0, 1, 3), (1, 2, 4), (1, 5, 6), (0, 0, 7), (1, 3, 9), (1, 1, 10), (0, 8, 11)], 12⟩,
  ⟨376078058, 4, [2625513235, 2358278881426332269, 15294528396555525262, 792809799940169968, 8218505270519791360], [(0, 2, 3), (1, 2, 3), (1, 0, 5), (0, 1, 6), (1, 7, 8)], 9⟩,
  ⟨376336096, 6, [5206241647343623027, 9817954480162170268, 3790207943160989215, 1273962616560945120, 2753828026872494080], [(1, 0, 1), (0, 2, 3), (1, 2, 3), (1, 5, 6), (0, 5, 7), (1, 4, 9), (0, 8, 10)], 11⟩,
  ⟨376336104, 8, [63054955114704239, 4611704241837396627, 13336956236696806172, 1304780827993801696, 3174448399140256768], [], 0⟩,
  ⟨376336106, 6, [3489157779, 65306753450945901, 17947743410793689486, 10526532805297947120, 3172497865444949504], [(0, 3, 4), (1, 3, 4), (0, 2, 5), (1, 2, 6), (0, 1, 8), (1, 0, 9), (1, 7, 10)], 11⟩,
  ⟨376336110, 3, [1694205269, 2616461994, 13590934807593382707, 16801061301410364476, 6215653306153336768], [(0, 3, 4), (0, 2, 5), (1, 0, 6), (1, 1, 7)], 8⟩,
  ⟨376339112, 7, [4665738173138229503, 10963070542322443923, 3472771299641771804, 940694594937292768, 2745876358853818368], [(0, 2, 3), (1, 2, 3), (1, 0, 4), (1, 0, 5), (1, 4, 6), (0, 1, 7), (0, 8, 9), (1, 10, 11)], 12⟩,
  ⟨376339114, 3, [4277703199, 6388678871648267669, 12714911510288429542, 793620174325907960, 2668059522824142336], [(0, 2, 3), (0, 1, 4), (1, 5, 6), (1, 0, 7)], 8⟩,
  ⟨376339136, 6, [2630546783977846012, 5228899920067741903, 10684514185742061327, 736350221427544048, 1400091718589607936], [(1, 0, 1), (0, 0, 3), (1, 1, 3), (0, 4, 5), (0, 2, 7), (1, 6, 8), (1, 9, 10)], 11⟩,
  ⟨376339144, 5, [5242271543874214643, 10665689979739251871, 2905317746658101020, 1526162546426251232, 2466723550636013568], [(1, 0, 1), (1, 0, 2), (1, 1, 3), (0, 4, 5), (0, 6, 7), (1, 8, 9)], 10⟩,
  ⟨376339176, 6, [63054955114704111, 5769413020035011219, 12178965983522480924, 1304780278237987808, 3174729874116967424], [(1, 0, 1), (1, 0, 2), (1, 1, 3), (1, 2, 4), (0, 6, 7), (0, 5, 8), (1, 9, 10)], 11⟩,
  ⟨376339178, 4, [3489157683, 10428231333027360045, 7584677818851013070, 10526532667858993648, 3172638602933304832], [(1, 1, 3), (0, 1, 4), (0, 2, 5), (1, 0, 7), (1, 6, 8)], 9⟩,
  ⟨376340192, 5, [2904862655803125107, 5228733683355267484, 10386639993039536671, 219269281799406560, 1454601107057671168], [(1, 0, 1), (1, 2, 4), (1, 2, 5), (0, 5, 6), (1, 3, 8), (0, 7, 9)], 10⟩,
  ⟨376340200, 7, [51793757422245487, 2323866832959219859, 5838126404355436828, 9656491934401937888, 10954992899582066176], [(0, 2, 3), (1, 2, 4), (1, 3, 6), (0, 1, 7), (1, 1, 7), (1, 5, 8), (1, 0, 10), (0, 9, 11)], 12⟩,
  ⟨376340202, 5, [1857956115, 61363905826936429, 3613180520360155278, 14195733400407630064, 15566125863526334208], [(0, 2, 3), (1, 3, 4), (1, 0, 5), (1, 2, 6), (0, 1, 8), (1, 7, 9)], 10⟩,
  ⟨376340206, 2, [299812165, 787286666, 5239748035897340723, 12900609704123186236, 18177301877379579840], [(0, 2, 3), (1, 1, 5), (1, 0, 6)], 7⟩,
  ⟨377388712, 5, [2373401564627635327, 5765824213807354515, 10377528400303776540, 219410019278095328, 867936886994500608], [(1, 1, 2), (0, 0, 5), (1, 0, 5), (1, 3, 6), (1, 4, 8), (0, 7, 9)], 10⟩,
  ⟨377388714, 3, [2130592271, 12706384174560619829, 15178310822769275334, 290975480880415224, 651273722510048768], [(1, 1, 2), (1, 3, 4), (0, 5, 6), (1, 0, 7)], 8⟩,
  ⟨377388776, 7, [30683132016404079, 2346384832972802195, 4683762340499919132, 9656527118768464352, 10953567932786998784], [(0, 1, 2), (1, 1, 2), (1, 3, 4), (1, 0, 5), (0, 6, 8), (1, 6, 8), (0, 7, 10), (1, 9, 11)], 12⟩,
  ⟨377388778, 5, [3161428243, 51090069979997805, 2614348973088524430, 14484262843716628720, 5909414303972228864], [(1, 3, 4), (0, 1, 5), (1, 1, 5), (0, 2, 7), (1, 0, 8), (1, 6, 9)], 10⟩,
  ⟨377388782, 3, [1136108613, 2631583882, 66675569989554995, 17654985943554137148, 4184159338793803712], [(1, 3, 4), (0, 2, 5), (1, 1, 6), (1, 0, 7)], 8⟩,
  ⟨377388798, 1, [2427905609, 635127954, 1257083172, 18226626001411105223, 9155296843600364024], [(1, 0, 1), (1, 2, 5)], 6⟩,
  ⟨394165992, 8, [12879841345783407, 4634776393087371411, 9331477157552804124, 432381024130015712, 4035229665126530560], [], 0⟩,
  ⟨394165994, 7, [4163756307, 24455499765696109, 5226718232472930446, 10457376272784003312, 2738194071116586752], [(0, 1, 4), (1, 1, 4), (0, 2, 6), (1, 2, 6), (1, 0, 7), (0, 3, 8), (1, 5, 9), (1, 10, 11)], 12⟩,
  ⟨394165998, 5, [2794907717, 1487630474, 57905865244386099, 7651690724306568252, 10737147487434180544], [(1, 0, 1), (0, 2, 3), (1, 2, 3), (0, 4, 7), (1, 5, 8), (1, 6, 9)], 10⟩,
  ⟨394166014, 3, [3383941385, 1389718034, 2766779428, 71564219200190663, 18375179852095406328], [(1, 0, 1), (0, 3, 4), (1, 5, 6), (1, 2, 7)], 8⟩,
  ⟨394166270, 2, [292735761, 582309154, 1155114564, 2297313416, 18446744069666258703], [(1, 2, 3), (1, 1, 5), (1, 0, 6)], 7⟩,
  ⟨394231806, 0, [], [(2, 0, 0)], 5⟩]

noncomputable def tree513 : Tr :=
  (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf 0 18056 .lf) 37748736 1837265 .lf) 37765120 2887892 (.nd (.nd .lf 38297600 14960264 .lf) 39864320 14956680 .lf)) 69206016 1836817 (.nd (.nd (.nd .lf 69222400 2889236 .lf) 69754880 14959816 .lf) 71311360 2896404 (.nd .lf 73410560 14952648 .lf))) 102776832 4984995 (.nd (.nd (.nd (.nd .lf 102776960 14955784 .lf) 104865792 4981411 .lf) 104865920 14952200 (.nd (.nd .lf 106954752 3934417 .lf) 106971136 5768284 .lf)) 106979328 6824483 (.nd (.nd (.nd .lf 107503616 17302627 .lf) 268435456 270883 .lf) 268959744 1836705 (.nd .lf 268976128 2889348 .lf)))) 271075328 14959704 (.nd (.nd (.nd (.nd (.nd .lf 272631808 2896516 .lf) 273164288 14952536 .lf) 302530560 4985107 (.nd (.nd .lf 302530688 14959256 .lf) 306184192 2098275 .lf)) 306186240 4981523 (.nd (.nd (.nd .lf 306186368 14948504 .lf) 306200576 3149980 .lf) 306708480 3934361 (.nd .lf 306724864 5768396 .lf))) 306733056 15205475 (.nd (.nd (.nd (.nd .lf 308299776 15212643 .lf) 308824064 17302795 .lf) 335544320 528596 (.nd .lf 335544448 2896964 .lf)) 336076800 4985114 (.nd (.nd (.nd .lf 336076928 14951192 .lf) 337641472 2097827 .lf) 337643520 4981530 (.nd .lf 337643648 14947608 .lf))))) 337657856 3150876 (.nd (.nd (.nd (.nd (.nd (.nd .lf 338165760 3933465 .lf) 338182144 5768844 .lf) 338190336 15205027 (.nd (.nd .lf 339738624 788108 .lf) 339746816 3154460 .lf)) 339755008 1061956 (.nd (.nd (.nd .lf 340271104 9438307 .lf) 340287488 14169156 .lf) 340553728 14693444 (.nd .lf 341837824 9438475 .lf))) 341846016 15208611 (.nd (.nd (.nd (.nd .lf 341854208 14165572 .lf) 342370304 17302809 .lf) 342386688 23344196 (.nd (.nd .lf 342652928 24130628 .lf) 342903808 14689860 .lf)) 343436288 24127044 (.nd (.nd (.nd .lf 343702528 24654916 .lf) 369098752 1315098 .lf) 369098880 9191633 (.nd .lf 371212288 5247139 .lf)))) 371212416 15213091 (.nd (.nd (.nd (.nd (.nd .lf 371736576 9700052 .lf) 371736704 17303691 .lf) 373293056 2360020 (.nd (.nd .lf 373293184 9439371 .lf) 373301248 5243555 .lf)) 373301376 15209507 (.nd (.nd (.nd .lf 373309440 3412180 .lf) 373309568 14164676 .lf) 373825536 9700066 (.nd .lf 373825664 17303705 .lf))) 373841920 15732948 (.nd (.nd (.nd (.nd .lf 373842048 23343748 .lf) 374108160 16781524 .lf) 374108288 24130180 (.nd .lf 375390208 4195427 .lf)) 375392256 9700122 (.nd (.nd (.nd .lf 375392384 17303761 .lf) 375406592 6030428 .lf) 375408640 15729364 (.nd .lf 375408768 23336580 .lf)))))) 375414784 7086627 (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf 375914496 8128721 .lf) 375930880 10225292 .lf) 375939072 17564771 (.nd (.nd .lf 375941120 24908058 .lf) 375941248 33048200 .lf)) 375943168 18351203 (.nd (.nd (.nd .lf 376061952 12846732 .lf) 376184832 12846753 .lf) 376201216 19399772 (.nd .lf 376205312 20186204 .lf))) 376207360 27005140 (.nd (.nd (.nd (.nd .lf 376207488 34354244 .lf) 376332288 21234787 .lf) 376336384 22283363 (.nd (.nd .lf 376338432 29360803 .lf) 376338560 36439139 .lf)) 376339136 41698952 (.nd (.nd (.nd .lf 376339616 41698504 .lf) 376440832 12321562 .lf) 376457216 16257180 (.nd .lf 376458240 16777940 .lf)))) 376458368 24123012 (.nd (.nd (.nd (.nd (.nd .lf 376465408 18358371 .lf) 376965120 12846865 .lf) 376981504 19399884 (.nd (.nd .lf 376989696 25428643 .lf) 376990720 27001556 .lf)) 376990848 34350660 (.nd (.nd (.nd .lf 376993792 25956515 .lf) 377112576 21234955 .lf) 377121792 29360915 (.nd .lf 377121920 36439307 .lf))) 377122496 41695368 (.nd (.nd (.nd (.nd .lf 377125888 30675107 .lf) 377126016 37490851 .lf) 377126024 41698392 (.nd .lf 377235456 21234969 .lf)) 377251840 26477268 (.nd (.nd (.nd .lf 377252352 29360922 .lf) 377252480 36439321 .lf) 377253536 41691336 (.nd .lf 377255936 27525788 .lf))))) 377256448 30671523 (.nd (.nd (.nd (.nd (.nd (.nd .lf 377256576 37487267 .lf) 377256584 41691224 .lf) 377256960 28053716 (.nd (.nd .lf 377257088 35140676 .lf) 377382912 28574490 .lf)) 377387008 29885091 (.nd (.nd (.nd .lf 377388032 31195860 .lf) 377388160 38011604 .lf) 377388544 31985946 (.nd .lf 377388672 40112410 .lf))) 377388736 42733780 (.nd (.nd (.nd (.nd .lf 385875968 1577242 .lf) 385876096 11813073 .lf) 387989504 5509283 (.nd (.nd .lf 387989632 15475235 .lf) 388513792 9962196 .lf)) 388513920 19138188 (.nd (.nd (.nd .lf 390070272 2622164 .lf) 390070400 12060811 .lf) 390078464 5505699 (.nd .lf 390078592 15471651 .lf)))) 390086656 3674324 (.nd (.nd (.nd (.nd (.nd .lf 390086784 14426820 .lf) 390086848 14688964 .lf) 390602752 9962210 (.nd (.nd .lf 390602880 19138209 .lf) 390619136 15995092 .lf)) 390619264 23601356 (.nd (.nd (.nd .lf 390619328 24126148 .lf) 390885376 17043668 .lf) 390885504 24387788 (.nd .lf 390885568 24654468 .lf))) 392167424 4457123 (.nd (.nd (.nd (.nd .lf 392167552 12322906 .lf) 392169472 9962266 .lf) 392169600 19138321 (.nd .lf 392183808 6292124 .lf)) 392183936 16258076 (.nd (.nd (.nd .lf 392185856 15991508 .lf) 392185984 23594188 .lf) 392186048 24122564 (.nd .lf 392192000 7344291 .lf))))))) 392192128 18358819 (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf 392691712 8389402 .lf) 392691840 12847313 .lf) 392708096 10486484 (.nd (.nd .lf 392708224 19400332 .lf) 392716288 17826467 .lf)) 392716416 25429091 (.nd (.nd (.nd .lf 392718336 25170202 .lf) 392718464 33296666 .lf) 392718528 34349764 (.nd .lf 392720384 18612899 .lf))) 392720512 25957411 (.nd (.nd (.nd (.nd .lf 392839168 13107924 .lf) 392839296 21235851 .lf) 392849600 36440203 (.nd (.nd .lf 392850656 41694472 .lf) 392853696 37491747 .lf)) 392853704 41697944 (.nd (.nd (.nd .lf 392962048 13107938 .lf) 392962176 21235865 .lf) 392978432 19661468 (.nd .lf 392978560 26478164 .lf)))) 392980640 36440217 (.nd (.nd (.nd (.nd (.nd .lf 392981216 41690888 .lf) 392982528 20447900 .lf) 392982656 27526236 (.nd (.nd .lf 392984576 27267284 .lf) 392984704 34607316 .lf)) 392984736 37487715 (.nd (.nd (.nd .lf 392984744 41689880 .lf) 392984768 35140228 .lf) 393109504 21496483 (.nd .lf 393109632 28575834 .lf))) 393113600 22545059 (.nd (.nd (.nd (.nd .lf 393113728 29885539 .lf) 393115648 29622947 .lf) 393115776 36700835 (.nd .lf 393115840 38012500 .lf)) 393116352 41947348 (.nd (.nd (.nd .lf 393116832 41947362 .lf) 393116896 42735124 .lf) 393216000 4719715 (.nd .lf 393218048 12583706 .lf))))) 393218176 20973777 (.nd (.nd (.nd (.nd (.nd (.nd .lf 393232384 6554716 .lf) 393234432 16519324 .lf) 393234560 23863836 (.nd (.nd .lf 393235456 17040084 .lf) 393235584 24380620 .lf)) 393235648 24647300 (.nd (.nd (.nd .lf 393240576 7603299 .lf) 393242624 18616483 .lf) 393242752 25960995 (.nd .lf 393244672 7873059 .lf))) 393740288 8651875 (.nd (.nd (.nd (.nd .lf 393742336 13107994 .lf) 393742464 21235921 .lf) 393756672 10749020 (.nd (.nd .lf 393758720 19661524 .lf) 393758848 26478220 .lf)) 393764864 18089059 (.nd (.nd (.nd .lf 393766912 25690787 .lf) 393767040 33555555 .lf) 393767048 36440273 (.nd .lf 393767616 37495331 .lf)))) 393767624 41687192 (.nd (.nd (.nd (.nd (.nd .lf 393767936 27263700 .lf) 393768064 34603732 .lf) 393768096 37494883 (.nd (.nd .lf 393768104 41686296 .lf) 393768128 35133060 .lf)) 393768960 18875491 (.nd (.nd (.nd .lf 393771008 26218659 .lf) 393771136 33825315 .lf) 393771144 38810720 (.nd .lf 393887744 13370460 .lf))) 393889792 21496595 (.nd (.nd (.nd (.nd .lf 393889920 28575946 .lf) 393899008 29623059 .lf) 393899136 36700947 (.nd .lf 393899200 38012556 .lf)) 393899712 41943764 (.nd (.nd (.nd .lf 393903104 30937251 .lf) 393903232 37752995 .lf) 393903240 41947418 (.nd .lf 393903296 39322716 .lf)))))) 393903304 42735236 (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf 394002432 8914572 .lf) 394010624 13370467 .lf) 394012672 21496602 (.nd (.nd .lf 394012800 28575953 .lf) 394018816 11011724 .lf)) 394027008 19924060 (.nd (.nd (.nd .lf 394029056 26739412 .lf) 394029184 34080396 .lf) 394029568 29623066 (.nd .lf 394029696 36700954 .lf))) 394029760 39063764 (.nd (.nd (.nd (.nd .lf 394030240 39065108 .lf) 394030752 41943778 .lf) 394030816 42742292 (.nd (.nd .lf 394031104 20710492 .lf) 394033152 27787932 .lf)) 394033280 34866268 (.nd (.nd (.nd .lf 394033288 39065220 .lf) 394033664 30933667 .lf) 394033792 37749411 (.nd .lf 394033800 41943834 .lf)))) 394033856 39329884 (.nd (.nd (.nd (.nd (.nd .lf 394033864 42742404 .lf) 394034176 28315860 .lf) 394034304 35393748 (.nd (.nd .lf 394034336 39330332 .lf) 394034344 42742852 .lf)) 394034368 35664964 (.nd (.nd (.nd .lf 394133504 11274449 .lf) 394149888 13633164 .lf) 394158080 21759075 (.nd .lf 394160128 28836634 .lf))) 394160256 35915985 (.nd (.nd (.nd (.nd .lf 394160832 41158865 .lf) 394161312 41158417 .lf) 394161888 43780305 (.nd .lf 394162176 22807651 .lf)) 394164224 30147235 (.nd (.nd (.nd .lf 394164352 36963427 .lf) 394164360 41158305 .lf) 394164928 42206307 (.nd .lf 394164936 43780249 .lf))))) 394165248 31458004 (.nd (.nd (.nd (.nd (.nd (.nd .lf 394165376 38273748 .lf) 394165408 42205859 .lf) 394165416 43779353 (.nd (.nd .lf 394165440 39585420 .lf) 394165760 32248090 .lf)) 394165888 40374554 (.nd (.nd (.nd .lf 394165952 42995924 .lf) 394165984 44311075 .lf) 394165992 45368968 (.nd .lf 394199040 11536593 .lf))) 394215424 13895308 (.nd (.nd (.nd (.nd .lf 394223616 22021219 .lf) 394225664 29098778 .lf) 394225792 36178129 (.nd (.nd .lf 394226368 41421009 .lf) 394226848 41420561 .lf)) 394227424 44042449 (.nd (.nd (.nd .lf 394227712 23069795 .lf) 394229760 30409379 .lf) 394229888 37225571 (.nd .lf 394229896 41420449 .lf)))) 394230464 42468451 (.nd (.nd (.nd (.nd (.nd .lf 394230472 44042393 .lf) 394230784 31720148 .lf) 394230912 38535892 (.nd (.nd .lf 394230944 42468003 .lf) 394230952 44041497 .lf)) 394230976 39847564 (.nd (.nd (.nd .lf 394231296 32506650 .lf) 394231424 40633114 .lf) 394231488 43254484 (.nd .lf 394231520 44565603 .lf))) 394231528 45615313 (.nd (.nd (.nd (.nd .lf 394231552 32772378 .lf) 394231680 40898842 .lf) 394231744 43520212 (.nd .lf 394231776 44830883 .lf)) 394231784 45879578 (.nd (.nd (.nd .lf 394231792 45097507 .lf) 394231800 46146083 .lf) 394231804 46412868 (.nd .lf 394231806 46679688 .lf))))))))

noncomputable def D513 : BD where
  n := 5
  e := 1
  top := 3
  smax := 8
  bc := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 28]
  bcl := [(1, 0), (2, 0), (3, 6), (4, 0), (5, 18), (6, 20), (7, 126), (8, 0), (9, 258), (10, 260), (11, 1806), (12, 272), (13, 4914), (14, 5460), (16, 0), (17, 65538), (18, 65540), (19, 458766), (20, 65552), (21, 1245234), (22, 1376340), (24, 65792), (25, 16974594), (26, 17106180), (28, 17895696)]
  cms := [36317866, 72109260, 275804400, 385908480, 394199040]
  cmF := [2863311530, 3435973836, 4042322160, 4278255360, 4294901760]
  sc := [(0, 572662306), (1, 202116108), (2, 15728880), (3, 65280), (0, 572662306), (1, 202116108), (2, 15728880), (0, 572662306), (1, 202116108), (0, 572662306)]
  tree := tree513
  canon := canon513

set_option maxRecDepth 100000 in
theorem band513 : bandP D513 := by
  unfold bandP
  decide +kernel

set_option maxRecDepth 100000 in
theorem bcl513 : bclOK D513 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem sc513 : scOK D513.n D513.sc = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem tree513ok : treeAll (nodeOK D513) D513.tree = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem cm513 : cmOK D513.n D513.cmF = true := by decide +kernel

def parts513 : List ℕ := [0, 128, 192, 160, 224, 240, 136, 200, 168, 232, 248, 204, 236, 252, 170, 234, 250, 238, 254]

set_option maxRecDepth 100000 in
theorem parts513eq : expand (D513.bcl.take 7) 0 = parts513 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cov513_0 : ((parts513.drop 0).take 8).all (genOK (goodT D513) (D513.bcl.drop 7)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cov513_1 : ((parts513.drop 8).take 11).all (genOK (goodT D513) (D513.bcl.drop 7)) = true := by
  decide +kernel

theorem cov513_end : (parts513.drop 19).all (genOK (goodT D513) (D513.bcl.drop 7)) = true := by decide +kernel

theorem cov513_1_up : (parts513.drop 8).all (genOK (goodT D513) (D513.bcl.drop 7)) = true :=
  all_chunk _ _ 8 11 cov513_1 cov513_end

theorem cov513_0_up : (parts513.drop 0).all (genOK (goodT D513) (D513.bcl.drop 7)) = true :=
  all_chunk _ _ 0 8 cov513_0 cov513_1_up

theorem cov513 : genOK (goodT D513) D513.bcl 0 = true :=
  cov_of_parts _ _ 7 _ parts513eq (all_of_drop _ _ cov513_0_up)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem can513_0 : ((D513.canon.drop 0).take 37).all (entOK D513) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem can513_1 : ((D513.canon.drop 37).take 8).all (entOK D513) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem can513_2 : ((D513.canon.drop 45).take 25).all (entOK D513) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem can513_3 : ((D513.canon.drop 70).take 40).all (entOK D513) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem can513_4 : ((D513.canon.drop 110).take 18).all (entOK D513) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem can513_5 : ((D513.canon.drop 128).take 6).all (entOK D513) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem can513_6 : ((D513.canon.drop 134).take 7).all (entOK D513) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem can513_7 : ((D513.canon.drop 141).take 20).all (entOK D513) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem can513_8 : ((D513.canon.drop 161).take 18).all (entOK D513) = true := by
  decide +kernel

theorem can513_end : (D513.canon.drop 179).all (entOK D513) = true := by decide +kernel

theorem can513_8_up : (D513.canon.drop 161).all (entOK D513) = true :=
  all_chunk _ _ 161 18 can513_8 can513_end

theorem can513_7_up : (D513.canon.drop 141).all (entOK D513) = true :=
  all_chunk _ _ 141 20 can513_7 can513_8_up

theorem can513_6_up : (D513.canon.drop 134).all (entOK D513) = true :=
  all_chunk _ _ 134 7 can513_6 can513_7_up

theorem can513_5_up : (D513.canon.drop 128).all (entOK D513) = true :=
  all_chunk _ _ 128 6 can513_5 can513_6_up

theorem can513_4_up : (D513.canon.drop 110).all (entOK D513) = true :=
  all_chunk _ _ 110 18 can513_4 can513_5_up

theorem can513_3_up : (D513.canon.drop 70).all (entOK D513) = true :=
  all_chunk _ _ 70 40 can513_3 can513_4_up

theorem can513_2_up : (D513.canon.drop 45).all (entOK D513) = true :=
  all_chunk _ _ 45 25 can513_2 can513_3_up

theorem can513_1_up : (D513.canon.drop 37).all (entOK D513) = true :=
  all_chunk _ _ 37 8 can513_1 can513_2_up

theorem can513_0_up : (D513.canon.drop 0).all (entOK D513) = true :=
  all_chunk _ _ 0 37 can513_0 can513_1_up

theorem can513 : D513.canon.all (entOK D513) = true := all_of_drop _ _ can513_0_up

theorem main513 : ∀ (s : ℕ) (f : (Fin 5 → Bool) → Bool), s ≤ 8 →
    (∀ x y : Fin 5 → Bool, 1 ≤ wt x → wt y ≤ 3 → x ≤ y → f x = true → f y = true) →
    (∃ C : Circuit, FanInTwo C ∧ C.size ≤ s ∧
      ∀ x : Fin 5 → Bool, 1 ≤ wt x → wt x ≤ 3 → C.eval (List.ofFn x) = f x) →
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧
      ∀ x : Fin 5 → Bool, 1 ≤ wt x → wt x ≤ 3 → C.eval (List.ofFn x) = f x :=
  bandMain D513 band513 bcl513 sc513 cov513 tree513ok cm513 can513

def canon602 : List Ent := [
  ⟨0, 0, [], [], 200⟩,
  ⟨8, 0, [], [(0, 0, 1)], 6⟩,
  ⟨40, 1, [252207377338597375, 594486843930546163, 9529740130695278604, 10415859192509235200, 2383850060669517824, 4763203118781431808], [(1, 1, 2), (0, 0, 6)], 7⟩,
  ⟨104, 3, [252207373108641775, 12105687424785420275, 5773737906243923996, 1768947907957882880, 6995536079096905728, 9374889137208819712], [(0, 0, 2), (1, 0, 2), (1, 1, 6), (0, 7, 8)], 9⟩,
  ⟨552, 2, [3566861994482991103, 306268425974194115, 5206408043991982092, 10088944012603097136, 1194938241950679040, 2385386078413520896], [(1, 2, 3), (1, 1, 6), (0, 0, 7)], 8⟩,
  ⟨576, 2, [9394861097957449740, 621508437433130995, 1243016872616271859, 397022140322537484, 11535062248904982528, 4619312231077642240], [(0, 1, 2), (0, 0, 3), (1, 6, 7)], 8⟩,
  ⟨584, 3, [14429544828211503091, 1405146199320494031, 2900565034811842572, 3495674161320362032, 4689731552790183936, 9374972700092530688], [(1, 0, 2), (0, 0, 3), (0, 1, 6), (1, 7, 8)], 9⟩,
  ⟨616, 4, [108097545118416879, 6052861070504894355, 12114929326883921948, 865572112147087456, 3500781251164372992, 13914601124481990656], [(1, 0, 2), (1, 2, 3), (0, 0, 7), (1, 1, 8), (0, 6, 9)], 10⟩,
  ⟨1632, 2, [15024031523829399475, 1189162799559917644, 2810292390049152911, 2387754568061747312, 4761795743897878528, 9519114276447453184], [(1, 0, 1), (1, 2, 3), (0, 6, 7)], 8⟩,
  ⟨1640, 4, [216183936204668783, 5764630144568008595, 12114929326879727644, 595355034997424352, 3536810048183336960, 13986658718519918592], [(0, 0, 1), (1, 0, 1), (1, 2, 3), (0, 7, 8), (1, 6, 9)], 10⟩,
  ⟨5736, 6, [432367713493450351, 5764652134733463187, 11538434489715835164, 54887895349264864, 3608874239291031552, 14130800294874841088], [(0, 0, 1), (1, 0, 1), (1, 3, 6), (0, 2, 7), (1, 2, 7), (1, 8, 9), (0, 10, 11)], 12⟩,
  ⟨131624, 3, [612507510875619327, 2468023181924908803, 4918425607695613964, 9657481355424301104, 16143865901627211968, 620705100205129728], [(1, 1, 2), (1, 3, 4), (1, 6, 7), (0, 0, 8)], 9⟩,
  ⟨131648, 3, [10115649452488228924, 1486234610572492739, 2972469221143904195, 4721186415829286924, 8073010337018282032, 9231921839272361984], [(0, 1, 2), (1, 3, 4), (0, 0, 7), (1, 6, 8)], 9⟩,
  ⟨131656, 4, [5206181312571785203, 1405171488087211791, 2900812974683963404, 3496557067010179120, 75022429290234048, 4764016757385986048], [(0, 1, 2), (1, 3, 4), (1, 0, 6), (1, 1, 7), (0, 8, 9)], 10⟩,
  ⟨131688, 5, [36047100036775919, 3026467407547874835, 6062337716155170844, 434109457904304224, 1732347639770907008, 6961773375542788096], [(1, 0, 1), (1, 1, 3), (1, 4, 7), (0, 0, 8), (1, 2, 9), (0, 6, 10)], 11⟩,
  ⟨132192, 4, [1747438716036087747, 14429957707776098364, 2558141388385550095, 3496495496506507312, 4686717241663160512, 9375755552371507200], [(1, 2, 3), (1, 2, 4), (0, 1, 6), (0, 0, 7), (1, 8, 9)], 10⟩,
  ⟨132200, 5, [108108952551161743, 2882347960995561075, 6062337716155170844, 326023066847412320, 1732347639770907008, 6997802172561752064], [(1, 2, 3), (1, 2, 4), (1, 0, 6), (0, 0, 7), (0, 1, 8), (1, 9, 10)], 11⟩,
  ⟨132704, 4, [5800676527257321395, 1189377206474866764, 2810342967583309327, 2388605590061842544, 147089367029514624, 4908184722019975168], [(1, 0, 1), (1, 2, 3), (0, 0, 4), (0, 6, 7), (1, 8, 9)], 10⟩,
  ⟨132712, 5, [72076446824136559, 2882348371168738451, 6062337716150976540, 308004270295613664, 1732348739282535168, 6997802172561752064], [(1, 2, 3), (0, 1, 6), (1, 1, 6), (1, 0, 7), (1, 4, 8), (0, 9, 10)], 11⟩,
  ⟨136256, 5, [1766610758555009120, 252224690415861647, 12105722059400691603, 5774107342150942748, 6991992627999408224, 9375702775813373952], [(0, 2, 3), (1, 2, 3), (0, 0, 4), (0, 1, 7), (1, 6, 8), (1, 9, 10)], 11⟩,
  ⟨136264, 6, [9835910518741172099, 3675025352424947263, 9259827756909297740, 587165739180753008, 1227953277598433664, 2458226524730425344], [(0, 2, 3), (1, 2, 3), (1, 1, 4), (0, 1, 7), (1, 0, 9), (0, 8, 10), (1, 6, 11)], 12⟩,
  ⟨136296, 6, [216217883625783055, 2882391941427133555, 5774037521015079068, 91769915530674400, 1732357535375557376, 7069912543157813248], [(0, 1, 2), (1, 1, 2), (0, 3, 7), (1, 4, 7), (1, 6, 8), (0, 0, 9), (1, 10, 11)], 12⟩,
  ⟨136808, 7, [144152732584902255, 2882392351600310419, 5774038070766698780, 55732322427077088, 1732359734398813696, 7069912543157813248], [], 0⟩,
  ⟨394848, 3, [11601352431742418355, 2378193365668790860, 5620685892215766031, 4766514989272268912, 309095808316736384, 9808206669715341312], [(1, 0, 1), (1, 2, 3), (1, 4, 7), (0, 6, 8)], 9⟩,
  ⟨394856, 5, [144134040887229295, 2305883220793638035, 6350568092294299676, 596234646447325408, 1191907987913443072, 7069859766599680000], [(0, 0, 1), (1, 0, 1), (1, 2, 4), (1, 3, 6), (1, 8, 9), (0, 7, 10)], 11⟩,
  ⟨397864, 7, [1297072517535497663, 14483675366265224707, 4684174934080061516, 9810546572128551024, 20970985281291136, 1305305020123578368], [], 0⟩,
  ⟨397888, 6, [685123579574943948, 1333158952488206083, 12177918191901670963, 5910147854269612092, 6929105235816743360, 9232027392388628480], [(1, 0, 1), (0, 0, 3), (1, 1, 3), (1, 4, 7), (0, 2, 8), (0, 6, 9), (1, 10, 11)], 12⟩,
  ⟨397896, 5, [5836709722322795955, 2738278759295745551, 1225410418716016716, 2460671980192792688, 20970985281291136, 4908184722019975168], [(1, 0, 1), (1, 0, 2), (1, 1, 3), (0, 4, 6), (0, 7, 8), (1, 9, 10)], 11⟩,
  ⟨397928, 6, [144151633073273711, 2882396199895202835, 5774037521006690460, 596181869889192160, 1191907987913443072, 7069912543157813248], [(1, 0, 1), (1, 0, 2), (1, 1, 3), (1, 2, 4), (0, 7, 8), (0, 6, 9), (1, 10, 11)], 12⟩,
  ⟨398944, 5, [7061733351054310195, 2450261956966286412, 864867643278096527, 28710589096657136, 327111306342041344, 5196520651287953408], [(1, 0, 1), (1, 2, 4), (1, 2, 6), (0, 6, 7), (0, 3, 8), (1, 9, 10)], 11⟩,
  ⟨398952, 7, [288267920711087727, 2305922803153533075, 5774038070749921564, 55732322427077088, 1227938983964052992, 7214027731233669120], [], 0⟩,
  ⟨1447464, 5, [2882375321009517375, 9511783019614106691, 9511928452819781772, 28710589096657136, 110903339872947968, 2890677642074259456], [(1, 1, 2), (0, 0, 6), (1, 0, 6), (1, 3, 7), (1, 4, 9), (0, 8, 10)], 11⟩,
  ⟨1447528, 7, [576533481335547503, 2305993171763521683, 4620993420840735004, 55732322427077088, 218991929978265088, 7502363660501647360], [], 0⟩,
  ⟨18224744, 7, [1153064600436983407, 4611976920344676499, 9232960916325273884, 55204554765246944, 506659356243672576, 14996846021655396352], [], 0⟩,
  ⟨8590066216, 4, [1468878815231, 9890036731690908675, 1316045084069953548, 2525551958220865584, 4041171975770472640, 9230762957237912320], [(1, 2, 4), (1, 5, 6), (1, 1, 7), (1, 3, 8), (0, 0, 9)], 10⟩,
  ⟨8590066218, 0, [], [], 0⟩,
  ⟨8590066240, 4, [891719688361214204, 1486374798304083715, 2972749596608036611, 4723176531875987468, 8076185724452339760, 7178163809419456], [(0, 1, 2), (1, 3, 4), (1, 5, 7), (0, 0, 8), (1, 6, 9)], 10⟩,
  ⟨8590066248, 5, [9817857435394408435, 1405246254876982287, 12124684189817864204, 3498329478680805424, 78004305899028672, 151506105237766912], [(0, 1, 2), (1, 1, 4), (1, 3, 5), (1, 7, 8), (0, 0, 9), (1, 6, 10)], 11⟩,
  ⟨8590066280, 6, [2910920376303, 10736704735330465811, 3036411346697814044, 9443081126463406176, 870638386850824576, 3466157630005708288], [(0, 1, 2), (1, 1, 3), (1, 2, 4), (1, 5, 8), (1, 7, 9), (0, 0, 10), (1, 6, 11)], 12⟩,
  ⟨8590066282, 1, [2164260839, 3026543239491514394, 6062830348897845276, 435883932232974368, 1735333088718749760, 6924927091628572800], [(0, 1, 2), (1, 0, 6)], 7⟩,
  ⟨8590066752, 4, [2035915451444756720, 2828350747482521359, 5224364692339752707, 10414301493835792396, 16218078126341095472, 149956343598416064], [(1, 2, 3), (1, 4, 5), (0, 1, 6), (0, 0, 7), (1, 8, 9)], 10⟩,
  ⟨8590066760, 5, [9529644581701844931, 3566956553555672127, 9818841180570615820, 868227296329990192, 1194897013486911680, 2385291520413532928], [(1, 2, 3), (1, 4, 5), (0, 1, 6), (1, 1, 7), (0, 0, 9), (1, 8, 10)], 11⟩,
  ⟨8590066784, 5, [1747424422384435139, 14430386517311422524, 2558290921966009359, 3498223928785764400, 4689725505477279936, 9374948510836720384], [(1, 2, 3), (1, 4, 5), (0, 1, 6), (1, 2, 7), (0, 0, 9), (1, 8, 10)], 11⟩,
  ⟨8590066792, 6, [9259421196327583631, 1441257652904294515, 3036411346697814044, 9407052329444442208, 870638386850824576, 3466157630005708288], [(1, 2, 3), (1, 1, 4), (0, 1, 6), (1, 5, 7), (1, 2, 9), (0, 0, 10), (1, 8, 11)], 12⟩,
  ⟨8590067296, 5, [10412342753401569203, 10413184651008081996, 2810492501163767823, 2390320828201566320, 150097630843634048, 295693861081056768], [(1, 0, 1), (1, 2, 3), (1, 4, 5), (0, 0, 8), (1, 7, 9), (0, 6, 10)], 11⟩,
  ⟨8590067304, 6, [5659703639919, 1441258062003335315, 12259783383548395548, 9389020338753110240, 870639486362452736, 3466162028052220928], [(1, 0, 1), (1, 2, 3), (1, 4, 5), (0, 6, 7), (1, 1, 8), (0, 0, 10), (1, 9, 11)], 12⟩,
  ⟨8590067306, 2, [2181037863, 2882414032629817562, 6062830348889456668, 309763901213114592, 1735338311398981888, 6924937536989037056], [(1, 2, 3), (0, 1, 6), (1, 0, 7)], 8⟩,
  ⟨8590070848, 6, [1765706410241819104, 252293959647755791, 12105860597864791571, 5775585085779017756, 6994706222697414752, 9373328930209005952], [(0, 1, 2), (1, 1, 2), (1, 4, 5), (0, 3, 7), (0, 0, 8), (1, 9, 10), (1, 6, 11)], 12⟩,
  ⟨8590070856, 7, [9835917115810447235, 3675148497726732351, 9260263163513995340, 588880977320476784, 1230961541412553088, 2457421682218894848], [], 0⟩,
  ⟨8590070888, 7, [9295470334324244239, 1441363206003814515, 2892155970889384092, 9316857191598915808, 870674670734541568, 3466232396796398592], [], 0⟩,
  ⟨8590071400, 7, [11155122683503, 1441363617250336915, 2892156520641003804, 57421173361476064, 870676869757797888, 3466241192889423872], [], 0⟩,
  ⟨8590071402, 4, [2212494887, 2882523983767453914, 5783467534001045788, 48414385339367904, 1735383391375720960, 6925027696942515200], [(0, 2, 3), (1, 2, 3), (0, 1, 7), (1, 6, 8), (1, 0, 9)], 10⟩,
  ⟨8590198368, 5, [5800726555035303475, 1189531687859651020, 2810703607396300815, 2390320828201566320, 4761642911782666624, 295834598569412096], [(1, 2, 3), (1, 4, 6), (1, 5, 6), (0, 1, 7), (0, 0, 8), (1, 9, 10)], 11⟩,
  ⟨8590198376, 6, [72097338617756783, 1152993600975434643, 12403898571624251420, 9533135526828966112, 654466704248668928, 3466162028052220928], [(1, 0, 1), (1, 2, 3), (1, 0, 4), (1, 1, 5), (0, 8, 9), (1, 7, 10), (0, 6, 11)], 12⟩,
  ⟨8590200832, 4, [2162575067828977712, 2478392684707807244, 4944998024880357315, 9889999348295565251, 1263849068102123532, 16144384459034066992], [(0, 2, 3), (0, 1, 4), (0, 0, 5), (1, 7, 8), (1, 6, 9)], 10⟩,
  ⟨8590200840, 5, [1198003959541825475, 10178227598405959475, 2622508972295290892, 5299074334226087948, 8075833882878935088, 9231324254702665920], [(0, 2, 3), (1, 0, 4), (0, 0, 5), (0, 1, 7), (1, 6, 9), (1, 8, 10)], 11⟩,
  ⟨8590200872, 6, [684636225308720911, 1459351282837945539, 7224627128551014460, 1768841669761564720, 2383882498411069632, 4619147304333476608], [(0, 2, 3), (0, 1, 4), (1, 2, 5), (1, 6, 7), (1, 1, 8), (0, 0, 10), (1, 9, 11)], 12⟩,
  ⟨8590200936, 6, [9331548609369603599, 1441328430727625107, 2892155561794535548, 9551061964404031584, 654500789109129600, 3466227998749885952], [(1, 1, 2), (1, 1, 3), (1, 2, 4), (1, 5, 6), (0, 7, 8), (1, 0, 10), (0, 9, 11)], 12⟩,
  ⟨8590201376, 6, [108108952549719951, 903125794356461664, 6052952329968188947, 12115668198697959452, 3535660233900425312, 13842447872932446592], [(0, 2, 3), (1, 2, 3), (0, 1, 4), (1, 0, 6), (1, 5, 7), (0, 9, 10), (1, 8, 11)], 12⟩,
  ⟨8590201384, 7, [648591004568387135, 7241982273205107075, 11566106173499441228, 4912336619629707376, 9877872825963905408, 7463484929345024], [], 0⟩,
  ⟨8590201408, 6, [342864026636518156, 666717741978352835, 6089236213682797619, 12181146452594917436, 3465027881809215680, 13842237866211541760], [(1, 1, 3), (0, 1, 4), (1, 3, 5), (0, 2, 6), (0, 0, 8), (1, 9, 10), (1, 7, 11)], 12⟩,
  ⟨8590201416, 6, [12141794829366263347, 1369270784170916239, 9836723915817418828, 1237399323661828208, 2311825451981472128, 151578673005200896], [(1, 0, 2), (0, 0, 5), (0, 3, 6), (1, 4, 6), (1, 7, 8), (0, 1, 9), (1, 10, 11)], 12⟩,
  ⟨8590201440, 7, [2918387608139398707, 10989645674900029836, 216384209460394063, 10388960057083297904, 2383636755414778240, 151578673005200896], [], 0⟩,
  ⟨8590201448, 7, [72132522989845615, 10664701017338213139, 2892155970889384092, 9533029973712699616, 654501888620757760, 3466232396796398592], [], 0⟩,
  ⟨8590202464, 7, [12754304169830906931, 10448950664744797004, 432768369528402063, 30399439091532016, 2455801002080600832, 295838996615924736], [], 0⟩,
  ⟨8590202472, 7, [9367566551954225263, 1153065069197715091, 2892156520641003804, 57421173361476064, 9949933718536717824, 3466241192889423872], [], 0⟩,
  ⟨8590329440, 5, [2377940810321493427, 2378501231072117324, 5620984959377600527, 4768256615691059312, 312016111200633728, 584069372767636480], [(1, 2, 3), (1, 4, 6), (0, 1, 7), (1, 5, 7), (1, 0, 8), (0, 9, 10)], 11⟩,
  ⟨8590329448, 6, [10057758538607, 1152996899517654163, 12403898571615862812, 9533135526828966112, 618402722866005760, 3466170824145246208], [(1, 2, 3), (1, 4, 6), (1, 0, 7), (1, 5, 7), (0, 1, 8), (0, 0, 9), (1, 10, 11)], 12⟩,
  ⟨8590329450, 3, [2214590759, 2305933489091921626, 6351060725024391196, 597994277364826336, 1194866773695923968, 6924961726244849664], [(1, 3, 4), (1, 2, 6), (0, 1, 7), (1, 0, 8)], 9⟩,
  ⟨8590332456, 7, [5038124563903, 3819300982232248835, 5837545039800238156, 11829900831642878064, 13858984527819441024, 7467882975857664], [], 0⟩,
  ⟨8590332458, 3, [268435023, 7638356215025688962, 11674218729515974708, 5200602214477594680, 9247298784265765312, 7478878092132864], [(0, 2, 3), (0, 1, 4), (1, 6, 7), (1, 0, 8)], 9⟩,
  ⟨8590332480, 7, [684602411064231628, 1333436029417552131, 12178472345761216563, 5912170955665047612, 6932307013677351360, 9230976259272476160], [], 0⟩,
  ⟨8590332488, 7, [10448391341629832627, 2738401904597135887, 10449231057388765260, 2462413606611583088, 23926472537277312, 295698259127569408], [], 0⟩,
  ⟨8590332520, 7, [10057758538607, 10664739500252521491, 2892155970880995484, 9533065158084788448, 618402722866005760, 3466241192889423872], [], 0⟩,
  ⟨8590332522, 4, [2214590759, 2882534704005826074, 5774459510110486748, 597923908620648672, 1194866773695923968, 6925032094989027328], [(0, 2, 3), (1, 2, 4), (1, 0, 6), (0, 1, 7), (1, 8, 9)], 10⟩,
  ⟨8590332992, 7, [901337988448912992, 108245291992349071, 6053225008851974163, 12118623685954109468, 3464465756489515488, 13914297659272726016], [], 0⟩,
  ⟨8590333000, 7, [14483686906838187395, 1297179724217315903, 4684623534824292428, 9812288198547341424, 23926472537277312, 1304504575658560512], [], 0⟩,
  ⟨8590333024, 7, [3530932613073206659, 5837265538464481852, 432768096795881551, 2318298418535727216, 167900923124777856, 4907525015043312640], [], 0⟩,
  ⟨8590333032, 7, [9367567510805936911, 1153066859129267315, 2892155970880995484, 9388949970008932576, 618402722866005760, 3466241192889423872], [], 0⟩,
  ⟨8590333536, 7, [11673410572314868531, 11673968246429713484, 865113933881794703, 30399438957314288, 330031609225938688, 584078168860661760], [], 0⟩,
  ⟨8590333544, 7, [19951232480879, 1153071668430686355, 2892156520624226588, 57421173361476064, 654433718916615680, 3466258785075474432], [], 0⟩,
  ⟨8590333546, 5, [2279600679, 2306023648995085530, 5783467533967491356, 48414385339367904, 1230901068273028608, 6925076075454140416], [(0, 2, 3), (1, 3, 4), (1, 0, 6), (1, 2, 7), (0, 1, 9), (1, 8, 10)], 11⟩,
  ⟨8591250432, 4, [1226409013517746560, 12718248987754036787, 2342725319445905484, 5116282733819330063, 4768221431453188208, 9514629368518803840], [(1, 1, 2), (1, 3, 4), (0, 0, 5), (0, 6, 7), (1, 8, 9)], 10⟩,
  ⟨8591250440, 5, [2954592257291976195, 1333382449762662607, 1767716802762637616, 16214718053228609596, 4625901054510236096, 9375654397301753344], [(1, 1, 2), (1, 3, 4), (1, 1, 5), (0, 6, 7), (0, 0, 8), (1, 9, 10)], 11⟩,
  ⟨8591250472, 5, [2738404099321232399, 5836982405501415859, 1225579743510921804, 2462413606611583088, 312016111200633728, 4619294638891600896], [(1, 0, 4), (0, 0, 5), (1, 3, 6), (1, 1, 7), (1, 2, 9), (0, 8, 10)], 11⟩,
  ⟨8591250496, 6, [1802733976135140096, 216216921552452719, 5188235362960440467, 12692128950997188636, 2327516857303302368, 13982095745265697536], [(0, 1, 2), (1, 1, 2), (1, 3, 4), (0, 0, 5), (0, 7, 8), (1, 6, 10), (1, 9, 11)], 12⟩,
  ⟨8591250504, 7, [14483827094569745411, 1297318812435083711, 4684344258874966604, 9812288198547341424, 23785735048921984, 1304645313146915840], [], 0⟩,
  ⟨8591250536, 7, [9655937525000435727, 1153204298008355699, 2315418141655696540, 9388949970008932576, 330031609225938688, 3466381930377779200], [], 0⟩,
  ⟨8591250952, 6, [216353123554819087, 2882656234386878867, 650878037885715040, 5775303885676478588, 1320259477778203520, 6925700598058716160], [(1, 1, 2), (1, 3, 4), (1, 1, 5), (0, 6, 7), (1, 3, 8), (0, 0, 10), (1, 9, 11)], 12⟩,
  ⟨8591250984, 6, [1441301505055389759, 4756154436964967235, 4756439507493061772, 9253771475946307824, 10706325150687561472, 7617416557238272], [(1, 1, 2), (1, 3, 4), (1, 3, 5), (1, 0, 7), (0, 0, 8), (1, 6, 10), (0, 9, 11)], 12⟩,
  ⟨8591251008, 7, [793306452772916236, 2954537902267298227, 144469516441743939, 5776992598097789052, 1177129452120834944, 6924715435640228864], [], 0⟩,
  ⟨8591251016, 7, [3603099678176835635, 288513254629827407, 1297674993672520844, 9253771475946307824, 11571016279142696704, 295847792708950016], [], 0⟩,
  ⟨8591251048, 7, [9511760904917610607, 1153205806619018899, 2315423089453828380, 57421173361476064, 9589434642131324416, 3466399522563829760], [], 0⟩,
  ⟨8591382056, 6, [18782128960319, 11817872320236733507, 2594786453137524876, 4642085457518919920, 4725404108067966720, 9231007045598064640], [(1, 1, 2), (1, 3, 4), (1, 0, 6), (1, 5, 6), (0, 0, 9), (1, 7, 10), (0, 8, 11)], 12⟩,
  ⟨8591382058, 3, [534769935, 5188606447692383794, 5206873945036425412, 9262779259176091896, 9310071827242946304, 7687785301413888], [(1, 1, 2), (1, 3, 4), (0, 6, 7), (1, 0, 8)], 9⟩,
  ⟨8591382080, 7, [1585487538214934924, 5909076831033877043, 288938745118581827, 11541600121123504252, 2365516803801614208, 13842675471839401984], [], 0⟩,
  ⟨8591382088, 7, [2594232888373146419, 576746929441195087, 2594786453271742604, 9253771475812090096, 9337090126495354624, 584095761046712320], [], 0⟩,
  ⟨8591382120, 7, [37543452075631, 1153212405851981971, 2315431885530075420, 57421173361476064, 221806679745895936, 3466434706935930880], [], 0⟩,
  ⟨8591382122, 5, [2409620007, 2306199570754899162, 4648296545016484124, 84443182358331872, 167770081241079296, 6925304773872721920], [(1, 3, 4), (0, 2, 6), (1, 2, 6), (0, 1, 8), (1, 0, 9), (1, 7, 10)], 11⟩,
  ⟨8608027712, 7, [3604342052362388992, 432433684190066799, 5764784076127008915, 11539067808413581596, 57421170140250592, 14126318685481076224], [], 0⟩,
  ⟨8608027720, 7, [10520910111134971907, 2594636980622975423, 9368686005187773004, 1164325780820853872, 58829369657788288, 2602535226852775936], [], 0⟩,
  ⟨8608027752, 7, [865130954816483343, 2306407277457556339, 4621824101879907484, 308646385103145184, 689334417013870336, 6926008461314502656], [], 0⟩,
  ⟨8608028264, 7, [576777572915863663, 2306408787142215315, 4621829049661262108, 56312864600232416, 797423007119187456, 6926043645686603776], [], 0⟩,
  ⟨8608159336, 7, [72728965006959, 2306415384227678355, 4621837845703954716, 56330456819835360, 508911156057882112, 6926114014430806016], [], 0⟩,
  ⟨8608159338, 7, [522175015, 4612394425635704026, 9296574312429654300, 155410058722157024, 346788166437453312, 13843854148304388096], [], 0⟩,
  ⟨25770198624, 4, [4755876599824379315, 4755891659049275980, 11241969875805265935, 9524128190670045296, 600387224840700800, 1196277447121705984], [(1, 0, 1), (1, 3, 4), (1, 2, 5), (1, 7, 8), (0, 6, 9)], 10⟩,
  ⟨25770198632, 6, [10057775307631, 40210521941139, 13268589700054220828, 9821365902980677856, 1194863475169429248, 2385236544848934912], [(0, 0, 1), (1, 0, 1), (1, 2, 4), (1, 5, 8), (1, 3, 9), (0, 7, 10), (1, 6, 11)], 12⟩,
  ⟨25770198634, 4, [2281687335, 90479827891930, 8080442981901107228, 1174455029668249824, 2347788278302770944, 4691105942324918272], [(1, 3, 4), (1, 2, 5), (1, 6, 7), (0, 1, 8), (1, 0, 9)], 10⟩,
  ⟨25770198638, 0, [], [(1, 0, 1)], 6⟩,
  ⟨25770201632, 7, [72095136374322799, 937426571415783808, 6053330561968238611, 12118623685949915164, 3464536125233693152, 13860113726260121088], [], 0⟩,
  ⟨25770201640, 7, [5038250388927, 7638335874064773635, 11674245341135437900, 5200672548864131184, 9247298509392053120, 43355942514859008], [], 0⟩,
  ⟨25770201642, 4, [536867407, 15276443590868389250, 4900866462383800372, 10388819353885474872, 23926747410989504, 43358141529722368], [(0, 2, 3), (1, 4, 5), (0, 1, 7), (1, 0, 8), (1, 6, 9)], 10⟩,
  ⟨25770201664, 7, [1369202331045594828, 2666316801169946883, 5909637586254819379, 11820964035515121724, 13849976778806788544, 25337145954668032], [], 0⟩,
  ⟨25770201672, 6, [10520484120039845299, 2594233939963146767, 10521323835790393420, 2606599163431616624, 23926472537277312, 43355942514859008], [(1, 0, 1), (1, 0, 2), (1, 1, 3), (1, 4, 5), (0, 7, 8), (0, 6, 9), (1, 10, 11)], 12⟩,
  ⟨25770201696, 6, [2450033588731506099, 7062297343068082700, 865113661149274191, 4624634008824447088, 312016111200633728, 619535219841571840], [(1, 0, 1), (1, 0, 2), (1, 2, 5), (0, 3, 7), (1, 4, 8), (0, 6, 10), (1, 9, 11)], 12⟩,
  ⟨25770201704, 7, [10057775307631, 9800013187408520211, 3468616723167641756, 9821365902980677856, 1194863475169429248, 2385236544848934912], [], 0⟩,
  ⟨25770201706, 5, [2281687335, 1153152447045219866, 6927381014683779292, 1174455029668249824, 2347788278302770944, 4691105942324918272], [(0, 2, 3), (1, 4, 5), (1, 0, 6), (1, 2, 7), (0, 1, 9), (1, 8, 10)], 11⟩,
  ⟨25770202720, 6, [4900067102299249459, 4900097009221903436, 1730227275053645967, 30399438688878832, 618402722866005760, 1232315040242087936], [(1, 0, 1), (0, 2, 3), (1, 4, 5), (1, 2, 8), (1, 3, 9), (0, 6, 10), (1, 7, 11)], 12⟩,
  ⟨25770202728, 7, [19951266018927, 79795046107283, 3468617272894095644, 57421173361476064, 1230894471220039168, 2457311731089698816], [], 0⟩,
  ⟨25770202730, 6, [2413793831, 180639680720090, 6936389038507229468, 48414385339367904, 2383822572879875584, 4763207516827971584], [(0, 2, 3), (1, 2, 4), (1, 3, 5), (1, 0, 6), (1, 7, 8), (0, 1, 10), (1, 9, 11)], 12⟩,
  ⟨25770202734, 2, [1145042197, 3149957674, 3477641256870543564, 48414455130489072, 1230928556063720192, 2457360109567740928], [(1, 0, 1), (0, 2, 3), (1, 6, 7)], 8⟩,
  ⟨25770988544, 7, [8143723159515824944, 10412520254870912003, 2345284982513860812, 5117004013447936015, 9372413728379633904, 304558123826284288], [], 0⟩,
  ⟨25770988552, 7, [5908901111167841987, 2666491645117593615, 3533180633182896432, 13981003006792826940, 9525958186577691072, 25900095908089344], [], 0⟩,
  ⟨25770988584, 7, [2594219092249669007, 5909092226349002803, 1297672521912549964, 2606599163431616624, 4635612490964665216, 43355942514859008], [], 0⟩,
  ⟨25770988648, 7, [9511753067676293903, 1153238382884544627, 2315418141638919324, 9533135526828966112, 1194863475169429248, 2385236544848934912], [], 0⟩,
  ⟨25770989056, 6, [1225087129958348483, 2379633450887284748, 3461650804726300976, 14267826016651046975, 4770579192539513280, 9536658083984444928], [(1, 0, 1), (1, 0, 2), (1, 3, 4), (1, 3, 5), (0, 7, 8), (0, 6, 9), (1, 10, 11)], 12⟩,
  ⟨25770989064, 7, [144190526149094799, 1729822140961779731, 723041185039909472, 6928225390274936956, 3482128036404396928, 4655604910895668224], [], 0⟩,
  ⟨25770989096, 7, [9986035931967, 7206217088143319107, 2594782055082624140, 9253771475946307824, 13877000025844745984, 79393535635240960], [], 0⟩,
  ⟨25770989098, 5, [536856847, 14412029062082048050, 5197860148709820100, 21392823811834104, 9265317305943852800, 79419923897530368], [(1, 3, 4), (1, 3, 5), (0, 2, 6), (0, 1, 7), (1, 0, 8), (1, 9, 10)], 11⟩,
  ⟨25770989120, 7, [1585483140168420748, 3603249214987169843, 288936546091131459, 13847443130337198204, 6941455500178359168, 9266727979369634816], [], 0⟩,
  ⟨25770989128, 7, [2594224092280118067, 9800149752629944399, 2594782055216841868, 30399438957314288, 9841774759720781568, 79393535635240960], [], 0⟩,
  ⟨25770989160, 7, [19951266018927, 1153273978519928979, 2315423089420273948, 57421173361476064, 1230894471220039168, 2457311731089698816], [], 0⟩,
  ⟨25770989162, 6, [2413793831, 2306300725824676058, 4630268952363273500, 48414385339367904, 2383822572879875584, 4763207516827971584], [(1, 1, 2), (1, 1, 4), (1, 2, 5), (0, 7, 8), (1, 3, 9), (0, 6, 10), (1, 0, 11)], 12⟩,
  ⟨25771251200, 5, [2450173980742773955, 4757016184294215948, 6921049736623948336, 10088907774907899967, 9543409635137946560, 619816694818282496], [(1, 0, 1), (1, 3, 4), (0, 2, 7), (1, 5, 7), (1, 6, 8), (0, 9, 10)], 11⟩,
  ⟨25771251208, 7, [288380481065965967, 1153240442324771347, 1443830430679172192, 6928225390258159740, 2364953853848192896, 4691642504016050176], [], 0⟩,
  ⟨25771251232, 6, [1441301985673337231, 3747454558733869616, 2306692115668911171, 13847443130320420988, 4671359813015308160, 9302765572490016768], [(1, 0, 1), (1, 3, 4), (1, 0, 7), (1, 5, 7), (0, 2, 8), (0, 6, 9), (1, 10, 11)], 12⟩,
  ⟨25771251240, 7, [18782363824959, 5188503299768304707, 5189000576091949196, 9253771475812090096, 9337090126495354624, 151468721876004864], [], 0⟩,
  ⟨25771251242, 5, [1071616271, 10376753217919870514, 10395161453456918724, 39407222052880632, 86699790388170496, 151521498400583680], [(1, 1, 2), (1, 3, 4), (0, 1, 5), (0, 6, 7), (1, 0, 8), (1, 9, 10)], 11⟩,
  ⟨25771251296, 6, [5188447012032328499, 5188503307217290316, 1153493843849742479, 30399438688878832, 113718089640578816, 1304390226482851840], [(1, 0, 1), (1, 3, 4), (1, 2, 5), (0, 2, 7), (1, 7, 8), (0, 6, 10), (1, 9, 11)], 12⟩,
  ⟨25771251304, 7, [37543519151727, 150163689670803, 2315431885462966556, 57421173361476064, 221806679745895936, 2601462103571226624], [], 0⟩,
  ⟨25771251306, 6, [2678006311, 356561339862234, 4648296544882266396, 84443182358331872, 167770081241079296, 4907410665834078208], [(1, 1, 2), (1, 3, 4), (1, 2, 5), (0, 6, 7), (0, 1, 8), (1, 9, 10), (1, 0, 11)], 12⟩,
  ⟨25771251310, 3, [1216336149, 3078693418, 2342509850333940940, 84443252149453040, 167771180748508928, 2601585248806383616], [(1, 0, 1), (1, 3, 4), (0, 2, 7), (1, 6, 8)], 9⟩,
  ⟨25787633672, 7, [5944936780133432707, 11889874659782557187, 3568003283251232828, 434703226524008524, 13848991208232190064, 25896797373203328], [], 0⟩,
  ⟨25787633704, 7, [2738542637786592783, 5837412793573439491, 10449512602024018172, 7064108362877108528, 302586149722915264, 9249272132762865152], [], 0⟩,
  ⟨25787633768, 7, [432701827587763215, 3459485872781783059, 4621819843425599996, 1299502074782286432, 2617436907949261696, 4655604910895668224], [], 0⟩,
  ⟨25787634248, 7, [11673686552953482291, 5477098452540715023, 2451155325189095884, 4911318471631438448, 9823196311742055296, 43918892468280320], [], 0⟩,
  ⟨25787634280, 7, [288520808384419951, 3459503464976211987, 4621820803337683868, 1173333115503379680, 2635452405974566656, 4691642504016050176], [], 0⟩,
  ⟨25787635304, 7, [576759980729806959, 2306476956895658131, 4621822452575766300, 56304068490430944, 2959713778176888320, 4763717690256814080], [], 0⟩,
  ⟨25787765288, 7, [9436548553151, 15277230291438264323, 4901185544100512332, 10387838555163985008, 59110844634498944, 79956485588662272], [], 0⟩,
  ⟨25787765290, 6, [1071637583, 12106704949879216130, 9801170434375549364, 2326393057364673080, 50103920247178176, 79960883618388992], [(0, 2, 4), (1, 2, 4), (0, 1, 5), (0, 3, 7), (1, 6, 8), (1, 0, 9), (1, 10, 11)], 12⟩,
  ⟨25787765312, 7, [2738404370031316172, 5333194348970897411, 11818713240465563955, 5190682420626063932, 32088697108169664, 9267290929323056128], [], 0⟩,
  ⟨25787765320, 7, [4900066554690656691, 10953633929357680655, 4901185540745069132, 9811377802457908336, 1212032349241345920, 79956485588662272], [], 0⟩,
  ⟨25787765344, 7, [2594223543597783475, 7207624192945430540, 576744746520134223, 4623512506972243056, 59673794587920256, 655572812961953792], [], 0⟩,
  ⟨25787765352, 7, [18852828132207, 3459679386853425171, 4621824101846353052, 1173478251046635744, 2418998148900851456, 4763717690256814080], [], 0⟩,
  ⟨25787765354, 7, [266309927, 6918549421475192858, 9242514899232622300, 2344414564313467104, 4697822858862137088, 9375456485208780800], [], 0⟩,
  ⟨25787765856, 7, [7206190966402963843, 11818747334165798972, 577026219349361231, 4623231031995532400, 9283045831442696064, 655854287938664448], [], 0⟩,
  ⟨25787765864, 7, [576760940655522575, 2306476546722611315, 4621824101846353052, 597017498743212256, 2418998148900851456, 4763717690256814080], [], 0⟩,
  ⟨25787766368, 7, [5188447012032066355, 5189624809069494348, 1153489445795103887, 29282334891575536, 113718089640578816, 1304390226482851840], [], 0⟩,
  ⟨25787766376, 7, [37544592893551, 2306547325673373843, 4621829049594153244, 56312864600232416, 2527086739006168576, 4907868062738341888], [], 0⟩,
  ⟨25787766378, 7, [530522663, 4612601133821771994, 9260532321266961692, 83334872493986272, 4778893149715045888, 9519659634214887424], [], 0⟩,
  ⟨25788028512, 7, [10376892851536487219, 10377001920024839244, 2306978298880002191, 29291130464506096, 256707377843150592, 2602025053524647936], [], 0⟩,
  ⟨25788028520, 7, [72729099159151, 290899903056019, 4621837845569736988, 56330456819835360, 508911156057882112, 5196168807701397504], [], 0⟩,
  ⟨25788028522, 7, [1058947623, 708406805630170, 9296574312161218844, 155410058722157024, 346788166437453312, 9808065932227100672], [], 0⟩,
  ⟨25788028526, 5, [2430574869, 1862418986, 4685014976203853004, 164399736649421040, 337782066683846400, 5196415098171711488], [(0, 2, 4), (1, 2, 4), (0, 3, 7), (1, 0, 8), (1, 1, 9), (1, 6, 10)], 11⟩,
  ⟨94490727936, 4, [4900343284265110723, 9514013659700400396, 13837628785966457392, 1731071291421605951, 608549449411593152, 1266646191316155392], [(1, 0, 1), (1, 4, 5), (1, 2, 6), (1, 3, 7), (0, 8, 9)], 10⟩,
  ⟨94490727944, 6, [576751594807204239, 2306443423921709587, 2883223090718852192, 13847443267725820028, 4671359813015308160, 9446317810646022144], [(0, 0, 1), (1, 0, 1), (1, 3, 4), (1, 2, 7), (1, 5, 8), (0, 9, 10), (1, 6, 11)], 12⟩,
  ⟨94490727976, 6, [18782833554239, 10376931544939054147, 10377006609602742412, 30399438688878832, 113718089640578816, 439136148141436928], [(1, 1, 2), (1, 3, 4), (1, 5, 7), (0, 0, 8), (1, 0, 8), (1, 6, 9), (0, 10, 11)], 12⟩,
  ⟨94490727978, 4, [2141131023, 2306724897130440242, 2342584582636865732, 75436018534973688, 158757384426098432, 313088135036727296], [(1, 1, 2), (1, 3, 4), (1, 5, 7), (0, 6, 8), (1, 0, 9)], 10⟩,
  ⟨94490728040, 7, [37543653303919, 150163421300883, 9307401272496412, 57421173361476064, 221806679745895936, 871516896841818112], [], 0⟩,
  ⟨94490728042, 6, [3206423079, 638035913919706, 72357848237019420, 156500776396259808, 311885269316935168, 619420870632398848], [(0, 1, 2), (1, 1, 2), (1, 3, 5), (1, 4, 6), (1, 8, 9), (0, 7, 10), (1, 0, 11)], 12⟩,
  ⟨94490728046, 4, [1358893333, 2936152618, 72414163028200652, 156500846187380976, 311886368824364800, 619438462809993216], [(1, 0, 1), (1, 3, 5), (1, 4, 7), (0, 2, 8), (1, 6, 9)], 10⟩,
  ⟨94490728062, 1, [136180297, 1893893266, 2265123108, 7001989357520027704, 2473639203851731392, 4942786352946089472], [(1, 0, 1), (1, 2, 6)], 7⟩,
  ⟨94506452576, 7, [9800123686221486515, 9800151940617740876, 3460523776415350799, 1164747992346395760, 2365516803801614208, 222945773791246336], [], 0⟩,
  ⟨94506452584, 7, [18852895208303, 75395783279763, 6928365850687078428, 2326681230630193376, 4725404108067966720, 439136148141436928], [], 0⟩,
  ⟨94506452586, 7, [530518311, 319180091975386, 13872916529580245020, 4686567845522835680, 9382129421280874240, 313088135036727296], [], 0⟩,
  ⟨94506452590, 4, [2290074709, 2004945066, 6955334689003810828, 2380857398325150512, 4770440928950223808, 313048552613886976], [(1, 0, 1), (0, 3, 4), (0, 2, 5), (1, 7, 8), (1, 6, 9)], 10⟩,
  ⟨94506455592, 7, [9437051853247, 12106557615308513795, 9801310845482057804, 2317669497758549104, 59673794587920256, 222945773791246336], [], 0⟩,
  ⟨94506455594, 7, [2145355855, 5765610836051833218, 1172413735195918388, 4650531939794028088, 77692866009237440, 159921767238891520], [], 0⟩,
  ⟨94506455616, 7, [5476804049956768972, 10665246301058748675, 5189589411071254579, 10379110666316808764, 32651647061590976, 114850586616151040], [], 0⟩,
  ⟨94506455624, 7, [5188437668330707379, 10376893901071426063, 5189624824101879884, 10388120029738042480, 59673794587920256, 222945773791246336], [], 0⟩,
  ⟨94506455656, 7, [18852895208303, 2306480805190517779, 4621960441279840412, 2326681230630193376, 4725404108067966720, 439136148141436928], [], 0⟩,
  ⟨94506455658, 6, [530518311, 4612567873595008538, 9260667836077211868, 4686567845522835680, 9382129421280874240, 313088135036727296], [(1, 1, 2), (1, 1, 3), (1, 2, 4), (0, 5, 6), (0, 7, 8), (1, 0, 10), (1, 9, 11)], 12⟩,
  ⟨94506456672, 7, [10376875259350430515, 10376931551247090764, 2307110240325697679, 29282334354704624, 2419561098854272768, 439136148141436928], [], 0⟩,
  ⟨94506456680, 7, [37544727045743, 150162347559059, 4622101728461127964, 56312864600232416, 4833492698173283840, 871516896841818112], [], 0⟩,
  ⟨94506456682, 7, [1058939431, 638038061403354, 9296838194956140828, 155392466531914208, 9535257306171710976, 619420870632398848], [], 0⟩,
  ⟨94506456686, 5, [2432635157, 1862410794, 4685221684389920972, 155379343253048560, 4923572387251752704, 619438462809993216], [(1, 0, 1), (0, 3, 4), (1, 3, 5), (1, 6, 7), (0, 2, 8), (1, 9, 10)], 11⟩,
  ⟨94507505160, 7, [1153502618381660559, 4612884567209493011, 5766441645943850080, 9234640145434019964, 130605488735784832, 9662508184996212736], [], 0⟩,
  ⟨94507505192, 7, [36375959069503, 2307114330348749891, 2307259765266385036, 29291130464506096, 256707377843150592, 871516896841818112], [], 0⟩,
  ⟨94507505194, 6, [4280164623, 4613447513633244722, 4685160077120833732, 146385303782297848, 319761071108792064, 619420870632398848], [(1, 1, 2), (0, 3, 4), (1, 4, 5), (1, 6, 7), (1, 3, 8), (0, 9, 10), (1, 0, 11)], 12⟩,
  ⟨94507505256, 7, [72729367463535, 290899366316179, 9588877188796700, 56330456819835360, 508911156057882112, 1736278394242580480], [], 0⟩,
  ⟨94507505258, 7, [2115781159, 1271355953745114, 144696918870724892, 299525246798012896, 635018542589165056, 1232086341823741952], [], 0⟩,
  ⟨94507505262, 6, [2715689237, 1577337386, 144823601592372428, 308514924725276912, 626012442835558144, 1232121526178930688], [(0, 3, 4), (1, 4, 5), (1, 0, 6), (1, 3, 7), (0, 2, 9), (1, 1, 10), (1, 8, 11)], 12⟩,
  ⟨94507505278, 3, [272353353, 1640304786, 2382766372, 4776140217139070520, 337776294245697472, 5267162074349320192], [(1, 0, 2), (0, 3, 4), (1, 1, 7), (1, 6, 8)], 9⟩,
  ⟨1194019128928, 6, [2306987126226301363, 2307041770864656972, 4614082998681109519, 4623235428305143920, 130605488735784832, 1013345100765458432], [(1, 0, 1), (1, 4, 5), (0, 6, 7), (1, 6, 7), (1, 2, 8), (1, 3, 10), (0, 9, 11)], 12⟩,
  ⟨1194019128936, 7, [36443336237935, 145765903402131, 9234921345264453660, 9244219052501635296, 256707377843150592, 2022186601903546368], [], 0⟩,
  ⟨1194019128938, 6, [2115772711, 1198788186261210, 146657348090923036, 291063405320736992, 607991447260503808, 1265687417176973312], [(1, 2, 3), (1, 4, 5), (0, 1, 6), (1, 1, 6), (1, 7, 8), (0, 9, 10), (1, 0, 11)], 12⟩,
  ⟨1194019128942, 4, [568201301, 3724812458, 9370373498251821836, 9532154690513472560, 617004968700809152, 1238683411575599104], [(1, 0, 1), (1, 2, 3), (1, 4, 5), (0, 7, 8), (1, 6, 9)], 10⟩,
  ⟨1194019133032, 7, [72727756588655, 290900440320147, 9588878799409436, 55204555302117856, 508911156057882112, 4039869604179722240], [], 0⟩,
  ⟨1194019133034, 7, [4229448231, 2397254249975002, 288812105872838940, 586629723076174304, 1211479294892588544, 2526871234726576128], [], 0⟩,
  ⟨1194019133038, 6, [1134305557, 3154657834, 289501741232262348, 613070847382524144, 1238501992157945600, 2472863223523827712], [(1, 4, 5), (0, 3, 6), (1, 3, 6), (1, 0, 7), (0, 2, 8), (1, 1, 10), (1, 9, 11)], 12⟩,
  ⟨1194019133054, 4, [544671817, 1133121682, 2618040612, 324613460191135288, 662035467416373184, 1319757000959129600], [(1, 0, 1), (1, 4, 5), (1, 2, 6), (0, 3, 7), (1, 8, 9)], 10⟩,
  ⟨1194019133310, 2, [135459089, 811942434, 3247014980, 101582984, 11722888457185394928, 11912072691441471232], [(1, 1, 2), (1, 3, 6), (1, 0, 7)], 8⟩,
  ⟨282668995843688, 7, [72728829806191, 290898293360787, 9588877725667612, 55204555302117856, 506659357317414400, 8647052024054005760], [], 0⟩,
  ⟨282668995843690, 7, [4161815079, 4649055137402074, 577042479877067036, 1163090475379597792, 2362148999752334848, 5116441020532244480], [], 0⟩,
  ⟨282668995843694, 7, [2266505493, 2014331434, 578858016217074892, 1225560396704911600, 2460103391089794816, 4954346618213621760], [], 0⟩,
  ⟨282668995843710, 6, [1087244361, 2266239122, 941105444, 649154107801650744, 1315338888362919872, 2639311691780847616], [(0, 3, 5), (1, 3, 5), (1, 4, 6), (0, 7, 8), (1, 1, 9), (1, 2, 10), (1, 0, 11)], 12⟩,
  ⟨282668995843966, 4, [270909713, 550142498, 1125319748, 2350647432, 378391364448039152, 765663613699505920], [(1, 0, 2), (0, 4, 5), (1, 3, 7), (1, 1, 8), (1, 6, 9)], 10⟩,
  ⟨282668995909502, 3, [3254934561, 1143253058, 2286497924, 277987592, 555614736, 13970174703797535712], [(1, 0, 4), (1, 2, 6), (1, 3, 7), (1, 1, 8)], 9⟩,
  ⟨282673290876798, 4, [1478562497, 2822907202, 813975940, 3238563336, 34664464, 69140512], [(1, 0, 1), (1, 3, 4), (1, 5, 6), (1, 7, 8), (1, 2, 9)], 10⟩,
  ⟨282673290876799, 0, [], [(2, 0, 0)], 6⟩]

noncomputable def tree602 : Tr :=
  (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf 0 181896 .lf) 8590200832 14337672 .lf) 8590984192 14334088 (.nd .lf 8606711872 14333192 .lf)) 17180004352 14309000 (.nd (.nd .lf 17180918272 14301832 .lf) 17196646432 14300488 (.nd .lf 25770988544 31901320 .lf))) 25771119104 31897736 (.nd (.nd (.nd .lf 25786716224 31900872 .lf) 25786847264 31896840 (.nd .lf 25787629568 10521370 .lf)) 25787630144 31893704 (.nd (.nd .lf 25787630624 31893256 .lf) 25787633664 12334188 (.nd .lf 25787633672 37406344 .lf)))) 68719608832 14276744 (.nd (.nd (.nd (.nd .lf 68719739392 14273160 .lf) 68736253952 1417772 (.nd .lf 68736253960 14300264 .lf)) 77309809664 31872648 (.nd (.nd .lf 77310723584 31865480 .lf) 77326320704 31900760 (.nd .lf 77326450688 10521314 .lf))) 77326451264 31893592 (.nd (.nd (.nd .lf 77326451744 37406288 .lf) 77326454784 15763116 (.nd .lf 77326454792 31893088 .lf)) 77327238144 15773868 (.nd (.nd .lf 77327238152 31896672 .lf) 85899743744 31840392 (.nd .lf 85900527104 31836808 .lf))))) 85916123136 3154717 (.nd (.nd (.nd (.nd (.nd (.nd .lf 85916254208 10491746 .lf) 85916254784 37376720 .lf) 85916255264 31806232 (.nd .lf 85916258304 15733996 .lf)) 85916258312 31806176 (.nd (.nd .lf 85916385824 31791896 .lf) 85916389376 6960197 (.nd .lf 85917172224 15737580 .lf))) 85917172232 31791840 (.nd (.nd (.nd .lf 85917172736 6956613 .lf) 94490727936 43173512 (.nd .lf 94506057728 9446243 .lf)) 94506323968 18621213 (.nd (.nd .lf 94506455040 29394604 .lf) 94506455616 46843528 (.nd .lf 94506456096 46814408 .lf)))) 94507107328 18617629 (.nd (.nd (.nd (.nd .lf 94507238400 29394772 .lf) 94507238976 46839944 (.nd .lf 94507242496 33825516 .lf)) 94507242504 46814296 (.nd (.nd .lf 94507368960 29394786 .lf) 94507370016 46803656 (.nd .lf 94507373056 33821932 .lf))) 94507373064 46803544 (.nd (.nd (.nd .lf 94507373568 24912669 .lf) 1099511758912 14275848 (.nd .lf 1099511889952 14271816 .lf)) 1099512676352 1389100 (.nd (.nd .lf 1099512676360 14271592 .lf) 1108101959744 31872200 (.nd .lf 1108102743104 31872088 .lf)))))) 1108102873088 10520418 (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf 1108102873664 37405392 .lf) 1108102874144 31892248 .lf) 1108102877184 15762668 (.nd .lf 1108102877192 31892192 .lf)) 1108118601824 31864136 (.nd (.nd .lf 1108119388224 15774764 .lf) 1108119388232 31896224 (.nd .lf 1116691894304 31839496 .lf))) 1116692545536 3156061 (.nd (.nd (.nd .lf 1116692676608 10492642 .lf) 1116692677184 31807576 (.nd .lf 1116692677664 37377616 .lf)) 1116692680704 15734444 (.nd (.nd .lf 1116692680712 31807072 .lf) 1116692808224 31763224 (.nd .lf 1116692811776 6931525 .lf)))) 1116708405344 31835464 (.nd (.nd (.nd (.nd .lf 1116709322752 3966237 .lf) 1116709322784 15738476 (.nd .lf 1116709322792 31790944 .lf)) 1116709322816 6955717 (.nd (.nd .lf 1125282480128 9448035 .lf) 1125282746368 18622557 (.nd .lf 1125282877440 29365932 .lf))) 1125282878016 46814856 (.nd (.nd (.nd .lf 1125282878496 46843080 .lf) 1125298606176 43173064 (.nd .lf 1125299257344 11015404 .lf)) 1125299257408 18618525 (.nd (.nd .lf 1125299388480 29395668 .lf) 1125299389536 46839048 (.nd .lf 1125299392576 33826412 .lf))))) 1125299392584 46813848 (.nd (.nd (.nd (.nd (.nd .lf 1125299519520 29395682 .lf) 1125299520096 46802760 (.nd .lf 1125299523584 20190437 .lf)) 1125299523616 33822380 (.nd (.nd .lf 1125299523624 46801752 .lf) 1125299523648 24914013 (.nd .lf 1168231366656 3156173 .lf))) 1168231497728 10492698 (.nd (.nd (.nd .lf 1168231498304 31807688 .lf) 1168231498784 31807240 (.nd .lf 1168231501824 12420204 .lf)) 1168231501832 37377672 (.nd (.nd .lf 1168232285184 15831212 .lf) 1168232285192 31839328 (.nd .lf 1168232415744 15794924 .lf)))) 1168232415752 31763168 (.nd (.nd (.nd (.nd .lf 1168232416256 6899269 .lf) 1168248012864 15832108 (.nd .lf 1168248012872 31838880 .lf)) 1168248143872 3937565 (.nd (.nd .lf 1168248143904 15795820 .lf) 1168248143912 31762272 (.nd .lf 1168248143936 6898373 .lf))) 1168248930304 2204204 (.nd (.nd (.nd .lf 1168248930312 21640296 .lf) 1176821301248 9448203 (.nd .lf 1176822350848 18622669 .lf)) 1176822481920 29366100 (.nd (.nd .lf 1176822482496 46782600 .lf) 1176822486016 33882860 (.nd .lf 1176822486024 46842968 .lf))))))) 1176838078464 11015516 (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf 1176838078528 18622221 .lf) 1176838209600 29366996 .lf) 1176838210656 46781704 (.nd .lf 1176838213696 33883756 .lf)) 1176838213704 46842520 (.nd (.nd .lf 1176838997056 35009066 .lf) 1176838997064 43172952 (.nd .lf 1176839127040 13665964 .lf))) 1176839127048 29395738 (.nd (.nd (.nd .lf 1176839127616 38114348 .lf) 1176839127624 46802536 (.nd .lf 1176839128064 20190493 .lf)) 1176839128096 38113452 (.nd (.nd .lf 1176839128104 46801640 .lf) 1176839128128 24914125 (.nd .lf 1176839131136 16811692 .lf)))) 1176839131144 39389417 (.nd (.nd (.nd (.nd .lf 1185411104768 9448217 .lf) 1185411371008 19695269 (.nd .lf 1185412154368 19695381 .lf)) 1185412284928 21799197 (.nd (.nd .lf 1185412416000 29366114 .lf) 1185412417056 46746312 (.nd .lf 1185412420096 33850604 .lf))) 1185412420104 46746200 (.nd (.nd (.nd .lf 1185412420608 24970013 .lf) 1185427881984 11015523 (.nd .lf 1185427882048 19695829 .lf)) 1185428013088 21800989 (.nd (.nd .lf 1185428144160 29367010 .lf) 1185428144736 46745416 (.nd .lf 1185428148224 20219109 .lf))))) 1185428148256 33851052 (.nd (.nd (.nd (.nd (.nd (.nd .lf 1185428148264 46744408 .lf) 1185428148288 24971357 .lf) 1185428799488 4462245 (.nd .lf 1185428799496 21801157 .lf)) 1185428930560 13637292 (.nd (.nd .lf 1185428930568 29367066 .lf) 1185428931136 38057004 (.nd .lf 1185428931144 46745192 .lf))) 1185428931584 20219165 (.nd (.nd (.nd .lf 1185428931616 38056108 .lf) 1185428931624 46744296 (.nd .lf 1185428931648 24971469 .lf)) 1185428934656 16783020 (.nd (.nd .lf 1185428934664 39332073 .lf) 1185429061632 6064341 (.nd .lf 1185429062144 22090013 .lf)))) 1185429062176 34900202 (.nd (.nd (.nd (.nd .lf 1185429062184 43064088 .lf) 1185429062208 25047181 (.nd .lf 1185429062688 25048077 .lf)) 1185429065728 7636645 (.nd (.nd .lf 1185429065736 25048133 .lf) 1194001305600 28579500 (.nd .lf 1194002088960 28579668 .lf))) 1194002219520 28579682 (.nd (.nd (.nd .lf 1194002355200 35394845 .lf) 1194017816640 28580564 (.nd .lf 1194017947680 28580578 .lf)) 1194018082816 29889772 (.nd (.nd .lf 1194018082880 35395741 .lf) 1194018734080 11540140 (.nd .lf 1194018734088 28580634 .lf)))))) 1194018866176 29889884 (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf 1194018866240 35395797 .lf) 1194018996224 17307861 .lf) 1194018996736 29889891 (.nd .lf 1194018996800 39592733 .lf)) 1194018997280 39594077 (.nd (.nd .lf 1194019000320 20715173 .lf) 1194019000328 39594189 (.nd .lf 1194019127296 27560730 .lf))) 1194019127872 45124378 (.nd (.nd (.nd .lf 1194019128352 45123930 .lf) 1194019128928 50775688 (.nd .lf 1194019131392 30705324 .lf)) 1194019131400 45123818 (.nd (.nd .lf 1194019131968 47744684 .lf) 1194019131976 50775632 (.nd .lf 1194019132416 36209949 .lf)))) 1194019132448 47744236 (.nd (.nd (.nd (.nd .lf 1194019132456 50774736 .lf) 1194019132480 41978069 (.nd .lf 281474976710656 297754 .lf)) 281474976711232 14265096 (.nd (.nd .lf 281474976711712 14264648 .lf) 281474976714752 1381932 (.nd .lf 281474976714760 14264424 .lf))) 281483566781504 37394640 (.nd (.nd (.nd .lf 281483566911488 14452396 .lf) 281483566912064 31861336 (.nd .lf 281483566912544 31888664 .lf)) 281483567694848 14452564 (.nd (.nd .lf 281483567695424 31861448 .lf) 281483567698944 15769836 (.nd .lf 281483567698952 31888608 .lf))))) 281483583422528 14453460 (.nd (.nd (.nd (.nd (.nd .lf 281483583423584 31860552 .lf) 281483583426624 15771180 (.nd .lf 281483583426632 31889056 .lf)) 281492156583936 3163229 (.nd (.nd .lf 281492156715008 14423724 .lf) 281492156715584 31803992 (.nd .lf 281492156716064 31773976 .lf))) 281492156846624 37370448 (.nd (.nd (.nd .lf 281492157628928 14452578 .lf) 281492157629984 31828744 (.nd .lf 281492157633024 15741612 .lf)) 281492157633032 31799904 (.nd (.nd .lf 281492157633536 6924357 .lf) 281492173357088 14453474 (.nd .lf 281492173357664 31828296 .lf)))) 281492173361152 3973405 (.nd (.nd (.nd (.nd .lf 281492173361184 15742060 .lf) 281492173361192 31798112 (.nd .lf 281492173361216 6952133 .lf)) 281500746518528 9458787 (.nd (.nd .lf 281500747568128 18629725 .lf) 281500747699200 32015645 (.nd .lf 281500747699776 46807688 .lf))) 281500747829760 32015659 (.nd (.nd (.nd .lf 281500747830816 46835912 .lf) 281500763295744 11018988 (.nd .lf 281500763295808 18629277 .lf)) 281500763426880 32016541 (.nd (.nd .lf 281500763427936 46806344 .lf) 281500763557920 32016555 (.nd .lf 281500763558496 46835464 .lf)))))))) 281500764340224 10783514 (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf 281500764340800 32869137 .lf) 281500764341280 32868689 .lf) 281500764341856 43165896 (.nd .lf 281500764344320 12588716 .lf)) 281500764344328 37497065 (.nd (.nd .lf 281500764344896 33829996 .lf) 281500764344904 46799512 (.nd .lf 281500764345344 20194021 .lf))) 281500764345376 33829548 (.nd (.nd (.nd .lf 281500764345384 46798168 .lf) 281500764345408 24921181 (.nd .lf 281543696188416 3163341 .lf)) 281543696319488 14423892 (.nd (.nd .lf 281543696320064 31804104 .lf) 281543696323584 15798508 (.nd .lf 281543696323592 31773920 .lf)))) 281543696450048 14423906 (.nd (.nd (.nd (.nd .lf 281543696451104 31800072 .lf) 281543696454144 15827628 (.nd .lf 281543696454152 31828576 .lf)) 281543696454656 6895685 (.nd (.nd .lf 281543697237504 12427372 .lf) 281543697237512 37370504 (.nd .lf 281543712964608 1607340 .lf))) 281543712964616 14453530 (.nd (.nd (.nd .lf 281543712965184 15835692 .lf) 281543712965192 31824544 (.nd .lf 281543712965632 3941149 .lf)) 281543712965664 15806572 (.nd (.nd .lf 281543712965672 31765856 .lf) 281543712965696 6887621 (.nd .lf 281543712968704 2200620 .lf))))) 281543712968712 21636712 (.nd (.nd (.nd (.nd (.nd (.nd .lf 281552286123008 9458955 .lf) 281552286389248 18629837 .lf) 281552286520320 31986973 (.nd .lf 281552286520896 46779016 .lf)) 281552287434240 32015715 (.nd (.nd .lf 281552287438336 33886444 .lf) 281552287438344 46835800 (.nd .lf 281552302900224 11019100 .lf))) 281552302900288 18625805 (.nd (.nd (.nd .lf 281552303031360 32016597 .lf) 281552303035456 38117932 (.nd .lf 281552303035464 46806120 .lf)) 281552303161344 10783458 (.nd (.nd .lf 281552303161920 32869025 .lf) 281552303162400 37497177 (.nd .lf 281552303162976 46770952 .lf)))) 281552303165440 16025260 (.nd (.nd (.nd (.nd .lf 281552303165448 32868521 .lf) 281552303166016 35001898 (.nd .lf 281552303166024 43165784 .lf)) 281552303166464 20194077 (.nd (.nd .lf 281552303166496 38109868 .lf) 281552303166504 46798056 (.nd .lf 281552303166528 24921293 .lf))) 281552303948800 16261861 (.nd (.nd (.nd .lf 281552303948808 32016723 .lf) 281552303949376 33894508 (.nd .lf 281552303949384 46831768 .lf)) 281552303952896 16822444 (.nd (.nd .lf 281552303952904 39403753 .lf) 281560876057088 9458969 (.nd .lf 281560876192768 21792029 .lf)))))) 281560876323328 19706133 (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf 281560876454400 31986987 .lf) 281560876455456 46749896 .lf) 281560877106688 19706021 (.nd .lf 281560877237760 31987043 .lf)) 281560877241856 33857772 (.nd (.nd .lf 281560877241864 46749784 .lf) 281560877372928 24973597 (.nd .lf 281560892833792 3413277 .lf))) 281560892834304 11019107 (.nd (.nd (.nd .lf 281560892834368 19710165 .lf) 281560892834848 21808157 (.nd .lf 281560892837888 4469413 .lf)) 281560892837896 21808325 (.nd (.nd .lf 281560892964864 10753890 .lf) 281560892965440 37554969 (.nd .lf 281560892965920 32781665 .lf)))) 281560892966496 46741832 (.nd (.nd (.nd (.nd .lf 281560892968960 15996140 .lf) 281560892968968 32781609 (.nd .lf 281560892969536 38053420 .lf)) 281560892969544 46741608 (.nd (.nd .lf 281560892969984 22086429 .lf) 281560892970016 34914538 (.nd .lf 281560892970024 43078424 .lf))) 281560892970048 25036429 (.nd (.nd (.nd .lf 281560893096480 32016618 .lf) 281560893100032 7112357 (.nd .lf 281560893100544 20226333 .lf)) 281560893100576 38045356 (.nd (.nd .lf 281560893100584 46733544 .lf) 281560893100608 24985805 (.nd .lf 281560893101088 25044493 .lf))))) 281560893882880 16261868 (.nd (.nd (.nd (.nd (.nd .lf 281560893882888 32016730 .lf) 281560893883392 7112469 (.nd .lf 281560893883904 20226277 .lf)) 281560893883936 33861804 (.nd (.nd .lf 281560893883944 46733656 .lf) 281560893883968 24985693 (.nd .lf 281560893886976 16790188 .lf))) 281560893886984 39339241 (.nd (.nd (.nd .lf 281560893887488 7647397 .lf) 281560893887496 25044549 (.nd .lf 281569466127360 28586850 .lf)) 281569466257920 28586836 (.nd (.nd .lf 281569467041280 28586668 .lf) 281569467307520 35398429 (.nd .lf 281569467438592 43287907 .lf)))) 281569482768384 9704803 (.nd (.nd (.nd (.nd .lf 281569482768960 28594900 .lf) 281569482769440 28594914 (.nd .lf 281569482772480 11547308 .lf)) 281569482772488 28594970 (.nd (.nd .lf 281569482904576 29893475 .lf) 281569482904640 39589149 (.nd .lf 281569483034624 18879717 .lf))) 281569483035136 29893468 (.nd (.nd (.nd .lf 281569483035200 35406549 .lf) 281569483035680 39601245 (.nd .lf 281569483165696 29656748 .lf)) 281569483166272 46958252 (.nd (.nd .lf 281569483166752 46929132 .lf) 281569483167328 50772104 (.nd .lf 281569483817984 18879773 .lf))))))) 281569483818496 29893356 (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf 281569483818560 35406493 .lf) 281569483822080 20722341 .lf) 281569483822088 39601357 (.nd .lf 281569483949056 29656916 .lf)) 281569483949632 46958420 (.nd (.nd .lf 281569483953152 34084069 .lf) 281569483953160 46929244 (.nd .lf 281569483953728 47755436 .lf))) 281569483953736 50772048 (.nd (.nd (.nd .lf 281569484079616 29656930 .lf) 281569484080672 46958434 (.nd .lf 281569484083712 34084076 .lf)) 281569484083720 46958378 (.nd (.nd .lf 281569484084224 25171229 .lf) 281569484084736 36217117 (.nd .lf 281569484084768 47751404 .lf)))) 281569484084776 50763984 (.nd (.nd (.nd (.nd .lf 281569484084800 41992405 .lf) 282574488338432 533347 (.nd .lf 282574488338496 3163789 .lf)) 282574488469568 14424788 (.nd (.nd .lf 282574488470624 31803208 .lf) 282574488473664 15799852 (.nd .lf 282574488473672 31774368 .lf))) 282574488600608 14424802 (.nd (.nd (.nd .lf 282574488601184 31799624 .lf) 282574488604672 4002077 (.nd .lf 282574488604704 15828076 .lf)) 282574488604712 31826784 (.nd (.nd .lf 282574488604736 6866117 .lf) 282574489387008 1578668 (.nd .lf 282574489387016 14424858 .lf))))) 282574489387584 15807020 (.nd (.nd (.nd (.nd (.nd .lf 282574489387592 31767200 .lf) 282574489388032 3998493 (.nd .lf 282574489388064 15835244 .lf)) 282574489388072 31823200 (.nd (.nd .lf 282574489388096 6858949 .lf) 282574489391104 2143276 (.nd .lf 282574489391112 21579368 .lf))) 282574505115648 856419 (.nd (.nd (.nd .lf 282574505115712 5088005 .lf) 282574505115744 12427820 (.nd .lf 282574505115752 37369160 .lf)) 282583078273088 9459851 (.nd (.nd .lf 282583078539264 14689053 .lf) 282583078539328 18630285 (.nd .lf 282583078670400 31987869 .lf)))) 282583078671456 46777672 (.nd (.nd (.nd (.nd .lf 282583079322624 14685469 .lf) 282583079322688 18626701 (.nd .lf 282583079453760 31987925 .lf)) 282583079457856 38089260 (.nd (.nd .lf 282583079457864 46777448 .lf) 282583079583744 10782562 (.nd .lf 282583079584320 37497625 .lf))) 282583079584800 32867681 (.nd (.nd (.nd .lf 282583079585376 46770504 .lf) 282583079587840 16024812 (.nd .lf 282583079587848 32867625 .lf)) 282583079588416 38082092 (.nd (.nd .lf 282583079588424 46770280 .lf) 282583079588864 22029085 (.nd .lf 282583079588896 35000554 .lf)))))) 282583079588904 43164440 (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf 282583079588928 24921741 .lf) 282583095050304 15217933 .lf) 282583095312480 32017059 (.nd .lf 282583095316480 15012195 .lf)) 282583095316544 23081749 (.nd (.nd .lf 282583095316576 33887788 .lf) 282583095316584 46834456 (.nd .lf 282583096098880 16262757 .lf))) 282583096098888 32017171 (.nd (.nd (.nd .lf 282583096099840 15008611 .lf) 282583096099904 23074581 (.nd .lf 282583096099936 33894956 .lf)) 282583096099944 46830872 (.nd (.nd .lf 282583096102976 16823340 .lf) 282583096102984 39405097 (.nd .lf 282591668207648 9459865 .lf)))) 282591668342784 14689067 (.nd (.nd (.nd (.nd .lf 282591668342848 21792925 .lf) 282591668473888 19707925 (.nd .lf 282591668604960 31987883 .lf)) 282591668605536 46749448 (.nd (.nd .lf 282591669256192 3414173 .lf) 282591669256704 14685483 (.nd .lf 282591669256768 21807261 .lf))) 282591669257248 19711509 (.nd (.nd (.nd .lf 282591669260288 4469861 .lf) 282591669260296 21808773 (.nd .lf 282591669387264 10754786 .lf)) 282591669387840 32783009 (.nd (.nd .lf 282591669388320 37554521 .lf) 282591669388896 46742280 (.nd .lf 282591669391360 15996588 .lf))))) 282591669391368 32782505 (.nd (.nd (.nd (.nd (.nd .lf 282591669391936 34915882 .lf) 282591669391944 43079768 (.nd .lf 282591669392384 20251421 .lf)) 282591669392416 38023852 (.nd (.nd .lf 282591669392424 46712040 .lf) 282591669392448 25035981 (.nd .lf 282591669518880 31987946 .lf))) 282591669522432 7083685 (.nd (.nd (.nd .lf 282591669522944 20255005 .lf) 282591669522976 38016684 (.nd .lf 282591669522984 46704872 .lf)) 282591669523008 25043149 (.nd (.nd .lf 282591669523488 24987149 .lf) 282591684984864 15217961 (.nd .lf 282591684984928 19706917 .lf)))) 282591685116000 31988387 (.nd (.nd (.nd (.nd .lf 282591685120000 14983523 .lf) 282591685120064 23167765 (.nd .lf 282591685120096 33859116 .lf)) 282591685120104 46748440 (.nd (.nd .lf 282591685251104 23664165 .lf) 282591685251168 24975389 (.nd .lf 282591686033408 4228381 .lf))) 282591686033440 16262764 (.nd (.nd (.nd .lf 282591686033448 32017178 .lf) 282591686033472 7112917 (.nd .lf 282591686033920 14976355 .lf)) 282591686033984 23171349 (.nd (.nd .lf 282591686034016 33862700 .lf) 282591686034024 46734104 (.nd .lf 282591686034464 23671333 .lf))))))))) 282591686034528 24986141 (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf 282591686037504 5513957 .lf) 282591686037512 23700229 .lf) 282591686037536 16790636 (.nd .lf 282591686037544 39339689 .lf)) 282591686037568 7648293 (.nd (.nd .lf 282591686037576 25043653 .lf) 282600258277440 28588642 (.nd .lf 282600258408480 28588628 .lf))) 282600259190784 9706147 (.nd (.nd (.nd .lf 282600259191360 28595810 .lf) 282600259191840 28595796 (.nd .lf 282600259194880 11547756 .lf)) 282600259194888 28596314 (.nd (.nd .lf 282600259326976 32252652 .lf) 282600259327040 39590045 (.nd .lf 282600259457024 18880165 .lf)))) 282600259457536 32249068 (.nd (.nd (.nd (.nd .lf 282600259457600 39600797 .lf) 282600259458080 35407445 (.nd .lf 282600259588096 29628076 .lf)) 282600259588672 46929580 (.nd (.nd .lf 282600259589152 46957804 .lf) 282600259589728 50714760 (.nd .lf 282600274919520 28587116 .lf))) 282600275054656 33035941 (.nd (.nd (.nd .lf 282600275185696 33035948 .lf) 282600275185760 35399773 (.nd .lf 282600275316832 43289251 .lf)) 282600275968000 11277548 (.nd (.nd .lf 282600275968064 18880669 .lf) 282600275968576 33043109 (.nd .lf 282600275969056 33043116 .lf))))) 282600275969120 35406941 (.nd (.nd (.nd (.nd (.nd (.nd .lf 282600275972096 12853996 .lf) 282600275972104 37818723 .lf) 282600275972160 20722789 (.nd .lf 282600275972168 39601805 .lf)) 282600276099136 29657812 (.nd (.nd .lf 282600276100192 46959316 .lf) 282600276103232 34084517 (.nd .lf 282600276103240 46930588 .lf))) 282600276104192 32575843 (.nd (.nd (.nd .lf 282600276104256 40928541 .lf) 282600276104288 47756332 (.nd .lf 282600276104296 50770704 .lf)) 282600276230176 29657826 (.nd (.nd .lf 282600276230752 46959330 .lf) 282600276234240 20452581 (.nd .lf 282600276234272 34084524 .lf)))) 282600276234280 46958826 (.nd (.nd (.nd (.nd .lf 282600276234304 25172125 .lf) 282600276234752 32572259 (.nd .lf 282600276234816 40935709 .lf)) 282600276234848 47752748 (.nd (.nd .lf 282600276234856 50763536 .lf) 282600276235296 41170021 (.nd .lf 282600276235360 41993749 .lf))) 282643207815168 1061996 (.nd (.nd (.nd .lf 282643207815176 9459921 .lf) 282643207947264 14689123 (.nd .lf 282643207947328 21792981 .lf)) 282643208077312 3414229 (.nd (.nd .lf 282643208077824 14685539 .lf) 282643208077888 21807317 (.nd .lf 282643208078368 21808661 .lf)))))) 282643208081408 5277349 (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf 282643208081416 19711621 .lf) 282643208208384 10754842 .lf) 282643208208960 32783121 (.nd .lf 282643208209440 32782673 .lf)) 282643208210016 43079880 (.nd (.nd .lf 282643208212480 12617388 .lf) 282643208212488 37554409 (.nd .lf 282643208213056 33916012 .lf))) 282643208213064 46713496 (.nd (.nd (.nd .lf 282643208213504 20251365 .lf) 282643208213536 33915564 (.nd .lf 282643208213544 46712152 .lf)) 282643208213568 25035869 (.nd (.nd .lf 282643208864768 5288101 .lf) 282643208864776 19708037 (.nd .lf 282643208995840 16319205 .lf)))) 282643208995848 31988051 (.nd (.nd (.nd (.nd .lf 282643208996416 33923180 .lf) 282643208996424 46717080 (.nd .lf 282643208999936 16879788 .lf)) 282643208999944 39461097 (.nd (.nd .lf 282643209126400 16319212 .lf) 282643209126408 31988058 (.nd .lf 282643209126912 7083797 .lf))) 282643209127424 20254949 (.nd (.nd (.nd .lf 282643209127456 33919148 .lf) 282643209127464 46704984 (.nd .lf 282643209127488 25043037 .lf)) 282643209130496 16876204 (.nd (.nd .lf 282643209130504 39453929 .lf) 282643209131008 7704741 (.nd .lf 282643209131016 24987205 .lf))))) 282643224592384 1843948 (.nd (.nd (.nd (.nd (.nd .lf 282643224592392 15218017 .lf) 282643224592448 5288997 (.nd .lf 282643224592456 19707141 .lf)) 282643224723520 16320101 (.nd (.nd .lf 282643224723528 31988499 .lf) 282643224724480 14951267 (.nd .lf 282643224724544 23103253 .lf))) 282643224724576 33923628 (.nd (.nd (.nd .lf 282643224724584 46716184 .lf) 282643224727616 16880684 (.nd .lf 282643224727624 39462441 .lf)) 282643224854528 4199709 (.nd (.nd .lf 282643224854560 16320108 .lf) 282643224854568 31988506 (.nd .lf 282643224854592 7084245 .lf)))) 282643224855040 14947683 (.nd (.nd (.nd (.nd .lf 282643224855104 23114005 .lf) 282643224855136 33920044 (.nd .lf 282643224855144 46705432 .lf)) 282643224855584 23700005 (.nd (.nd .lf 282643224855648 25043485 .lf) 282643224858624 5571301 (.nd .lf 282643224858632 23671557 .lf))) 282643224858656 16876652 (.nd (.nd (.nd .lf 282643224858664 39454377 .lf) 282643224858688 7705637 (.nd .lf 282643224858696 24986309 .lf)) 282643225640960 2393772 (.nd (.nd .lf 282643225640968 22354152 .lf) 282643225641536 16884268 (.nd .lf 282643225641544 39466025 .lf))))))) 282643225641984 5574885 (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf 282643225641992 23664389 .lf) 282643225642016 16883820 .lf) 282643225642024 39465129 (.nd .lf 282643225642048 7709221 .lf)) 282643225642056 24975557 (.nd (.nd .lf 282643225645056 2728492 .lf) 282643225645064 26096744 (.nd .lf 282651797881920 28588810 .lf))) 282651798011904 9706259 (.nd (.nd (.nd .lf 282651798012480 28595978 .lf) 282651798012960 28596426 (.nd .lf 282651798016000 15472293 .lf)) 282651798016008 28595852 (.nd (.nd .lf 282651798148096 32252764 .lf) 282651798148160 39590101 (.nd .lf 282651798799360 15479461 .lf)))) 282651798799368 28588684 (.nd (.nd (.nd (.nd .lf 282651799061504 18880277 .lf) 282651799062016 32249180 (.nd .lf 282651799062080 39600853 .lf)) 282651799065600 23339749 (.nd (.nd .lf 282651799065608 35407501 .lf) 282651799192576 29628244 (.nd .lf 282651799193152 46929748 .lf))) 282651799196672 34112741 (.nd (.nd (.nd .lf 282651799196680 46957916 .lf) 282651799197248 47812780 (.nd .lf 282651799197256 50714704 .lf)) 282651814527040 15479909 (.nd (.nd .lf 282651814527048 28587340 .lf) 282651814659136 33036053 (.nd .lf 282651814789120 11277660 .lf))))) 282651814789184 18880725 (.nd (.nd (.nd (.nd (.nd (.nd .lf 282651814789696 33043221 .lf) 282651814790176 37818667 .lf) 282651814790240 39601749 (.nd .lf 282651814793216 16520421 .lf)) 282651814793224 33043284 (.nd (.nd .lf 282651814793280 23340645 .lf) 282651814793288 35407053 (.nd .lf 282651814920256 29629140 .lf))) 282651814921312 46930644 (.nd (.nd (.nd .lf 282651814924352 34113189 .lf) 282651814924360 46959260 (.nd .lf 282651814925312 32547171 .lf)) 282651814925376 40899869 (.nd (.nd .lf 282651814925408 47813676 .lf) 282651814925416 50713360 (.nd .lf 282651815576576 16524005 .lf)))) 282651815576584 33036116 (.nd (.nd (.nd (.nd .lf 282651815576640 23344229 .lf) 282651815576648 35399885 (.nd .lf 282651815707712 35162325 .lf)) 282651815707720 43289363 (.nd (.nd .lf 282651815711808 38642220 .lf) 282651815711816 48902698 (.nd .lf 282651815837696 13928108 .lf))) 282651815837704 29657882 (.nd (.nd (.nd .lf 282651815838272 38340204 .lf) 282651815838280 46959386 (.nd .lf 282651815838720 20452637 .lf)) 282651815838752 38339308 (.nd (.nd .lf 282651815838760 46958938 .lf) 282651815838784 25172181 (.nd .lf 282651815839232 32540003 .lf)))))) 282651815839296 40903453 (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf 282651815839328 47817260 .lf) 282651815839336 50699024 .lf) 282651815841792 17073836 (.nd .lf 282651815841800 39913705 .lf)) 282651815842368 38638636 (.nd (.nd .lf 282651815842376 48895530 .lf) 282651815842816 24126181 (.nd .lf 282651815842824 41170189 .lf))) 282651815842848 38637740 (.nd (.nd (.nd .lf 282651815842856 48894186 .lf) 282651815842880 26752101 (.nd .lf 282651815842888 41993861 .lf)) 282660387684352 2901645 (.nd (.nd .lf 282660387815424 9706266 .lf) 282660387816000 28596433 (.nd .lf 282660387816480 28595985 .lf)))) 282660387819520 15472300 (.nd (.nd (.nd (.nd .lf 282660387819528 28595873 .lf) 282660387947040 28588817 (.nd .lf 282660387950592 6571661 .lf)) 282660388081664 19957413 (.nd (.nd .lf 282660388082176 32252771 .lf) 282660388082240 40702237 (.nd .lf 282660388082720 40704029 .lf))) 282660388733440 15479468 (.nd (.nd (.nd .lf 282660388733448 28588705 .lf) 282660388733952 6568077 (.nd .lf 282660388865024 19957525 .lf)) 282660388865536 32249187 (.nd (.nd .lf 282660388865600 40698653 .lf) 282660388869120 23889125 (.nd .lf 282660388869128 40704197 .lf))))) 282660388995584 22585629 (.nd (.nd (.nd (.nd (.nd .lf 282660388996640 40714781 .lf) 282660388999680 23896293 (.nd .lf 282660388999688 40714949 .lf)) 282660389000192 8144525 (.nd (.nd .lf 282660389126656 29628258 .lf) 282660389127712 46929762 (.nd .lf 282660389130752 34112748 .lf))) 282660389130760 46929706 (.nd (.nd (.nd .lf 282660389131264 25199901 .lf) 282660389131776 36245789 (.nd .lf 282660389131808 47780076 .lf)) 282660389131816 50649296 (.nd (.nd .lf 282660389131840 42078421 .lf) 282660404461568 3679005 (.nd .lf 282660404461600 15479916 .lf)))) 282660404461608 28587361 (.nd (.nd (.nd (.nd .lf 282660404461632 6567181 .lf) 282660404592640 11277667 (.nd .lf 282660404592704 19957973 .lf)) 282660404593216 37818653 (.nd (.nd .lf 282660404593696 33043242 .lf) 282660404593760 40699997 (.nd .lf 282660404596736 16520428 .lf))) 282660404596744 33043298 (.nd (.nd (.nd .lf 282660404596800 23889573 .lf) 282660404596808 40703749 (.nd .lf 282660404723744 22587421 .lf)) 282660404724256 33036074 (.nd (.nd .lf 282660404724320 40714333 .lf) 282660404727808 7349021 (.nd .lf 282660404727840 23897637 .lf)))))))) 282660404727848 40715845 (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf 282660404727872 8144077 .lf) 282660404854816 29629154 .lf) 282660404855392 46930658 (.nd .lf 282660404858880 20481253 .lf)) 282660404858912 34113196 (.nd (.nd .lf 282660404858920 46930154 .lf) 282660404858944 25200797 (.nd .lf 282660404859392 32514915 .lf))) 282660404859456 40964381 (.nd (.nd (.nd .lf 282660404859488 47781420 .lf) 282660404859496 50648848 (.nd .lf 282660404859936 41256037 .lf)) 282660404860000 42079765 (.nd (.nd .lf 282660405510144 4724389 .lf) 282660405510152 22587589 (.nd .lf 282660405510656 16524012 .lf)))) 282660405510664 33036130 (.nd (.nd (.nd (.nd .lf 282660405510720 23900325 .lf) 282660405510728 40710917 (.nd .lf 282660405511168 7345437 .lf)) 282660405511200 23901221 (.nd (.nd .lf 282660405511208 40712261 .lf) 282660405511232 8136909 (.nd .lf 282660405514240 5780581 .lf))) 282660405514248 26265221 (.nd (.nd (.nd .lf 282660405641216 13899436 .lf) 282660405641224 29629210 (.nd .lf 282660405641792 38282860 .lf)) 282660405641800 46930714 (.nd (.nd .lf 282660405642240 20481309 .lf) 282660405642272 38281964 (.nd .lf 282660405642280 46930266 .lf))))) 282660405642304 25200853 (.nd (.nd (.nd (.nd (.nd (.nd .lf 282660405642752 32511331 .lf) 282660405642816 40960797 .lf) 282660405642848 47788588 (.nd .lf 282660405642856 50641680 .lf)) 282660405645312 17045164 (.nd (.nd .lf 282660405645320 39856361 .lf) 282660405645888 38581292 (.nd .lf 282660405645896 48809514 .lf))) 282660405646336 24183525 (.nd (.nd (.nd .lf 282660405646344 41256205 .lf) 282660405646368 38580396 (.nd .lf 282660405646376 48808170 .lf)) 282660405646400 26838117 (.nd (.nd .lf 282660405646408 42079877 .lf) 282660405772288 6326485 (.nd .lf 282660405772800 22876445 .lf)))) 282660405772832 35162346 (.nd (.nd (.nd (.nd .lf 282660405772840 43289370 .lf) 282660405772864 26546461 (.nd .lf 282660405773344 26548253 .lf)) 282660405773856 41263205 (.nd (.nd .lf 282660405773920 42086933 .lf) 282660405776384 7898789 (.nd .lf 282660405776392 26548421 .lf))) 282660405776896 24187109 (.nd (.nd (.nd .lf 282660405776904 41263373 .lf) 282660405776928 38569644 (.nd .lf 282660405776936 48793834 .lf)) 282660405776960 26845285 (.nd (.nd .lf 282660405776968 42087045 .lf) 282660405777408 8458525 (.nd .lf 282660405777440 26845733 .lf)))))) 282660405777448 42087493 (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf 282660405777472 8795205 .lf) 282668977618944 8935633 .lf) 282668977885184 18105997 (.nd .lf 282668978016256 28841644 .lf)) 282668978016832 46160081 (.nd (.nd .lf 282668978017312 46159633 .lf) 282668978668544 18102413 (.nd .lf 282668978799616 28841812 .lf))) 282668978800192 46156497 (.nd (.nd (.nd .lf 282668978803712 33301228 .lf) 282668978803720 46159521 (.nd .lf 282668978930176 28841826 .lf)) 282668978931232 46152465 (.nd (.nd .lf 282668978934272 33297644 .lf) 282668978934280 46152353 (.nd .lf 282668978934784 24397453 .lf)))) 282668979065856 35656989 (.nd (.nd (.nd (.nd .lf 282668979066368 43524963 .lf) 282668979066432 49029917 (.nd .lf 282668994396160 9970531 .lf)) 282668994396224 18101517 (.nd (.nd .lf 282668994527296 28842708 .lf) 282668994528352 46155601 (.nd .lf 282668994531392 33302124 .lf))) 282668994531400 46159073 (.nd (.nd (.nd .lf 282668994658336 28842722 .lf) 282668994658912 46152017 (.nd .lf 282668994662400 19145501 .lf)) 282668994662432 33298092 (.nd (.nd .lf 282668994662440 46151009 .lf) 282668994662464 24397005 (.nd .lf 282668994793472 30151916 .lf))))) 282668994793536 35657885 (.nd (.nd (.nd (.nd (.nd .lf 282668994794048 47194909 .lf) 282668994794528 47194923 (.nd .lf 282668994794592 49031261 .lf)) 282668995444736 11802284 (.nd (.nd .lf 282668995444744 28842778 .lf) 282668995445312 33305708 (.nd .lf 282668995445320 46148321 .lf))) 282668995445760 19141917 (.nd (.nd (.nd .lf 282668995445792 33305260 .lf) 282668995445800 46147425 (.nd .lf 282668995445824 24389837 .lf)) 282668995448832 13120620 (.nd (.nd .lf 282668995448840 38815401 .lf) 282668995576832 30152028 (.nd .lf 282668995576896 35657941 .lf)))) 282668995577408 47191325 (.nd (.nd (.nd (.nd .lf 282668995580928 34349804 .lf) 282668995580936 47194979 (.nd .lf 282668995580992 41424549 .lf)) 282668995581000 49031373 (.nd (.nd .lf 282668995706880 17570005 .lf) 282668995707392 30152035 (.nd .lf 282668995707456 40117021 .lf))) 282668995707936 40118365 (.nd (.nd (.nd .lf 282668995708448 47191339 .lf) 282668995708512 49038429 (.nd .lf 282668995710976 20977317 .lf)) 282668995710984 40118477 (.nd (.nd .lf 282668995711488 34346220 .lf) 282668995711496 47191395 (.nd .lf 282668995711552 41431717 .lf))))))) 282668995711560 49038541 (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf 282668995712000 25436957 .lf) 282668995712032 41432165 .lf) 282668995712040 49038989 (.nd .lf 282668995712064 27018893 .lf)) 282668995837952 27822874 (.nd (.nd .lf 282668995838528 45386522 .lf) 282668995839008 45386074 (.nd .lf 282668995839584 50891546 .lf))) 282668995842048 30967468 (.nd (.nd (.nd .lf 282668995842056 45385962 .lf) 282668995842624 48006828 (.nd .lf 282668995842632 50891490 .lf)) 282668995843072 36472093 (.nd (.nd .lf 282668995843104 48006380 .lf) 282668995843112 50890594 (.nd .lf 282668995843136 42240213 .lf)))) 282668995843584 44110179 (.nd (.nd (.nd (.nd .lf 282668995843648 49615133 .lf) 282668995843680 51749420 (.nd .lf 282668995843688 53134984 .lf)) 282673272586240 9197777 (.nd (.nd .lf 282673272852480 18368141 .lf) 282673272983552 29103788 (.nd .lf 282673272984128 46422225 .lf))) 282673272984608 46421777 (.nd (.nd (.nd .lf 282673273635840 18364557 .lf) 282673273766912 29103956 (.nd .lf 282673273767488 46418641 .lf)) 282673273771008 33563372 (.nd (.nd .lf 282673273771016 46421665 .lf) 282673273897472 29103970 (.nd .lf 282673273898528 46414609 .lf))))) 282673273901568 33559788 (.nd (.nd (.nd (.nd (.nd .lf 282673273901576 46414497 .lf) 282673273902080 24659597 (.nd .lf 282673274033152 35919133 .lf)) 282673274033664 43787107 (.nd (.nd .lf 282673274033728 49292061 .lf) 282673289363456 10232675 (.nd .lf 282673289363520 18363661 .lf))) 282673289494592 29104852 (.nd (.nd (.nd .lf 282673289495648 46417745 .lf) 282673289498688 33564268 (.nd .lf 282673289498696 46421217 .lf)) 282673289625632 29104866 (.nd (.nd .lf 282673289626208 46414161 .lf) 282673289629696 19407645 (.nd .lf 282673289629728 33560236 .lf)))) 282673289629736 46413153 (.nd (.nd (.nd (.nd .lf 282673289629760 24659149 .lf) 282673289760768 30414060 (.nd .lf 282673289760832 35920029 .lf)) 282673289761344 47457053 (.nd (.nd .lf 282673289761824 47457067 .lf) 282673289761888 49293405 (.nd .lf 282673290412032 12064428 .lf))) 282673290412040 29104922 (.nd (.nd (.nd .lf 282673290412608 33567852 .lf) 282673290412616 46410465 (.nd .lf 282673290413056 19404061 .lf)) 282673290413088 33567404 (.nd (.nd .lf 282673290413096 46409569 .lf) 282673290413120 24651981 (.nd .lf 282673290416128 13382764 .lf)))))) 282673290416136 39077545 (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf 282673290544128 30414172 .lf) 282673290544192 35920085 .lf) 282673290544704 47453469 (.nd .lf 282673290548224 34611948 .lf)) 282673290548232 47457123 (.nd (.nd .lf 282673290548288 41686693 .lf) 282673290548296 49293517 (.nd .lf 282673290674176 17832149 .lf))) 282673290674688 30414179 (.nd (.nd (.nd .lf 282673290674752 40379165 .lf) 282673290675232 40380509 (.nd .lf 282673290675744 47453483 .lf)) 282673290675808 49300573 (.nd (.nd .lf 282673290678272 21239461 .lf) 282673290678280 40380621 (.nd .lf 282673290678784 34608364 .lf)))) 282673290678792 47453539 (.nd (.nd (.nd (.nd .lf 282673290678848 41693861 .lf) 282673290678856 49300685 (.nd .lf 282673290679296 25699101 .lf)) 282673290679328 41694309 (.nd (.nd .lf 282673290679336 49301133 .lf) 282673290679360 27281037 (.nd .lf 282673290805248 28056346 .lf))) 282673290805824 45619994 (.nd (.nd (.nd .lf 282673290806304 45619546 .lf) 282673290806880 51125018 (.nd .lf 282673290809344 31200940 .lf)) 282673290809352 45619434 (.nd (.nd .lf 282673290809920 48240300 .lf) 282673290809928 51124962 (.nd .lf 282673290810368 36705565 .lf))))) 282673290810400 48239852 (.nd (.nd (.nd (.nd (.nd .lf 282673290810408 51124066 .lf) 282673290810432 42473685 (.nd .lf 282673290810880 44311395 .lf)) 282673290810944 49816349 (.nd (.nd .lf 282673290810976 51917932 .lf) 282673290810984 53237969 (.nd .lf 282673290870784 28347162 .lf))) 282673290871360 45910810 (.nd (.nd (.nd .lf 282673290871840 45910362 .lf) 282673290872416 51415834 (.nd .lf 282673290874880 31491756 .lf)) 282673290874888 45910250 (.nd (.nd .lf 282673290875456 48531116 .lf) 282673290875464 51415778 (.nd .lf 282673290875904 36996381 .lf)))) 282673290875936 48530668 (.nd (.nd (.nd (.nd .lf 282673290875944 51414882 .lf) 282673290875968 42764501 (.nd .lf 282673290876416 44598627 .lf)) 282673290876480 50103581 (.nd (.nd .lf 282673290876512 52201132 .lf) 282673290876520 53512986 (.nd .lf 282673290876672 44896611 .lf))) 282673290876736 50401565 (.nd (.nd (.nd .lf 282673290876768 52498668 .lf) 282673290876776 53809507 (.nd .lf 282673290876784 52797996 .lf)) 282673290876792 54108716 (.nd (.nd .lf 282673290876796 54408261 .lf) 282673290876798 54707848 (.nd .lf 282673290876799 54969992 .lf))))))))))

noncomputable def D602 : BD where
  n := 6
  e := 0
  top := 2
  smax := 7
  bc := [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 16, 17, 18, 20, 24, 32, 33, 34, 36, 40, 48]
  bcl := [(0, 0), (1, 1), (2, 1), (3, 7), (4, 1), (5, 19), (6, 21), (8, 1), (9, 259), (10, 261), (12, 273), (16, 1), (17, 65539), (18, 65541), (20, 65553), (24, 65793), (32, 1), (33, 4294967299), (34, 4294967301), (36, 4294967313), (40, 4294967553), (48, 4295032833)]
  cms := [8590066218, 17180132428, 68720529520, 1099528410880, 281474994995200, 282673272586240]
  cmF := [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320]
  sc := [(0, 2459565876494606882), (1, 868082074056920076), (2, 67555025218437360), (3, 280375465148160), (4, 4294901760), (0, 2459565876494606882), (1, 868082074056920076), (2, 67555025218437360), (3, 280375465148160), (0, 2459565876494606882), (1, 868082074056920076), (2, 67555025218437360), (0, 2459565876494606882), (1, 868082074056920076), (0, 2459565876494606882)]
  tree := tree602
  canon := canon602

set_option maxRecDepth 100000 in
theorem band602 : bandP D602 := by
  unfold bandP
  decide +kernel

set_option maxRecDepth 100000 in
theorem bcl602 : bclOK D602 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem sc602 : scOK D602.n D602.sc = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem tree602ok : treeAll (nodeOK D602) D602.tree = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem cm602 : cmOK D602.n D602.cmF = true := by decide +kernel

def parts602 : List ℕ := [0, 512, 768, 64, 576, 832, 32, 544, 800, 96, 608, 864, 112, 624, 880, 8, 520, 776, 72, 584, 840, 40, 552, 808, 104, 616, 872, 120, 632, 888, 76, 588, 844, 108, 620, 876, 124, 636, 892, 554, 810, 618, 874, 634, 890, 622, 878, 638, 894, 895]

set_option maxRecDepth 100000 in
theorem parts602eq : expand (D602.bcl.take 9) 0 = parts602 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cov602_0 : ((parts602.drop 0).take 3).all (genOK (goodT D602) (D602.bcl.drop 9)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cov602_1 : ((parts602.drop 3).take 3).all (genOK (goodT D602) (D602.bcl.drop 9)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cov602_2 : ((parts602.drop 6).take 3).all (genOK (goodT D602) (D602.bcl.drop 9)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cov602_3 : ((parts602.drop 9).take 6).all (genOK (goodT D602) (D602.bcl.drop 9)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cov602_4 : ((parts602.drop 15).take 3).all (genOK (goodT D602) (D602.bcl.drop 9)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cov602_5 : ((parts602.drop 18).take 3).all (genOK (goodT D602) (D602.bcl.drop 9)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cov602_6 : ((parts602.drop 21).take 3).all (genOK (goodT D602) (D602.bcl.drop 9)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cov602_7 : ((parts602.drop 24).take 9).all (genOK (goodT D602) (D602.bcl.drop 9)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cov602_8 : ((parts602.drop 33).take 17).all (genOK (goodT D602) (D602.bcl.drop 9)) = true := by
  decide +kernel

theorem cov602_end : (parts602.drop 50).all (genOK (goodT D602) (D602.bcl.drop 9)) = true := by decide +kernel

theorem cov602_8_up : (parts602.drop 33).all (genOK (goodT D602) (D602.bcl.drop 9)) = true :=
  all_chunk _ _ 33 17 cov602_8 cov602_end

theorem cov602_7_up : (parts602.drop 24).all (genOK (goodT D602) (D602.bcl.drop 9)) = true :=
  all_chunk _ _ 24 9 cov602_7 cov602_8_up

theorem cov602_6_up : (parts602.drop 21).all (genOK (goodT D602) (D602.bcl.drop 9)) = true :=
  all_chunk _ _ 21 3 cov602_6 cov602_7_up

theorem cov602_5_up : (parts602.drop 18).all (genOK (goodT D602) (D602.bcl.drop 9)) = true :=
  all_chunk _ _ 18 3 cov602_5 cov602_6_up

theorem cov602_4_up : (parts602.drop 15).all (genOK (goodT D602) (D602.bcl.drop 9)) = true :=
  all_chunk _ _ 15 3 cov602_4 cov602_5_up

theorem cov602_3_up : (parts602.drop 9).all (genOK (goodT D602) (D602.bcl.drop 9)) = true :=
  all_chunk _ _ 9 6 cov602_3 cov602_4_up

theorem cov602_2_up : (parts602.drop 6).all (genOK (goodT D602) (D602.bcl.drop 9)) = true :=
  all_chunk _ _ 6 3 cov602_2 cov602_3_up

theorem cov602_1_up : (parts602.drop 3).all (genOK (goodT D602) (D602.bcl.drop 9)) = true :=
  all_chunk _ _ 3 3 cov602_1 cov602_2_up

theorem cov602_0_up : (parts602.drop 0).all (genOK (goodT D602) (D602.bcl.drop 9)) = true :=
  all_chunk _ _ 0 3 cov602_0 cov602_1_up

theorem cov602 : genOK (goodT D602) D602.bcl 0 = true :=
  cov_of_parts _ _ 9 _ parts602eq (all_of_drop _ _ cov602_0_up)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem can602_0 : ((D602.canon.drop 0).take 30).all (entOK D602) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem can602_1 : ((D602.canon.drop 30).take 35).all (entOK D602) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem can602_2 : ((D602.canon.drop 65).take 27).all (entOK D602) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem can602_3 : ((D602.canon.drop 92).take 32).all (entOK D602) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem can602_4 : ((D602.canon.drop 124).take 33).all (entOK D602) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem can602_5 : ((D602.canon.drop 157).take 53).all (entOK D602) = true := by
  decide +kernel

theorem can602_end : (D602.canon.drop 210).all (entOK D602) = true := by decide +kernel

theorem can602_5_up : (D602.canon.drop 157).all (entOK D602) = true :=
  all_chunk _ _ 157 53 can602_5 can602_end

theorem can602_4_up : (D602.canon.drop 124).all (entOK D602) = true :=
  all_chunk _ _ 124 33 can602_4 can602_5_up

theorem can602_3_up : (D602.canon.drop 92).all (entOK D602) = true :=
  all_chunk _ _ 92 32 can602_3 can602_4_up

theorem can602_2_up : (D602.canon.drop 65).all (entOK D602) = true :=
  all_chunk _ _ 65 27 can602_2 can602_3_up

theorem can602_1_up : (D602.canon.drop 30).all (entOK D602) = true :=
  all_chunk _ _ 30 35 can602_1 can602_2_up

theorem can602_0_up : (D602.canon.drop 0).all (entOK D602) = true :=
  all_chunk _ _ 0 30 can602_0 can602_1_up

theorem can602 : D602.canon.all (entOK D602) = true := all_of_drop _ _ can602_0_up

theorem main602 : ∀ (s : ℕ) (f : (Fin 6 → Bool) → Bool), s ≤ 7 →
    (∀ x y : Fin 6 → Bool, 0 ≤ wt x → wt y ≤ 2 → x ≤ y → f x = true → f y = true) →
    (∃ C : Circuit, FanInTwo C ∧ C.size ≤ s ∧
      ∀ x : Fin 6 → Bool, 0 ≤ wt x → wt x ≤ 2 → C.eval (List.ofFn x) = f x) →
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧
      ∀ x : Fin 6 → Bool, 0 ≤ wt x → wt x ≤ 2 → C.eval (List.ofFn x) = f x :=
  bandMain D602 band602 bcl602 sc602 cov602 tree602ok cm602 can602

end PEqualNP.Outside.L_clb_573

theorem PEqualNP.Outside.L_clb_573 : (
  ∀ (n e top s : ℕ) (f : (Fin n → Bool) → Bool),
    ((n = 5 ∧ s ≤ 8 ∧ ((e = 1 ∧ top = 2) ∨ (e = 2 ∧ top = 3) ∨ (e = 0 ∧ top = 2) ∨ (e = 1 ∧ top = 3))) ∨
      (n = 6 ∧ s ≤ 7 ∧ e = 0 ∧ top = 2)) →
    (∀ x y : Fin n → Bool, e ≤ (Finset.univ.filter (fun i : Fin n => x i = true)).card →
      (Finset.univ.filter (fun i : Fin n => y i = true)).card ≤ top → x ≤ y → f x = true → f y = true) →
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ s ∧
      ∀ x : Fin n → Bool, e ≤ (Finset.univ.filter (fun i : Fin n => x i = true)).card →
        (Finset.univ.filter (fun i : Fin n => x i = true)).card ≤ top → C.eval (List.ofFn x) = f x) →
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧
      ∀ x : Fin n → Bool, e ≤ (Finset.univ.filter (fun i : Fin n => x i = true)).card →
        (Finset.univ.filter (fun i : Fin n => x i = true)).card ≤ top → C.eval (List.ofFn x) = f x
  ) := by
  intro n e top s f hcase hmono hC
  rcases hcase with ⟨rfl, hs, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ | ⟨rfl, hs, rfl, rfl⟩
  · exact PEqualNP.Outside.L_clb_573.main512 s f hs hmono hC
  · exact PEqualNP.Outside.L_clb_573.main523 s f hs hmono hC
  · exact PEqualNP.Outside.L_clb_573.main502 s f hs hmono hC
  · exact PEqualNP.Outside.L_clb_573.main513 s f hs hmono hC
  · exact PEqualNP.Outside.L_clb_573.main602 s f hs hmono hC
