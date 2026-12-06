import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29102

def Goal (M : List (List ℕ)) (a b : ℕ) : Prop :=
  ∃ p q : ℕ → ℕ, p 0 = a ∧ q 0 = b ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)

def Hyp (N M : List (List ℕ)) (V : ℕ) : Prop :=
  ∀ v : ℕ, v < V → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < V ∧ w ≠ v) ∧
    3 ≤ (M.getD v []).toFinset.card

def EM (M : List (List ℕ)) (E : List (ℕ × ℕ)) : Prop := ∀ e ∈ E, e.2 ∈ M.getD e.1 []

def it (f : ℕ → ℕ) (x : ℕ) : ℕ → ℕ
  | 0 => x
  | n + 1 => f (it f x n)

theorem w3 (M : List (List ℕ)) (c : ℕ → ℕ) (a b : ℕ)
    (h : ∀ v, c v ≠ 0 → ∃ u ∈ M.getD v [], c u = c v) (ha : c a = 1) (hb : c b = 2) : Goal M a b := by
  have hc : ∀ v, ∃ u, c v ≠ 0 → (u ∈ M.getD v [] ∧ c u = c v) := fun v => by
    by_cases hv : c v ≠ 0
    · obtain ⟨u, hu, e⟩ := h v hv
      exact ⟨u, fun _ => ⟨hu, e⟩⟩
    · exact ⟨0, fun h' => absurd h' hv⟩
  choose f hf using hc
  have H : ∀ x k, c x = k → k ≠ 0 → ∀ n, c (it f x n) = k := by
    intro x k hx hk n
    induction n with
    | zero => exact hx
    | succ n ih =>
      show c (f (it f x n)) = k
      rw [(hf _ (by rw [ih]; exact hk)).2, ih]
  have S : ∀ x i, c x ≠ 0 → it f x (i + 1) ∈ M.getD (it f x i) [] := by
    intro x i hx
    exact (hf _ (by rw [H x _ rfl hx i]; exact hx)).1
  refine ⟨it f a, it f b, rfl, rfl, fun i => ⟨S a i (by omega), S b i (by omega)⟩, fun i j e => ?_⟩
  have h1 := H a 1 ha (by omega) i
  have h2 := H b 2 hb (by omega) j
  rw [e] at h1
  omega

def inl (A : List ℕ) (x : ℕ) : Bool := A.any (fun y => y == x)

theorem inl_mem (A : List ℕ) (x : ℕ) (h : inl A x = true) : x ∈ A := by
  unfold inl at h
  rw [List.any_eq_true] at h
  obtain ⟨y, hy, e⟩ := h
  rw [beq_iff_eq] at e
  rw [← e]
  exact hy

theorem mem_inl (A : List ℕ) (x : ℕ) (h : x ∈ A) : inl A x = true := by
  unfold inl
  rw [List.any_eq_true]
  exact ⟨x, h, by rw [beq_iff_eq]⟩

def mem (x : ℕ) : List ℕ → Bool
  | [] => false
  | y :: l => Nat.beq y x || mem x l

theorem mem_ok : ∀ (x : ℕ) (l : List ℕ), mem x l = true → x ∈ l
  | _, [], h => by simp [mem] at h
  | x, y :: l, h => by
    rw [mem, Bool.or_eq_true] at h
    rcases h with h | h
    · rw [Nat.beq_eq] at h
      rw [h]
      exact List.Mem.head _
    · exact List.Mem.tail _ (mem_ok x l h)

def arc (N : List (List ℕ)) (E : List (ℕ × ℕ)) (v s : ℕ) : Bool :=
  mem s (N.getD v []) || E.any (fun e => Nat.beq e.1 v && Nat.beq e.2 s)

theorem arc_sound (N M : List (List ℕ)) (V : ℕ) (HM : Hyp N M V) (E : List (ℕ × ℕ)) (hE : EM M E)
    (v s : ℕ) (hv : v < V) (h : arc N E v s = true) : s ∈ M.getD v [] := by
  unfold arc at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · exact (HM v hv).1 s (mem_ok s _ h)
  · rw [List.any_eq_true] at h
    obtain ⟨e, he, h2⟩ := h
    rw [Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at h2
    have := hE e he
    rw [h2.1, h2.2] at this
    exact this

def sok (N : List (List ℕ)) (V : ℕ) (E : List (ℕ × ℕ)) (S : List ℕ) : List ℕ → List ℕ → Bool
  | v :: vs, s :: ss => Nat.blt v V && mem s S && arc N E v s && sok N V E S vs ss
  | [], [] => true
  | _, _ => false

theorem sok_sound (N M : List (List ℕ)) (V : ℕ) (HM : Hyp N M V) (E : List (ℕ × ℕ)) (hE : EM M E)
    (S : List ℕ) : ∀ (vs ss : List ℕ), sok N V E S vs ss = true → ∀ v ∈ vs, ∃ u ∈ M.getD v [], mem u S = true
  | [], [], _, _, hx => by cases hx
  | v :: vs, s :: ss, h, x, hx => by
    rw [sok, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Nat.blt_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    rcases List.mem_cons.mp hx with e | e
    · rw [e]
      exact ⟨s, arc_sound N M V HM E hE v s h1 h3, h2⟩
    · exact sok_sound N M V HM E hE S vs ss h4 x e
  | [], _ :: _, h, _, _ => by simp [sok] at h
  | _ :: _, [], h, _, _ => by simp [sok] at h

def lfok (N : List (List ℕ)) (V : ℕ) (E : List (ℕ × ℕ)) (a b : ℕ) (A SA B SB : List ℕ) : Bool :=
  mem a A && mem b B && B.all (fun v => !mem v A) && sok N V E A A SA && sok N V E B B SB

theorem lf_sound (N M : List (List ℕ)) (V : ℕ) (HM : Hyp N M V) (E : List (ℕ × ℕ)) (hE : EM M E)
    (a b : ℕ) (A SA B SB : List ℕ) (h : lfok N V E a b A SA B SB = true) : Goal M a b := by
  unfold lfok at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, hA⟩, hB⟩ := h
  have nA : ∀ x, mem x B = true → mem x A = false := fun x hx => by
    have := hd x (mem_ok x B hx)
    simpa using this
  refine w3 M (fun x => if mem x A = true then 1 else if mem x B = true then 2 else 0) a b
    (fun v hv => ?_) (by simp [ha]) (by simp [nA b hb, hb])
  by_cases h1 : mem v A = true
  · obtain ⟨u, hu, hu2⟩ := sok_sound N M V HM E hE A A SA hA v (mem_ok v A h1)
    exact ⟨u, hu, by simp [h1, hu2]⟩
  · have h3 : mem v B = true := by
      by_contra h4
      apply hv
      simp [h1, h4]
    obtain ⟨u, hu, hu2⟩ := sok_sound N M V HM E hE B B SB hB v (mem_ok v B h3)
    exact ⟨u, hu, by simp [h1, h3, hu2, nA u hu2]⟩

def rd : ℕ → List ℕ → List ℕ × List ℕ
  | 0, t => ([], t)
  | _ + 1, [] => ([], [])
  | k + 1, x :: t => (x :: (rd k t).1, (rd k t).2)

theorem rd_len : ∀ (k : ℕ) (t : List ℕ), (rd k t).1.length ≤ k
  | 0, _ => by simp [rd]
  | _ + 1, [] => by simp [rd]
  | k + 1, _ :: t => by
    have := rd_len k t
    simp [rd]
    omega

def lfk (N : List (List ℕ)) (V : ℕ) (E : List (ℕ × ℕ)) (a b : ℕ) (A SA : List ℕ) : List ℕ → Option (List ℕ)
  | k :: u => if lfok N V E a b A SA (rd k u).1 (rd k (rd k u).2).1 = true then some (rd k (rd k u).2).2
    else none
  | [] => none

theorem lfk_sound (N M : List (List ℕ)) (V : ℕ) (HM : Hyp N M V) (E : List (ℕ × ℕ)) (hE : EM M E)
    (a b : ℕ) (A SA u r : List ℕ) (h : lfk N V E a b A SA u = some r) : Goal M a b := by
  cases u with
  | nil => simp [lfk] at h
  | cons k u =>
    rw [lfk] at h
    split at h
    · rename_i hl
      exact lf_sound N M V HM E hE a b _ _ _ _ hl
    · cases h

def kids (V v : ℕ) (L : List ℕ) : List ℕ :=
  (List.range V).filter (fun w => w != v && !inl L w)

def step (N : List (List ℕ)) (V a b : ℕ) (f : List ℕ → List (ℕ × ℕ) → Option (List ℕ)) (t : List ℕ)
    (E : List (ℕ × ℕ)) : Option (List ℕ) :=
  match t with
  | 0 :: k :: t => lfk N V E a b (rd k t).1 (rd k (rd k t).2).1 (rd k (rd k t).2).2
  | 1 :: v :: l :: t =>
    if l ≤ 2 ∧ v < V then
      (kids V v (rd l t).1).foldlM (fun t' w => f t' ((v, w) :: E)) (rd l t).2
    else none
  | _ => none

def chk (N : List (List ℕ)) (V a b : ℕ) : ℕ → List ℕ → List (ℕ × ℕ) → Option (List ℕ)
  | 0, _, _ => none
  | n + 1, t, E => step N V a b (chk N V a b n) t E

theorem extra (N M : List (List ℕ)) (V : ℕ) (HM : Hyp N M V) (v : ℕ) (hv : v < V) (L : List ℕ)
    (hL : L.length ≤ 2) : ∃ w ∈ kids V v L, w ∈ M.getD v [] := by
  have h3 := (HM v hv).2.2
  have : ∃ w ∈ M.getD v [], w ∉ L := by
    by_contra hc
    have hs : (M.getD v []).toFinset ⊆ L.toFinset := by
      intro x hx
      rw [List.mem_toFinset] at hx ⊢
      by_contra hx'
      exact hc ⟨x, hx, hx'⟩
    have := Finset.card_le_card hs
    have := L.toFinset_card_le
    omega
  obtain ⟨w, hw, hn⟩ := this
  have hr := (HM v hv).2.1 w hw
  refine ⟨w, ?_, hw⟩
  unfold kids
  rw [List.mem_filter, List.mem_range]
  refine ⟨hr.1, ?_⟩
  rw [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true']
  refine ⟨hr.2, ?_⟩
  cases e : inl L w with
  | false => rfl
  | true => exact absurd (inl_mem L w e) hn

theorem fold_sound {g : List ℕ → ℕ → Option (List ℕ)} {P : ℕ → Prop}
    (hg : ∀ t r w, g t w = some r → P w) :
    ∀ (ws t r : List ℕ), ws.foldlM g t = some r → ∀ w ∈ ws, P w := by
  intro ws
  induction ws with
  | nil => intro t r _ w hw; cases hw
  | cons x xs ih =>
    intro t r h w hw
    rw [List.foldlM_cons] at h
    cases hx : g t x with
    | none => rw [hx] at h; cases h
    | some t1 =>
      rw [hx] at h
      rcases List.mem_cons.mp hw with e | e
      · subst e; exact hg _ _ _ hx
      · exact ih t1 r h w e

theorem node_sound (N M : List (List ℕ)) (V a b : ℕ) (HM : Hyp N M V)
    (f : List ℕ → List (ℕ × ℕ) → Option (List ℕ))
    (ih : ∀ (t : List ℕ) (E : List (ℕ × ℕ)) (r : List ℕ), f t E = some r → EM M E → Goal M a b)
    (v l : ℕ) (t : List ℕ) (E : List (ℕ × ℕ)) (r : List ℕ)
    (h : (if l ≤ 2 ∧ v < V then
        (kids V v (rd l t).1).foldlM (fun t' w => f t' ((v, w) :: E)) (rd l t).2
      else none) = some r) (hE : EM M E) : Goal M a b := by
  split at h
  · rename_i hc
    obtain ⟨w, hw, hm⟩ := extra N M V HM v hc.2 (rd l t).1 (Nat.le_trans (rd_len l t) hc.1)
    refine fold_sound (P := fun w => EM M ((v, w) :: E) → Goal M a b)
      (fun t' r' w h' => ih t' _ r' h') _ _ _ h w hw ?_
    intro e he
    rcases List.mem_cons.mp he with e1 | e1
    · subst e1; exact hm
    · exact hE e e1
  · cases h

theorem step_sound (N M : List (List ℕ)) (V a b : ℕ) (HM : Hyp N M V)
    (f : List ℕ → List (ℕ × ℕ) → Option (List ℕ))
    (ih : ∀ (t : List ℕ) (E : List (ℕ × ℕ)) (r : List ℕ), f t E = some r → EM M E → Goal M a b)
    (t : List ℕ) (E : List (ℕ × ℕ)) (r : List ℕ) (h : step N V a b f t E = some r) (hE : EM M E) :
    Goal M a b := by
  unfold step at h
  split at h
  · exact lfk_sound N M V HM E hE a b _ _ _ r h
  · exact node_sound N M V a b HM f ih _ _ _ E r h hE
  · cases h

theorem chk_sound (N M : List (List ℕ)) (V a b : ℕ) (HM : Hyp N M V) :
    ∀ (n : ℕ) (t : List ℕ) (E : List (ℕ × ℕ)) (r : List ℕ), chk N V a b n t E = some r → EM M E →
      Goal M a b := by
  intro n
  induction n with
  | zero => intro t E r h; simp [chk] at h
  | succ n ih =>
    intro t E r h hE
    exact step_sound N M V a b HM (chk N V a b n) ih t E r h hE

theorem main (N : List (List ℕ)) (V a b n : ℕ) (t : List ℕ) (h : (chk N V a b n t []).isSome = true) :
    ∀ M : List (List ℕ), M.length = V →
    (∀ v : ℕ, v < V → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < V ∧ w ≠ v) ∧
      3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = a ∧ q 0 = b ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  intro M _ HM
  cases e : chk N V a b n t [] with
  | none => rw [e] at h; cases h
  | some r => exact chk_sound N M V a b HM n t [] r e (fun _ h => by cases h)

def Cov (N : List (List ℕ)) (V a b : ℕ) (E : List (ℕ × ℕ)) : Prop :=
  ∀ M : List (List ℕ), Hyp N M V → EM M E → Goal M a b

theorem leafcov (N : List (List ℕ)) (V a b n : ℕ) (t : List ℕ) (E : List (ℕ × ℕ))
    (h : (chk N V a b n t E).isSome = true) : Cov N V a b E := by
  intro M HM hE
  cases e : chk N V a b n t E with
  | none => rw [e] at h; cases h
  | some r => exact chk_sound N M V a b HM n t E r e hE

theorem nodecov (N : List (List ℕ)) (V a b v : ℕ) (E : List (ℕ × ℕ)) (L ws : List ℕ) (hv : v < V)
    (hL : L.length ≤ 2) (hk : kids V v L = ws) (hc : ∀ w ∈ ws, Cov N V a b ((v, w) :: E)) :
    Cov N V a b E := by
  intro M HM hE
  obtain ⟨w, hw, hm⟩ := extra N M V HM v hv L hL
  rw [hk] at hw
  refine hc w hw M HM ?_
  intro x hx
  rcases List.mem_cons.mp hx with e1 | e1
  · subst e1; exact hm
  · exact hE x e1

theorem final (N : List (List ℕ)) (V a b : ℕ) (h : Cov N V a b []) :
    ∀ M : List (List ℕ), M.length = V →
    (∀ v : ℕ, v < V → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < V ∧ w ≠ v) ∧
      3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = a ∧ q 0 = b ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  intro M _ HM
  exact h M HM (fun _ h => by cases h)

theorem root (N : List (List ℕ)) (V a b n v : ℕ) (L : List ℕ) (cs : List (ℕ × List ℕ))
    (hv : v < V) (hL : L.length ≤ 2) (hk : kids V v L = cs.map Prod.fst)
    (hc : ∀ c ∈ cs, (chk N V a b n c.2 [(v, c.1)]).isSome = true) :
    ∀ M : List (List ℕ), M.length = V →
    (∀ v : ℕ, v < V → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < V ∧ w ≠ v) ∧
      3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = a ∧ q 0 = b ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  intro M _ HM
  obtain ⟨w, hw, hm⟩ := extra N M V HM v hv L hL
  rw [hk, List.mem_map] at hw
  obtain ⟨c, hc1, e⟩ := hw
  have h := hc c hc1
  cases e2 : chk N V a b n c.2 [(v, c.1)] with
  | none => rw [e2] at h; cases h
  | some r =>
    refine chk_sound N M V a b HM n c.2 [(v, c.1)] r e2 ?_
    intro x hx
    rcases List.mem_cons.mp hx with e1 | e1
    · subst e1
      show c.1 ∈ M.getD v []
      rw [e]
      exact hm
    · cases e1


def dec : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, x => x % 32 :: dec k (x / 32)

def unpack (ws : List ℕ) : List ℕ := ws.flatMap (dec 24)

def NN : List (List ℕ) := [[1, 3], [2, 11], [0, 13], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [1, 2], [2, 12], [0, 2], [0, 1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dp1 : List ℕ := unpack [459563920139454622114698643978158368, 1127501]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1 : Cov NN 14 7 11 [(10, 0)] := leafcov NN 14 7 11 2 dp1 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dp2 : List ℕ := unpack [55899593598520246415159933331967232, 2050]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2 : Cov NN 14 7 11 [(10, 3)] := leafcov NN 14 7 11 2 dp2 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dp3 : List ℕ := unpack [2650737876178747674274571550363872, 2]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3 : Cov NN 14 7 11 [(10, 4)] := leafcov NN 14 7 11 2 dp3 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dp4 : List ℕ := unpack [2598737040474656516029225035306176]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p4 : Cov NN 14 7 11 [(10, 5)] := leafcov NN 14 7 11 2 dp4 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dp5 : List ℕ := unpack [2537829141088567782736069367968]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5 : Cov NN 14 7 11 [(10, 6)] := leafcov NN 14 7 11 2 dp5 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dp6 : List ℕ := unpack [2478348770594339659799862400]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p6 : Cov NN 14 7 11 [(10, 7)] := leafcov NN 14 7 11 2 dp6 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dp7 : List ℕ := unpack [2478348770594374844171951232]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7 : Cov NN 14 7 11 [(10, 8)] := leafcov NN 14 7 11 2 dp7 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dp8 : List ℕ := unpack [2478348770594410028544040064]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p8 : Cov NN 14 7 11 [(10, 9)] := leafcov NN 14 7 11 2 dp8 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dp10 : List ℕ := unpack [498710388235491986253533499953841280, 0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p10 : Cov NN 14 7 11 [(6, 0), (10, 11)] := leafcov NN 14 7 11 2 dp10 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dp11 : List ℕ := unpack [16024860262639752221538443735337377, 500776883207529137715375725709504, 210531426968401995481469426356949061, 298644537734746388234270025526452454, 349719727520169885217030668548126120, 41710865000532239384248578101743842, 458225627760303028435661617250010507, 458720959533779938733169816050740268, 125064404421667768658040287364416524, 125960269211889666490502443785362529, 88273290372027411483550099263894882, 292147909789910232940675408188181506, 209356627951593175210559056268760103, 462238656398367669121595691548937280, 85835290060683098671086133533806595, 58949599203704308789586246415450240, 1583299326881317562198375462404257, 557374644284889350105459110881626241, 125104533575745313605467057984385090, 49618423124532865950824258851740833, 462238656405536035788520721273127073, 166289300335045712242991328871387139, 45435216997350050682096369401954370, 89582414747799989245566597897169223, 341559660137584122377422801896648967, 140276013643656802822534974194913283, 471408879643045315197543313969622113, 209450305151035454918995764383322149, 85721122552891865075037345181401280, 170548647242556970569955922122278304, 298765094366074361376942000316624901, 209046209259306982334845295889842472, 43338719776516535041210255668284480, 180597115481193288490742413024886883, 166237171034091970216832019940247616, 301439711784925383205477833651919969, 384237614373110492755309418817652992, 389881510628803463045374853671825770, 45433086900286010402525867501695338, 512743158670046791765501218860861666, 44257485886217422668777569096040844, 297422720163465716109468260257270788, 84496719037346392974223299820164492, 43338721014453436220983721059189831, 170054101307948624801865486138671268, 211667429686011119097613077902921099, 4346895232503646531988752636739691, 384396519144566319732519251467044933, 427232968227326248486648320104608106, 16035942740940569644441022980161931, 293409140755906560842610672669885536, 7830365730046091617610770124276770, 212926217068305876578634001796181123, 48120294209228741511013771586505792, 470278209389361937809426638056074404, 140651264945566993431212540127649900, 16035914228156013904978983126445385, 44421055661565448280961870680097888, 556025786055986223217547310921777281, 166289300335050139609024523562660259, 2682352814396347013301144785125442, 92245785450192140046201768879987747, 427229985905138915350451711097705505, 45445763482404609736555759988484491, 556118757828816633847339821286066402, 84823612036472002150087317560335372, 2650737876177528999227972716265536, 166234710005629317091910915870331906, 384605473124053980666705653968183526, 55899593790702891363200607702777991, 4345627581790265787503384415209474, 3044900572886526314127935789893700, 126075539805597444020294064417050626, 43338719776515389228743080587342215, 460862070757030047102630364165767299, 470278579659424022670557696035784044, 45433086896698567135087679352438796, 3936143086144970867255021516392674, 84496533743243635100528300515536267, 92245785526282363990366276884137031, 171387842200027255550798714738053153, 124819258714692505499992355323087936, 463536730728759756453883718064517476, 15703789763642662884099071840162819, 2683620466205500990253084962849952, 84496600306410094261463030314536996, 45433086896538932872873813378892871, 84496533702069334787892217518262498, 44421055661565697034303319090168903, 170054101307948624741282396724363425, 170590717396852044933218087897009547, 4348162883103645335750284446531981, 48490612860667245741676102278973510, 513156692932173902709552031774900364, 124630784898596949762723502325009408, 44421055661565696204472071530552385, 140642036135259973649727295325307009, 166153991067549439298894928351854988, 298602707345451791528774407542938785, 292568966582918217582934699834115468, 470278289624786113158835959035430917, 12183801352862473104201443388533036, 459560192422576464207902824982612003, 213006222664693857755490035365326220, 11685245750866229344807285548163302, 84469978328869553280562472997295235, 45433076793366695244121558932849760, 13024200046080462344435530267134178, 499841062847188797153958739055873031, 1381897740083592745680874377316354, 126075537415206406131236113349610530, 43338719776515389192679099196289415, 5315313908923354942210641885200547, 56318033453986214039232996522011842, 501129593782910598679084546490476, 92245785385186627000439219444484131, 472945347259503793553355522791444513, 44421055661566959364769569681014796, 167494953624921994677240286809522305, 127216503375967291402645560905575520, 512905383238622771896400038529663083, 4348243420611917269632122790215811, 490743430113833215128095995005125, 181779011814649866404925555707316230, 2685082171277427774465594694435968, 16036146681974726065209285575673891, 501129428199071022077074467783776, 84496533701879590382428939677304867, 209033328493196309582379168736248903, 512905384476562811181615730359898208, 253205804554251961157965293963087981, 512947255369840343193082442392207467, 384367322288651753441664653576242347, 513156505963288264428435004689756522, 84496533701852398472108906163244032, 124778693895485196764935227705427015, 16108566444611532195293325292866955, 166237322998564369956015643401687040, 507591388250878375347725422450580673, 338839290461641414901455842965625900, 470403995122756807330778871347162441, 44421055673655037329583114206413100, 132419312056017056369939358574586945, 213087074603125108488319012200258724, 302784887142100438968143558212756743, 5447420565524760118020904564430120, 83159585295191331686948852723657793, 124696348367799344154280294907911264, 166276540850682898586057470398312673, 43338719776515317953474755368983649, 210294481157499930148697148946972803, 8242343589255160538403942048994662, 45436877511363701260578807940776002, 92245785385186622425953080091642082, 415547317973435543962886057501922337, 45433086976024538123911221037345163, 512744426320647019994937899936155874, 140642036135259973649855628567392685, 85677140663866415658720755385893248, 15582095306020752861555388335589505, 2685082171277427774465388536005760, 211667464322821669251222176679561251, 296006561775530104501562599359384839, 92245785450273481219882811215879564, 293409140756140162313606708434313249, 92245785385186617491170110837326882, 209033328493196309799362539086157857, 512905383238622771896235421101035616, 515502055707039505456781856464056451, 90869441277175014402931879398506496, 181777744162840712355736977091335170, 501129582941576076864796906030176, 84496533702068485047373225020065827, 167494953624917688770308186374702151, 514174734733361275042536448404630624, 209152208312928715797667804329577472, 514328993201339977989683955350155655, 6776082954597165607521455079331873, 389881520532323777328418900432752738, 45444495755688396508532664602734954, 514486178245360607552847166695311586, 341601532299300280443676345793285131, 297425067285727493995975472265170313, 92245785448920594408976453581518120, 45433086896540140018880257272587297, 124630784900703201569205527203842274, 45433086891551264121974723697515585, 92245785385180529235619641688099042, 292110078229753552828627994496997409, 1786603769113678212679002987073632, 180597229307603642816335367275416644, 5194919022497004167547596591726658, 5283855177171022703747494047690977, 86011680380724604445257780232761697, 292071771460678932527021742667890816, 85674642896067931021369754492383276, 341643408145168792018981202579982699, 6532694039353343197963960636738569, 125969459597852004804769732390916194, 5643659858787290265335700407027715, 2684890593970291437733469505060930, 341474806623201152248641254899026980, 250585463295958468797833568455827463, 6532721513364995135063922096547072, 513145122721145157578167335322529097, 46731161190658245422124704792064362, 125969459597851907180590285760574690, 43366850761175788345805865571682308, 83244120676205706173236768137382916, 124819272152128519187970204714929507, 255844857625306690598044139794837860, 130308305776559824662324790020964459, 512947328554371328173742898949555340, 463536730728752678782484085655737475, 131283408865189734587639212988765187, 7793996419295261491999842129543308, 166331018039339728123136942648038498, 5693426443894255347017087806834720, 166331419046122635870149468427977732, 84379899983261865817317393344727072, 41621051970579238201794740804913191, 512947408789561952542299690486830212, 139143789459581573989156814196192429, 384731097115488889647384991878944928, 513156861211998483821376092686659946, 41700807894811188427363994798395396, 125915782478916464278782945873954018, 182274701302148457452398550924538212, 85916419776468961256579562498724876, 5680554505088772261116780534104224, 16036146654130434459673512648083492, 501129400354773695731266523038848, 84537098521059701812956812320933924, 58511228572705048012933947943455143, 6653944283384558643095496234729601, 170129056055899023992458794080054370, 4345627581978754805454654486478955, 166237322998564369958279532271110212, 84379904935026745329965699702163488, 41621051970579422674865154602043431, 166615413356495661835648181644700995, 384521730316330200528400960401410080, 384521730423985570644202461233125540, 298932578869104303954793216429268165, 5447420565524760118020904564430120, 83159585295191331686948852723657793, 124696348367799344154280294907911264, 166276540850682898586057470398312673, 43338719776515317953474755368983649, 210294481157499930148697148946972803, 8242343589255160538403942048994662, 46734951725997408167711432023081026, 84537098521281691346500628450981090, 100238248128755139414090806679996839, 3936573084097581320798780153529389, 166169201930229237736352289837690251, 166317109381288236919539969009523809, 507754958424451755967348531102391361, 293410414198467650207553769258910892, 57611076677594086167672013613741133, 2645667273617013657108606502312065, 58511228572711715417431492860710017, 49829094676120616181929600880836801, 208992532215473703661953742473794689, 463579864196391778278503566006391939, 464874296630719383957614604958699692, 513156695093382409048955072632887660, 513156575083280847998835453230130437, 422375244234382651315278504477960485, 166331412979459925612688584281690507, 50707296616792977695643565173213216, 167751223420060407981004896600228866, 250530907083752324691495968008407046, 172684516104848037435950834623259908, 513150193271517212114370365318638921, 5197856924931651488357738671649130, 41621051970579238245661884144458817, 83284685495413009514097595123117188, 212931163674741632712632198884338883, 470278209389374752747032000867773835, 470271759490097077953990441906249836, 140651023734657009020507994908337260, 500856113787820281838089969611114, 297422720163919063291823757852903460, 514327725548332523525578550351533452, 250584584318744710904077328347993121, 170129058545071159915898874886195205, 427567546199420140996002634688233579, 166534243265391436361247804155240843, 2645667273626833354387138435844128, 16119975300045499301632549551746113, 554360245869351282763662586788580361, 17250474292507641760390511989918114, 427525672717977656913191672025066563, 84379906133111071853102838956818699, 93547547726364756833466392333256743, 166289300335045431107785664295775267, 66]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11 : Cov NN 14 7 11 [(6, 1), (10, 11)] := leafcov NN 14 7 11 11 dp11 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dp12 : List ℕ := unpack [502604610879393106974931372200756352, 0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p12 : Cov NN 14 7 11 [(6, 3), (10, 11)] := leafcov NN 14 7 11 2 dp12 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dp13 : List ℕ := unpack [503902685094026813882063996283061376, 0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13 : Cov NN 14 7 11 [(6, 4), (10, 11)] := leafcov NN 14 7 11 2 dp13 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dp14 : List ℕ := unpack [505200759308660520789196620365366400, 0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14 : Cov NN 14 7 11 [(6, 5), (10, 11)] := leafcov NN 14 7 11 2 dp14 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dp15 : List ℕ := unpack [213021525957121573051995908383769728, 414524678]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15 : Cov NN 14 7 11 [(6, 8), (10, 11)] := leafcov NN 14 7 11 2 dp15 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dp16 : List ℕ := unpack [255887171895754998727312861803119744, 404809]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p16 : Cov NN 14 7 11 [(6, 9), (10, 11)] := leafcov NN 14 7 11 2 dp16 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dp17 : List ℕ := unpack [423380222804413998459688726436054144, 395]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p17 : Cov NN 14 7 11 [(6, 10), (10, 11)] := leafcov NN 14 7 11 2 dp17 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dp18 : List ℕ := unpack [512989204596462762231992364859196544, 0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p18 : Cov NN 14 7 11 [(6, 11), (10, 11)] := leafcov NN 14 7 11 2 dp18 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dp19 : List ℕ := unpack [514287278811096469139124988941501568, 0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19 : Cov NN 14 7 11 [(6, 12), (10, 11)] := leafcov NN 14 7 11 2 dp19 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dp20 : List ℕ := unpack [170590719954824818736096621792069697, 57562751144646885437196561807717573, 207707523618993339483343887490089355, 298643270084146160004769370874288290, 10434120062914874769193713749199048, 52014519246534931114649756743439491, 383014449062752323190821660257255682, 46730687092454359097900142740669730, 503501321353334806143883309820130, 133824725148825161929214095409612833, 124710636709250903308469211099105313, 298848672334204592120288082654305441, 462238656405536035788520721273127073, 166289300335045712242991328871387139, 45435216997350050682096369401954370, 500254263787568225726422147541281095, 166289300335045431107785665302038529, 124699280196780742172860165170168898, 125960269211889656113047818044808289, 88273290372027411483550098961871202, 292147909789910232940675614346611714, 209356627951593175210559056268760103, 462238656398367669121595691548937280, 85835290060683098671086133533806595, 141944111448445945009206587818051937, 471244129246336996510749332936759460, 547995348642315197921063967618273281, 255887211350179985724555180140265475, 213022788496264305762923402806427789, 170589252955878419894513588403967398, 554362623942646268913882379818579141, 127298004781689124205104113215604813, 292071773927041112580439146922803328, 500254263787681496015353216197767212, 41709597349932011161241154909966337, 86217166013945289661351199118820747, 166521210273800463066354634913222664, 57400491792862284924782969215130656, 209046209259306982335163435157913644, 213014778904679726549182378824305728, 213128830288876909660632950419927398, 464919770880833016756158578065584486, 515878461004967225432285946617174444, 5194916343705136561196235383472518, 293405496107169932989269222552017985, 125915782478916470043321447982596161, 5206731667390489432364005676396906, 41621051970579534547657348964457537, 430079742173879854072725473376675076, 98940173926172903291799284977107243, 557159178321369820692915453413263404, 2382407883768730657]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p20 : Cov NN 14 7 11 [(6, 13), (10, 11)] := leafcov NN 14 7 11 7 dp20 _ (by decide +kernel)

theorem p9 : Cov NN 14 7 11 [(10, 11)] :=
  nodecov NN 14 7 11 6 [(10, 11)] [2, 7] [0, 1, 3, 4, 5, 8, 9, 10, 11, 12, 13] (by decide) (by decide) (by decide)
  (fun w hw => by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dp21 : List ℕ := unpack [46746291134469330884279041555267904, 1154561378]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21 : Cov NN 14 7 11 [(10, 12)] := leafcov NN 14 7 11 2 dp21 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dp22 : List ℕ := unpack [384521730323957812497478701940738113, 5283652007671504847264941467599274, 458720959524335052205727752916087137, 500776883207498950116551900168204, 301439825687839667813668559092160580, 512780040851193627978356088560947272, 512795528404481288554873214184993121, 125020788079406552971856286609117184, 3056387317297607660615389356988580, 459640494158524658600396823278521354, 67980]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p22 : Cov NN 14 7 11 [(10, 13)] := leafcov NN 14 7 11 3 dp22 _ (by decide +kernel)

theorem p0 : Cov NN 14 7 11 [] :=
  nodecov NN 14 7 11 10 [] [1, 2] [0, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13] (by decide) (by decide) (by decide)
  (fun w hw => by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [p1, p2, p3, p4, p5, p6, p7, p8, p9, p21, p22])

end PEqualNP.Outside.L_lib_29102

theorem PEqualNP.Outside.L_lib_29102 :
    let N : List (List ℕ) := [[1, 3], [2, 11], [0, 13], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [1, 2], [2, 12], [0, 2], [0, 1]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 11 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) :=
  PEqualNP.Outside.L_lib_29102.final PEqualNP.Outside.L_lib_29102.NN 14 7 11 PEqualNP.Outside.L_lib_29102.p0
