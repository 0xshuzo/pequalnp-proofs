import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30740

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

def NN : List (List ℕ) := [[3, 4], [2, 23], [0, 24], [1, 2, 4, 5], [1, 2, 5, 6], [1, 2, 6, 7], [1, 2, 7, 8], [1, 2, 8, 9], [1, 2, 9, 10], [1, 2, 10, 11], [1, 2, 11, 12], [1, 2, 12, 13], [1, 2, 13, 14], [1, 2, 14, 15], [1, 2, 15, 16], [1, 2, 16, 17], [1, 2, 17, 18], [1, 2, 18, 19], [1, 2, 19, 20], [1, 2, 20, 21], [1, 2, 21, 22], [1, 2, 22], [1, 2], [0, 2], [0, 1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dp0 : List ℕ := unpack [470278375199656439918666415092042433, 641791664978356883506456118753212844, 427400052735639515376351160170039856, 684669987423031589730192189812061579, 427400052755664266214077356110925393, 641791664978356884189841042854851979, 427400052735639515376351297608993328, 684669987423031589730192189812061579, 470278375199053566166194656095391313, 727548309867706294659216006705559980, 513156697644313876281621230641664626, 770426632312381000216491971617242573, 556035020089006882000972281697490579, 813304954757055705793400816154493422, 598913342533682159457945972675730100, 856183277201730411370923188180043279, 641791664978356882906720371152529109, 899061599646405116948464732939602480, 684669987423031589042738541738688854, 941939922091079822526006876847099473, 727548309867706294637733080203267083, 527896120984689696792865362506601074, 770426632312381000215820630164045920, 17794827995405259931909666660636307, 813304954757055705793379836734081027, 125211777798899580798451983486999220, 856183277201730411370922532573155392, 3914135706815840129353121187174101, 899061599646405116948464712451887234, 83199106091476494192699023076595894, 941939922091079822526006876206858372, 168753472776413163841878001905310917, 237127496906739349595157568050268164, 171427045536063021710702703685181670, 256640483488007330844312497804135488, 5357095174210895248074088664868103, 298788639186950576286592559992704610, 83244158960789111464853213700008232, 341644143920821173734907782569858163, 916119365535107388631722653885279561, 171009458683945052615724876890804320, 2678575068153065664076564363746501, 727548309867706294638294583759374360, 856183277201730411370922550514864754, 43798716087148967304891286984614613, 999598314626877039381558942219960416, 298764491176084194895060881795715160, 513156697645111500217050715692312872, 125918431311698426870756114746064333, 556035020089006918894460429108567159, 770426632312381000216563475341165038, 513156697644315056873241948021544595, 727548309867706294661504125871078861, 470278375199091345098057614399033970, 684669987423031589803412003108665772, 427400052736848441195966032045035089, 641791664978356907248271134991791499, 384521729729991389232843522149304880, 598913342533682938387570415532159338, 341643389295481599316764350626743823, 556035020089031807748954453104274761, 298764491176084194907128637719888366, 513156697645111500217050715692312872, 255867747140283126737495782092979661, 470278375224577532099938178789876999, 212399933779564819329944169900128684, 427400053552406425256144058192273638, 150657902021494890932666282821498251, 384521755827846879158539259349310661, 833368877333090071725520586858213738, 341644224426857276938992756654839971, 83244158960602616072380531017657673, 298791215380105878817311730712122484, 5357095170660894328177501179062568, 256722921668977011827325960825507458, 171427045499834244729348171320599815, 239765518697769141051588384734171200, 168753474092972379009293516036940006, 1026356619404033149131793010091755524, 83199227449533893814333068832677061, 941939922091079822526006876207906948, 3920554465853084480445578788182200, 899061599646405116948464712485441666, 125498307726506006715106415724402454, 856183277201730411370922533646897216, 71098308976356924107360717055910613, 168753452095863921037429622931425345, 1343871849571663797855358511286276, 45513890636164161584748951750445059, 83198485325576943205723615532193987, 385651125177546123286687925266350212, 5357095151643498407673648189112353, 1354329966227066251004591494759522, 45513890636164161881986527156897795, 83198485644733359583985717654632899, 728342717840844746769709753965805700, 5357095151653238288544566832365601, 1364788083678949143566939573027938, 45513890636164162179224102563350531, 83198486003784328009530582542375619, 126077998506423301082941076285751428, 9129291843202033810338612249681638, 83244158960310237579810951397509123, 72339869389973178507265423134985252, 168753464512314045169772965266555201, 543938810740947801778215113521760260, 125184368717849530764542659282372343, 168754879440632443178936287249961024, 43799273085284082781777833028730977, 171427045509923689688658755081735185, 981467229308498850812990215032967232, 3920885076898847965243135157208119, 46811964850798643132010458125439106, 83078933118280611837473461934744291, 959317570605167046204012194867254434, 342775257669545208943149371243890403, 71545052311387070759025808952557698, 5287808961699137746284307873335296, 83078933118280612134711035518114913, 959317570924323462582274296989693346, 685466850332843832426171199943345891, 71545052311396810639896727595810946, 5298267079151020638846655951603712, 83078933118280612431948610924567649, 959317571243479878960536399112132258, 598913342533682177857353495942792931, 727548309867706294638320994135655951, 829084274]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0 : Cov NN 25 2 3 [] := leafcov NN 25 2 3 7 dp0 _ (by decide +kernel)

end PEqualNP.Outside.L_lib_30740

theorem PEqualNP.Outside.L_lib_30740 :
    let N : List (List ℕ) := [[3, 4], [2, 23], [0, 24], [1, 2, 4, 5], [1, 2, 5, 6], [1, 2, 6, 7], [1, 2, 7, 8], [1, 2, 8, 9], [1, 2, 9, 10], [1, 2, 10, 11], [1, 2, 11, 12], [1, 2, 12, 13], [1, 2, 13, 14], [1, 2, 14, 15], [1, 2, 15, 16], [1, 2, 16, 17], [1, 2, 17, 18], [1, 2, 18, 19], [1, 2, 19, 20], [1, 2, 20, 21], [1, 2, 21, 22], [1, 2, 22], [1, 2], [0, 2], [0, 1]]
∀ M : List (List ℕ), M.length = 25 →
  (∀ v : ℕ, v < 25 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 25 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 3 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) :=
  PEqualNP.Outside.L_lib_30740.final PEqualNP.Outside.L_lib_30740.NN 25 2 3 PEqualNP.Outside.L_lib_30740.p0
