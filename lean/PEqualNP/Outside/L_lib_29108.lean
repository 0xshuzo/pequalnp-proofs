import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29108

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

def NN : List (List ℕ) := [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [0, 12], [0, 1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dp0 : List ℕ := unpack [513156697644292920778174164468140161, 96389777279627344843253707637495971, 376767363354088087865627407871713476, 383138927924012415621696056694150154, 135290130583201201503500312619713578, 511773526431771662433363713045078245, 85675438537336788156602352160310464, 340261515130699375668084545490617504, 249325688238530368096153127679561098, 468890106070146907947495321160128640, 298765085769209092339074261017767970, 94805097694509284615905638855584040, 124823102286787118384554835901126819, 470278375199970042029717796779232288, 341643418088622655957516131360574466, 125918270898201525635975766236802377, 249325730605103293540234614879226918, 340303826997776381365387964894645280, 213343426147834300967527306640755082, 298765053209514632890415405839230182, 169075834012162648486649898497880392, 14402217976743689298153878628605125, 125918272374417054885154491121963081, 97772948961556305869916622417169452, 384520422127155521415841348126277728, 511773568163884138551336231945374058, 383181782743632499830726209160025219, 127576803355648194825059993962810730, 54572398070053514930171719629117604, 458224003630112245227337653846936649, 99071023176180643021172323771548001, 298765096921821539320610762250027104, 513156697644333061972945098854738216, 341643415255838914848768104018974884, 256046487031785194317621017527594313, 218119610307631017634518346853852423, 333687550919614380377172515332858086, 44177663148370967770926965570411717, 84457224964164021585470467147536552, 44175207322102571155108961751078145, 84378639760306443345059990653280290, 249433524353863410189390019290203201, 7791427757454074003004785239994696, 332509870125323107275231734520947975, 388541252176150470736621907079343433, 210333672210141513687480068692115818, 498541675140815681365664717134300230, 210613971188700171802846204438548492, 46853796044017562088478919526490342, 46853638789641311380115604609635400, 41700727388658100883898729341650051, 3055404655170197411768056156357763, 427400057986278360315514885404460036, 298977069314881207621425714138579019, 470278375197428037819766626817780008, 170297611500150222530672083648912587, 256179876508620179613805093205312705, 298765281055496995513372836015449351, 255893062895574003242746742756976936, 170088445431323329807815127927694599, 3097278016811012200600462934708321, 384521740533297361535022010613171204, 298765281095356201293065177267286378, 176582541545807337933718443185776936, 127255721276054661813812911198706885, 127252036092146272910894856558252290, 9092038597243898353371365035313190, 426018557633408708703882769205529665, 256179875230752281495771104829145228, 298765241799296786950575059724773671, 175293381669774487541465200975851848, 460899183031280819504656175789776069, 127252036093355198730544670105047296, 5651553084324274430444501530150956, 384522016553992572663308022466020357, 470278375204420643942867331683889514, 256046568735978972768926806482099404, 127257029812710136509077457204487431, 84381172585626821233102434261442596, 389881520616165971464742060071912579, 341652567663519469091593176389550240, 427400052907386004229876950805917001, 297430175102680435634397436828686731, 384516905059631910051219340589902120, 52005685301730032631295033300124010, 376900770769718784026580659685495943, 54601912959159960709897875008684394, 208141060888279721700285587821630599, 255893035698787695006486767457177697, 170130281654761672382929022974502151, 46854941293347464183283531484697825, 84381170069813193222985341679472738, 207990179832907194205838664348533891, 470278375439259359102555315431901216, 341651259120964498697326242504381448, 470278375203211718123252702509313353, 135290130585619053142729573259321574, 5196343922798558149682743499333861, 127252035972344374328192879311263874, 381799062170211397780537714998872100, 169208780133510189326436685778682218, 169203627755514824244273293651094854, 254519130227631792656498860932366694, 340260563309517433217792167386321932, 46813229986870181377450691697673410, 254754831774563504418622906616190053, 46854946169989923180960721006728289, 255884309459149759405533987090962596, 259906605630597386091738811349571847, 427356828914664644068275410534669575, 211634282880275863820140768741596323, 293780804630110295732860813514484007, 46813229986870183757675425372017761, 96389777279616690630495630978651239, 41741253870369567573465214430290116, 6497116926628912162718335658659938, 207948306471332492547834635579690049, 9503902372694103918805661230663712, 345663250794489946430025130014999557, 427400059144351302530347678237229216, 298764185797952625242720645337320457, 426016881416915930051156012943386920, 2597863253192500356520165974937676, 97772948959129047581322293920727073, 470278375122598789574381563955675200, 427400050289086664438332383497816067, 6949627299183436253536671936610443, 41619756206568527305373129673573378, 290810459032528153766840526033820673, 298768768292692234528080000430906565, 427400052867375681432676170509691176, 169249426736330747610008008378293451, 254463388238314930168471492688750854, 3054053913922326212197258876727624, 222344849607551198758858307871507464, 298765281095356201293065177267285287, 176582541545807337933718443185776936, 127255721276054661813812911198706885, 127252154934390044307401246874177794, 5650202650178944509010938198108422, 255898497649516039870337711334328326, 255890500715194732779868635724296520, 167776539256661836658425282737384743, 84874399644717072232017519414877381, 127216349024997290967529714862797123, 57532648307912572340425992203242571, 298774245218844764677141944864899232, 427400052871118229641438075558406440, 298768890928511976131672818511518923, 294828989575029946117043920621119784, 127257029812710135318964942727814341, 170130125605829758420109834754104420, 41741569506434208724423203500461121, 13439998372351970789199898717753442, 384521740533297361532772410930071556, 513156697644226553968655344047534442, 298761521511390441210342284729785542, 129931813469860622898660864386509096, 127216345352358645936948327704892457, 57574521669824885118422670852099140, 341650073254273854061461090755215488, 470278375196259252151286286156967241, 255772717870083008404303689390725484, 97729683964055644091837343035892999, 293609483939183908111108076374172900, 297396349908350262061327294790635528, 46745023480098521145638364522064168, 384520379950033284222865921587386531, 84834080055923627159131608455426410, 379286217003654982419206996728554756, 127252194433662346181823190649771105, 168757260235242044909647880959370500, 57531338459978446208068116310732070, 255857930313217500608776269887242432, 511816748749185522515361953611777418, 14696195363914228596631100466666659, 332764782181692169697064615256689701, 6503406892528469679619205531636833, 470277024886610009091949408490363010, 255852740868572816326128577076690988, 513156655433629011495415408348890375, 131119841006187338964706712378186915, 126243112473289023845844136420973765, 56228031380797323187210041557329125, 470069008400603039122518602386051170, 420700315185260428910580570431556673, 340260246248474322380213045772257323, 207748058527047968280896699193561163, 509136854032862649207145121524813888, 255857934148118013636564459787915265, 426016893841955554201489900958983431, 169241575718227832603956922402571488, 168757255441970624083699563716714508, 57573170929824937301803345679296774, 341643653217362988530582986243997856, 468895203826426815669657174389296457, 215495693685581592567986224173913196, 503777079664508402753920519138222310, 84866793741115884981177647088473280, 170130126842521874284384317786304643, 41782093433686849270683202637367340, 12100050801961517733044556580393058]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0 : Cov NN 13 0 5 [] := leafcov NN 13 0 5 12 dp0 _ (by decide +kernel)

end PEqualNP.Outside.L_lib_29108

theorem PEqualNP.Outside.L_lib_29108 :
    let N : List (List ℕ) := [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [0, 12], [0, 1]]
∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 5 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) :=
  PEqualNP.Outside.L_lib_29108.final PEqualNP.Outside.L_lib_29108.NN 13 0 5 PEqualNP.Outside.L_lib_29108.p0
