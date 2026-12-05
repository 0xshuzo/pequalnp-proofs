import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_149Lower

section Live

variable {α : Type} [DecidableEq α]

def build (ops : α → α → Finset α) (goal : Finset α) : ℕ → Finset α → Prop
  | 0, available => goal ⊆ available
  | k + 1, available => build ops goal k available ∨
    ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧
      ∃ z ∈ ops a b, build ops goal k (insert z available)

def live (ops : α → α → Finset α) (goal : Finset α) : ℕ → Finset α → Prop
  | 0, s => s = goal
  | k + 1, s => live ops goal k s ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest)

theorem compress {ops : α → α → Finset α} {goal : Finset α} {k : ℕ} {available : Finset α}
    (h : build ops goal k available) : ∃ s ⊆ available, live ops goal k s := by
  induction k generalizing available with
  | zero =>
    exact ⟨goal, h, rfl⟩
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

theorem live_card {ops : α → α → Finset α} {goal : Finset α} {k : ℕ} {s : Finset α}
    (h : live ops goal k s) : s.card ≤ k + goal.card := by
  induction k generalizing s with
  | zero => change s = goal at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
      have htail := ih tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      have h₁ := Finset.card_insert_le a (insert b rest)
      have h₂ := Finset.card_insert_le b rest
      omega

theorem live_separates {ops : α → α → Finset α} {goal : Finset α} (D : α → Prop)
    (hd : ∃ w ∈ goal, D w) (hops : ∀ a b, ∀ z ∈ ops a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset α} (h : live ops goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = goal at h; simpa only [h] using hd
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hops a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩

theorem first_live {ops : α → α → Finset α} {goal : Finset α} {k : ℕ} {s : Finset α}
    (h : live ops goal (k + 1) s) :
    s = goal ∨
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


abbrev W := BitVec 16
def ops (x y : W) : List W := [x &&& y, x ||| y]

abbrev basicOps (a b : W) : Finset W := (ops a b).toFinset

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def possible (w : List W) (z : W) : Bool :=
  z == 0 || z == BitVec.allOnes 16 || w.any (fun u => z == u ||
    w.any (fun v => z == (u &&& v) || z == (u ||| v)))

private def bit (k : Fin 16) (z : W) : Bool := z[k.val]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 16) :
    (w.map (bit k)).getD i false = bit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), bit]

private theorem read_wire (w : List W) (i : ℕ) : w.getD i 0 = 0 ∨ w.getD i 0 ∈ w := by
  by_cases h : i < w.length
  · exact Or.inr (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt h)]

private theorem atom {ws : List W} {x : W} (hx : x = 0 ∨ x ∈ ws) : possible ws x := by
  rcases hx with rfl | hx
  · simp [possible]
  · simp only [possible, Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
    exact .inr ⟨x, hx, .inl rfl⟩

private theorem pair {ws : List W} {x y : W} (hx : x = 0 ∨ x ∈ ws) (hy : y = 0 ∨ y ∈ ws) :
    possible ws (x &&& y) ∧ possible ws (x ||| y) := by
  rcases hx with rfl | hx
  · simpa [possible] using atom hy
  rcases hy with rfl | hy
  · simpa [possible] using atom (.inr hx)
  · simp only [possible, Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
    constructor
    · exact .inr ⟨x, hx, .inr ⟨y, hy, .inl rfl⟩⟩
    · exact .inr ⟨x, hx, .inr ⟨y, hy, .inr rfl⟩⟩

private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private def legal (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2

set_option maxRecDepth 2000 in
private theorem gate_table (w ws : List W) (hw : w ⊆ ws) (g : Gate) (hg : legal g) :
    ∃ z, possible ws z ∧ ∀ k, step (w.map (bit k)) g = (w ++ [z]).map (bit k) := by
  have mem (i : ℕ) : w.getD i 0 = 0 ∨ w.getD i 0 ∈ ws :=
    (read_wire w i).imp_right (fun h => hw h)
  obtain ⟨op, args⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  change op = .and ∨ op = .or at hop
  change args.length ≤ 2 at hlen
  cases args with
  | nil =>
    rcases hop with rfl | rfl
    · exact ⟨BitVec.allOnes 16, by simp [possible], by simp [step, GateOp.eval, bit]; decide⟩
    · exact ⟨0, by simp [possible], by simp [step, GateOp.eval, bit]⟩
  | cons i tail =>
    cases tail with
    | nil =>
      rcases hop with rfl | rfl
      · exact ⟨_, atom (mem i),
          by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval]⟩
      · exact ⟨_, atom (mem i),
          by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval]⟩
    | cons j tail =>
      cases tail with
      | cons => simp at hlen
      | nil =>
        rcases hop with rfl | rfl
        · exact ⟨_, (pair (mem i) (mem j)).1,
            by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval, bit]⟩
        · exact ⟨_, (pair (mem i) (mem j)).2,
            by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval, bit]⟩

def represents (available : Finset W) (w : List W) : Prop :=
  ∀ u ∈ w, u = 0 ∨ u = BitVec.allOnes 16 ∨ u ∈ available

theorem classify {available : Finset W} {ws : List W} (hw : represents available ws)
    {z : W} (hz : possible ws z) :
    z = 0 ∨ z = BitVec.allOnes 16 ∨ z ∈ available ∨
      ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧ z ∈ basicOps a b := by
  have lift {t : W} (h : t = 0 ∨ t = BitVec.allOnes 16 ∨ t ∈ available) :
      t = 0 ∨ t = BitVec.allOnes 16 ∨ t ∈ available ∨
        ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧ t ∈ basicOps a b :=
    h.imp_right (Or.imp_right Or.inl)
  simp only [possible, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hz
  rcases hz with ((h | h) | ⟨x, hx, h | ⟨y, hy, h | h⟩⟩)
  · exact .inl h
  · exact .inr (.inl h)
  · subst z; exact lift (hw _ hx)
  · subst z
    rcases hw _ hx with rfl | rfl | hu
    · left; simp
    · rw [BitVec.allOnes_and]; exact lift (hw _ hy)
    rcases hw _ hy with rfl | rfl | hv
    · left; simp
    · rw [BitVec.and_allOnes]; exact .inr (.inr (.inl hu))
    by_cases h : x = y
    · subst h; rw [BitVec.and_self]; exact .inr (.inr (.inl hu))
    · exact .inr (.inr (.inr ⟨x, hu, y, hv, h, by simp [basicOps, ops]⟩))
  · subst z
    rcases hw _ hx with rfl | rfl | hu
    · rw [show (0 : W) ||| y = y by ext i hi; simp]; exact lift (hw _ hy)
    · right; left; exact BitVec.allOnes_or
    rcases hw _ hy with rfl | rfl | hv
    · rw [show x ||| (0 : W) = x by ext i hi; simp]; exact .inr (.inr (.inl hu))
    · right; left; exact BitVec.or_allOnes
    by_cases h : x = y
    · subst h; rw [BitVec.or_self]; exact .inr (.inr (.inl hu))
    · exact .inr (.inr (.inr ⟨x, hu, y, hv, h, by simp [basicOps, ops]⟩))


def goals : Finset W := {362, 65173}
def inputs : List W := [15,240,3840,61440,4369,8738,17476,34952]
def samp (k : Fin 16) : Fin 4 × Fin 4 := (⟨k.val / 4, by omega⟩,⟨k.val % 4, by omega⟩)
def A (u v : Fin 4) := (362 : ℕ).testBit (4 * u.val + v.val)
theorem input_rows : ∀ k : Fin 16,
  inputs.map (bit k) = PEqualNP.Represents.oneEach (samp k).1 (samp k).2 := by decide +kernel
theorem goal_rows : ∀ k : Fin 16, bit k 362 = A (samp k).1 (samp k).2 ∧
    bit k 65173 = !(A (samp k).1 (samp k).2) := by decide +kernel

private theorem finish (w : List W) (av : Finset W) (hw : represents av w) (out : ℕ)
    (z : W) (hz : z ≠ 0) (hz' : z ≠ BitVec.allOnes 16)
    (he : ∀ k, (w.map (bit k)).getD out false = bit k z) : z ∈ av := by
  have hval : w.getD out 0 = z := by
    apply BitVec.eq_of_getElem_eq
    intro i hi
    simpa only [read_bit, bit] using he ⟨i, hi⟩
  have hr := read_wire w out
  rw [hval] at hr
  rcases hr with h | hm
  · exact False.elim (hz h)
  · exact ((hw z hm).resolve_left hz).resolve_left hz'

private theorem compile (gs : List Gate) (out : W → ℕ) (hg : ∀ g ∈ gs, legal g)
    (w : List W) (av : Finset W) (hw : represents av w)
    (he : ∀ z ∈ goals, ∀ k, (gs.foldl step (w.map (bit k))).getD (out z) false = bit k z) :
    build basicOps goals gs.length av := by
  induction gs generalizing w av with
  | nil =>
    intro z hz
    exact finish w av hw (out z) z (fun eq => (by decide : (0 : W) ∉ goals) (eq ▸ hz))
      (fun eq => (by decide : BitVec.allOnes 16 ∉ goals) (eq ▸ hz)) (he z hz)
  | cons g gs ih =>
    obtain ⟨z, hz, hstep⟩ := gate_table w w (fun _ h => h) g (hg g (by simp))
    have fn := ih (fun g' h => hg g' (by simp [h])) (w ++ [z])
    have he' : ∀ t ∈ goals, ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD (out t) false = bit k t := by
      intro t ht k; simpa only [List.foldl_cons, hstep] using he t ht k
    have appendOK (h : z = 0 ∨ z = BitVec.allOnes 16 ∨ z ∈ av) : represents av (w ++ [z]) := by
      intro u hu
      rcases List.mem_append.mp hu with old | fresh
      · exact hw _ old
      · have eq : u = z := List.mem_singleton.mp fresh
        exact eq ▸ h
    rcases classify hw hz with h | h | h | ⟨a, ha, b, hb, hab, hop⟩
    · exact Or.inl (fn av (appendOK (.inl h)) he')
    · exact Or.inl (fn av (appendOK (.inr (.inl h))) he')
    · exact Or.inl (fn av (appendOK (.inr (.inr h))) he')
    · refine Or.inr ⟨a, ha, b, hb, hab, z, hop, fn (insert z av) ?_ he'⟩
      intro u hu
      rcases List.mem_append.mp hu with hu | hu
      · exact (hw _ hu).imp_right (Or.imp_right (Finset.mem_insert_of_mem ·))
      · simp_all


theorem joint_live (C : Circuit) (j : ℕ) (hg : Monotone2 C)
    (hr : PEqualNP.Represents.Represents A C)
    (hc : PEqualNP.Represents.Represents (fun u v => !(A u v)) {C with output := j}) :
    ∃ s ⊆ inputs.toFinset, live basicOps goals C.gates.length s := by
  apply compress
  apply compile C.gates (fun t => if t = 362 then C.output else j) hg inputs _
  · exact fun _ hu => .inr (.inr (List.mem_toFinset.mpr hu))
  · intro z hz k
    simp only [goals, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · rw [if_pos rfl, input_rows k, (goal_rows k).1]
      exact hr (samp k).1 (samp k).2
    · rw [if_neg (by decide), input_rows k, (goal_rows k).2]
      exact hc (samp k).1 (samp k).2


abbrev Small := BitVec 4
def localOps (a b : Small) : Finset Small := ([a &&& b, a ||| b] : List Small).toFinset
abbrev allBits : Small := BitVec.allOnes 4
def constant (w : Small) : Prop := w = 0 ∨ w = allBits
instance (w : Small) : Decidable (constant w) := inferInstanceAs (Decidable (_ ∨ _))
def weight (φ : W → Small) (x : W) : ℕ := if constant (φ x) then 1 else 0
def mass (φ : W → Small) (s : Finset W) := ∑ x ∈ s, weight φ x
def stock (φ : W → Small) (s : Finset W) := insert 0 (insert allBits (s.image φ))

theorem build_lift {T S U : Finset Small} {d : ℕ} (h : build localOps T d U) (hu : U ⊆ S) :
    build localOps T d S := by
  induction d generalizing S U with
  | zero => exact Finset.Subset.trans h hu
  | succ d ih =>
    rcases h with skip | ⟨a,ha,b,hb,hn,z,hz,tail⟩
    · exact Or.inl (ih skip hu)
    · exact Or.inr ⟨a,hu ha,b,hu hb,hn,z,hz,ih tail (Finset.insert_subset_insert _ hu)⟩

theorem weight_le (φ : W → Small) (x : W) : weight φ x ≤ 1 := by
  unfold weight; split <;> omega

theorem mass_insert_le (φ : W → Small) (r : Finset W) (a : W) :
    mass φ (insert a r) ≤ weight φ a + mass φ r := by
  by_cases h : a ∈ r
  · simp [Finset.insert_eq_of_mem h]
  · simp [mass,Finset.sum_insert h]

theorem stock_closed (φ : W → Small) {a b z : W} (hz : φ z ∈ localOps (φ a) (φ b))
    (ha : constant (φ a) ∨ constant (φ b)) :
    constant (φ z) ∨ φ z = φ a ∨ φ z = φ b := by
  simp only [localOps, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  have la (x : Small) : allBits &&& x = x := BitVec.allOnes_and
  have ra (x : Small) : x &&& allBits = x := BitVec.and_allOnes
  have lo (x : Small) : allBits ||| x = allBits := BitVec.allOnes_or
  have ro (x : Small) : x ||| allBits = allBits := BitVec.or_allOnes
  rcases hz with h|h <;> rw [h] <;>
    rcases ha with (ca|ca)|(cb|cb) <;> first | rw [ca] | rw [cb]
  all_goals (try simp only [la,ra,lo,ro]) <;> simp [constant]

theorem contract_aux (φ : W → Small) (hom : ∀ a b z, z ∈ basicOps a b → φ z ∈ localOps (φ a) (φ b))
    {T : Finset W} (nc : ∀ t ∈ T, ¬constant (φ t)) {n : ℕ} {s : Finset W}
    (h : live basicOps T n s) :
    ∃ q, build localOps (T.image φ) q (stock φ s) ∧ q + mass φ s ≤ n := by
  induction n generalizing s with
  | zero =>
    change s = T at h
    subst s
    have zero : mass φ T = 0 := Finset.sum_eq_zero fun i hi => by simp [weight,nc i hi]
    exact ⟨0,fun _ hu => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),by simp [zero]⟩
  | succ n ih =>
    rcases h with skip|⟨a,ha,b,hb,hn,z,hz,hout,r,eq,tail⟩
    · obtain ⟨q,hb,le⟩ := ih skip
      exact ⟨q,hb,by omega⟩
    · subst s
      have nz : z ∉ r := fun hr => hout (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr))
      have hz' := hom a b z hz
      obtain ⟨q,hb,le⟩ := ih tail
      have m1 := mass_insert_le φ (insert b r) a
      have m2 := mass_insert_le φ r b
      have mz : mass φ (insert z r) = weight φ z + mass φ r := by simp [mass,nz]
      rw [mz] at le
      let S := stock φ (insert a (insert b r))
      have ha' : φ a ∈ S := by simp [S,stock]
      have hb' : φ b ∈ S := by simp [S,stock]
      have lift (V : Finset Small) (hV : S ⊆ V) (hZ : φ z ∈ V) : stock φ (insert z r) ⊆ V := by
        intro x hx
        simp only [stock,Finset.image_insert,Finset.mem_insert] at hx
        rcases hx with rfl|rfl|rfl|hm
        · exact hV (by simp [S,stock])
        · exact hV (by simp [S,stock])
        · exact hZ
        · exact hV (by simp [S,stock,hm])
      by_cases c : constant (φ a) ∨ constant (φ b)
      · have got : φ z ∈ S := by
          rcases stock_closed φ hz' c with (eq|eq)|eq|eq
          · simp [S,stock,eq]
          · simp [S,stock,eq]
          · exact eq ▸ ha'
          · exact eq ▸ hb'
        refine ⟨q,build_lift hb (lift S (fun _ h => h) got),?_⟩
        by_cases ca : constant (φ a) <;> by_cases cb : constant (φ b)
        · have cz : constant (φ z) := by
            rcases stock_closed φ hz' c with h|h|h
            · exact h
            · exact h ▸ ca
            · exact h ▸ cb
          simp only [weight,if_pos ca,if_pos cb,if_pos cz] at m1 m2 le
          omega
        · simp only [weight,if_pos ca,if_neg cb] at m1 m2; omega
        · simp only [weight,if_neg ca,if_pos cb] at m1 m2; omega
        · exact False.elim (c.elim ca cb)
      · have ca : ¬constant (φ a) := fun t => c (.inl t)
        have cb : ¬constant (φ b) := fun t => c (.inr t)
        simp only [weight,if_neg ca,if_neg cb] at m1 m2
        by_cases same : φ a = φ b
        · have eq : φ z = φ a := by
            rw [← same] at hz'
            simpa [localOps] using hz'
          exact ⟨q,build_lift hb (lift S (fun _ h => h) (eq ▸ ha')),by omega⟩
        · exact ⟨q+1,Or.inr ⟨_,ha',_,hb',same,_,hz',build_lift hb (lift (insert (φ z) S)
             (fun _ h => Finset.mem_insert_of_mem h) (Finset.mem_insert_self _ _))⟩,by omega⟩


def atRow (code : Nat) (i : Fin 4) := (code >>> (4*i.val)) % 16
def proj (code : Nat) (w : W) : Small :=
  (BitVec.ofBoolListLE (List.ofFn fun i : Fin 4 => w.getLsbD (atRow code i))).cast List.length_ofFn
theorem proj_bit (code : Nat) (w : W) (i : Fin 4) :
    (proj code w).getLsbD i.val = w.getLsbD (atRow code i) := by
  simp only [proj,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  simp [i.isLt]
theorem proj_hom (code : Nat) (a b z : W) (hz : z∈basicOps a b) :
    proj code z∈localOps (proj code a) (proj code b) := by
  simp only [basicOps,ops,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hz
  simp only [localOps,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false]
  rcases hz with rfl|rfl
  · left
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [proj_bit code _ ⟨i,hi⟩, BitVec.getLsbD_and, BitVec.getLsbD_and,
      proj_bit code a ⟨i,hi⟩,proj_bit code b ⟨i,hi⟩]
  · right
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [proj_bit code _ ⟨i,hi⟩,BitVec.getLsbD_or,BitVec.getLsbD_or,
      proj_bit code a ⟨i,hi⟩,proj_bit code b ⟨i,hi⟩]
def member (bank : BitVec 16) (v : Small) := bank.getLsbD v.toNat
def put (bank : BitVec 16) (v : Small) := bank ||| ((1 : BitVec 16) <<< v.toNat)
def board (ws : List Small) : BitVec 16 := ws.foldr (fun v b => put b v) 0
theorem member_put (s : BitVec 16) (v w : Small) :
    member (put s v) w = (member s w || (v==w)) := by
  simp only [member,put,BitVec.getLsbD_or]
  congr 1
  revert v w
  decide +kernel
theorem member_board (ws : List Small) (v : Small) : member (board ws) v = true ↔ v ∈ ws := by
  induction ws with
  | nil => simp [board,member]
  | cons a ws ih =>
    simp only [board,List.foldr_cons,member_put,Bool.or_eq_true,beq_iff_eq,List.mem_cons]
    change (member (board ws) v=true ∨ a=v) ↔ _
    rw [ih]; tauto
def allSmall : List Small := List.ofFn (fun i : Fin 16 => BitVec.ofNat 4 i.val)
theorem in_allSmall (w : Small) : w ∈ allSmall := by
  revert w; decide +kernel
def ready (T : List Small) (bank : BitVec 16) := T.all fun u => member bank u
def nextSmall (bank : BitVec 16) (rec : BitVec 16 → Bool) := allSmall.any fun a =>
  member bank a && allSmall.any fun b => member bank b &&
    ([a &&& b,a ||| b] : List Small).any fun z => !(member bank z) && rec (put bank z)
def smallSearch (T : List Small) : Nat → BitVec 16 → Bool
  | 0, bank => ready T bank
  | k+1, bank => ready T bank || nextSmall bank (smallSearch T k)
def extendSmall {S : Finset Small} {k n : Nat} {T : Finset Small} (h : build localOps T k S) (le : k ≤ n) :
    build localOps T n S := by
  induction le with
  | refl => exact h
  | step _ ih => exact Or.inl ih
theorem first_build {T S : Finset Small} {k : Nat} (h : build localOps T (k+1) S) :
    T⊆S ∨ ∃ a∈S, ∃ b∈S, ∃ z∈localOps a b, z∉S ∧ build localOps T k (insert z S) := by
  induction k with
  | zero =>
    rcases h with hh|⟨a,ha,b,hb,hne,z,hz,tail⟩
    · exact Or.inl hh
    · by_cases hm : z∈S
      · rw [Finset.insert_eq_of_mem hm] at tail; exact Or.inl tail
      · exact Or.inr ⟨a,ha,b,hb,z,hz,hm,tail⟩
  | succ k ih =>
    have lift (hh : build localOps T (k+1) S) : T ⊆ S ∨
        ∃ a∈S, ∃ b∈S, ∃ z∈localOps a b, z∉S ∧ build localOps T (k+1) (insert z S) := by
      rcases ih hh with h|⟨a,ha,b,hb,z,hz,hm,ht⟩
      · exact Or.inl h
      · exact Or.inr ⟨a,ha,b,hb,z,hz,hm,Or.inl ht⟩
    rcases h with hh|⟨a,ha,b,hb,hne,z,hz,tail⟩
    · exact lift hh
    · by_cases hm : z∈S
      · rw [Finset.insert_eq_of_mem hm] at tail; exact lift tail
      · exact Or.inr ⟨a,ha,b,hb,z,hz,hm,tail⟩
def members (s : BitVec 16) := (allSmall.filter fun w => member s w).toFinset
theorem mem_members {s : BitVec 16} {w : Small} : w ∈ members s ↔ member s w=true := by
  simp [members,in_allSmall]
theorem small_complete (T : List Small) (k : Nat) (bank : BitVec 16)
    (h : build localOps T.toFinset k (members bank)) : smallSearch T k bank=true := by
  induction k generalizing bank with
  | zero =>
    apply List.all_eq_true.mpr
    exact fun v hv => mem_members.mp (h (List.mem_toFinset.mpr hv))
  | succ k ih =>
    rcases first_build h with done|⟨a,ha,b,hb,z,hz,hn,tail⟩
    · simp only [smallSearch,Bool.or_eq_true]; left
      apply List.all_eq_true.mpr
      exact fun v hv => mem_members.mp (done (List.mem_toFinset.mpr hv))
    · have eq : members (put bank z) = insert z (members bank) := by
        apply Finset.ext; intro t
        simp only [Finset.mem_insert,mem_members,member_put,Bool.or_eq_true,beq_iff_eq]
        constructor <;> rintro (h|h)
        · right; exact h
        · left; exact h.symm
        · right; exact h.symm
        · left; exact h
      simp only [smallSearch,Bool.or_eq_true]; right
      apply List.any_eq_true.mpr
      refine ⟨a,in_allSmall a,Bool.and_eq_true_iff.mpr ⟨mem_members.mp ha,?_⟩⟩
      apply List.any_eq_true.mpr
      refine ⟨b,in_allSmall b,Bool.and_eq_true_iff.mpr ⟨mem_members.mp hb,?_⟩⟩
      apply List.any_eq_true.mpr
      refine ⟨z,List.mem_toFinset.mp hz,Bool.and_eq_true_iff.mpr ⟨?_,?_⟩⟩
      · have hh : member bank z ≠ true := fun hx => hn (mem_members.mpr hx)
        cases e : member bank z <;> simp_all
      · apply ih; rw [eq]; exact tail


def subStock (u v : BitVec 16) : Bool := (u &&& v) == u
theorem subStock_iff (u v : BitVec 16) (h : subStock u v=true) : members u ⊆ members v := by
  have eq : u &&& v = u := beq_iff_eq.mp h
  intro t ht; apply mem_members.mpr
  have yes := mem_members.mp ht
  have hb := congrArg (fun x : BitVec 16 => x.getLsbD t.toNat) eq
  change (u &&& v).getLsbD t.toNat = u.getLsbD t.toNat at hb
  simp only [BitVec.getLsbD_and] at hb
  change u.getLsbD t.toNat=true at yes
  change v.getLsbD t.toNat=true
  rwa [yes,Bool.true_and] at hb

def below (xs : List (BitVec 16)) (s : BitVec 16) := xs.any (subStock s)
def goodFloor (T : List Small) (k : Nat) (xs : List (BitVec 16)) :=
  ∀ s, below xs s=true → ¬build localOps T.toFinset k (members s)
def nextFloor (T : List Small) (prev : List (BitVec 16)) (s : BitVec 16) : Bool :=
  !ready T s && !nextSmall s (fun n => !(below prev n))
theorem floor_step (T : List Small) (k : Nat) (curr prev : List (BitVec 16)) (old : goodFloor T k prev)
    (checks : curr.all (nextFloor T prev)=true) : goodFloor T (k+1) curr := by
  intro s h hs
  obtain ⟨u,hu,sub⟩ := List.any_eq_true.mp h
  have hx := build_lift hs (subStock_iff _ _ sub)
  have ok := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checks u hu)
  rcases first_build hx with done|⟨a,ha,b,hb,z,hz,hn,ht⟩
  · have rr : ready T u=true := List.all_eq_true.mpr fun v hv => mem_members.mp (done (List.mem_toFinset.mpr hv))
    simpa [rr] using ok.1
  · have eq : members (put u z) = insert z (members u) := by
      apply Finset.ext; intro t
      simp only [Finset.mem_insert,mem_members,member_put,Bool.or_eq_true,beq_iff_eq]
      grind
    have nope : below prev (put u z)=false := by
      apply Bool.eq_false_iff.mpr; intro hh
      exact old _ hh (eq.symm ▸ ht)
    have yes : nextSmall u (fun n => !(below prev n))=true := by
      apply List.any_eq_true.mpr
      refine ⟨a,in_allSmall a,Bool.and_eq_true_iff.mpr ⟨mem_members.mp ha,?_⟩⟩
      apply List.any_eq_true.mpr
      refine ⟨b,in_allSmall b,Bool.and_eq_true_iff.mpr ⟨mem_members.mp hb,?_⟩⟩
      apply List.any_eq_true.mpr
      refine ⟨z,List.mem_toFinset.mp hz,Bool.and_eq_true_iff.mpr ⟨?_,by simp [nope]⟩⟩
      have hh : member u z ≠ true := fun hh => hn (mem_members.mpr hh)
      cases h : member u z <;> simp_all
    simpa [yes] using ok.2
theorem floor_zero (T : List Small) (xs : List (BitVec 16)) (hh : xs.all (fun s => !(ready T s))=true) :
    goodFloor T 0 xs := by
  intro s h hs
  obtain ⟨u,hu,sub⟩ := List.any_eq_true.mp h
  have sup := build_lift hs (subStock_iff _ _ sub)
  have rr : ready T u=true := List.all_eq_true.mpr fun v hv => mem_members.mp (sup (List.mem_toFinset.mpr hv))
  simpa [rr] using List.all_eq_true.mp hh u hu
def stock1_0 : List (BitVec 16) := [49151, 65533]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor1_0 : goodFloor ([1, 14] : List Small) 0 stock1_0 :=
  floor_zero _ _ (by decide +kernel)
def stock1_1 : List (BitVec 16) := [43775, 43967, 44975, 48059, 49149, 56797, 62965, 64981, 65365]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor1_1 : goodFloor ([1, 14] : List Small) 1 stock1_1 :=
  floor_step _ 0 _ _ floor1_0 (by decide +kernel)
def stock1_2 : List (BitVec 16) := [43775, 43965, 44975, 48059, 48597, 56797, 62965, 65365]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor1_2 : goodFloor ([1, 14] : List Small) 2 stock1_2 :=
  floor_step _ 1 _ _ floor1_1 (by decide +kernel)
def stock1_3 : List (BitVec 16) := [43413, 43775, 44975, 48059, 56797, 62965, 65365]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor1_3 : goodFloor ([1, 14] : List Small) 3 stock1_3 :=
  floor_step _ 2 _ _ floor1_2 (by decide +kernel)
def stock1_4 : List (BitVec 16) := [43775, 44975, 48059, 56797, 62965, 65365]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor1_4 : goodFloor ([1, 14] : List Small) 4 stock1_4 :=
  floor_step _ 3 _ _ floor1_3 (by decide +kernel)
def stock1_5 : List (BitVec 16) := [43775, 44975, 48059, 56797, 62965, 65365]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor1_5 : goodFloor ([1, 14] : List Small) 5 stock1_5 :=
  floor_step _ 4 _ _ floor1_4 (by decide +kernel)
def stock1_6 : List (BitVec 16) := [43775, 44975, 48059, 56797, 62965, 65365]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor1_6 : goodFloor ([1, 14] : List Small) 6 stock1_6 :=
  floor_step _ 5 _ _ floor1_5 (by decide +kernel)
def stock1_7 : List (BitVec 16) := [43775, 44975, 48059, 56797, 62965, 65365]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor1_7 : goodFloor ([1, 14] : List Small) 7 stock1_7 :=
  floor_step _ 6 _ _ floor1_6 (by decide +kernel)
def stock1_8 : List (BitVec 16) := [43775, 44975, 48059, 56797, 62965, 65365]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor1_8 : goodFloor ([1, 14] : List Small) 8 stock1_8 :=
  floor_step _ 7 _ _ floor1_7 (by decide +kernel)
def stock1_9 : List (BitVec 16) := [43775, 44975, 48059, 56797, 62965, 65365]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor1_9 : goodFloor ([1, 14] : List Small) 9 stock1_9 :=
  floor_step _ 8 _ _ floor1_8 (by decide +kernel)
def stock1_10 : List (BitVec 16) := [43775, 44975, 48059, 56797, 62965, 65365]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor1_10 : goodFloor ([1, 14] : List Small) 10 stock1_10 :=
  floor_step _ 9 _ _ floor1_9 (by decide +kernel)
def stock1_11 : List (BitVec 16) := [43775, 44975, 48059, 56797, 62965, 65365]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor1_11 : goodFloor ([1, 14] : List Small) 11 stock1_11 :=
  floor_step _ 10 _ _ floor1_10 (by decide +kernel)
def stock3_0 : List (BitVec 16) := [61439, 65527]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor3_0 : goodFloor ([3, 12] : List Small) 0 stock3_0 :=
  floor_zero _ _ (by decide +kernel)
def stock3_1 : List (BitVec 16) := [44799, 45039, 52991, 53231, 61431, 63475, 63477, 65395, 65397]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor3_1 : goodFloor ([3, 12] : List Small) 1 stock3_1 :=
  floor_step _ 0 _ _ floor3_0 (by decide +kernel)
def stock3_2 : List (BitVec 16) := [36591, 43775, 44791, 44975, 45031, 52479, 52983, 53199, 53223, 59379, 59381, 61299, 61301, 62451, 62965, 63345, 65331, 65365]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor3_2 : goodFloor ([3, 12] : List Small) 2 stock3_2 :=
  floor_step _ 1 _ _ floor3_1 (by decide +kernel)
def stock3_3 : List (BitVec 16) := [36583, 42739, 42741, 42979, 42981, 43775, 44659, 44661, 44899, 44901, 44975, 50931, 50933, 51171, 51173, 52479, 52851, 52853, 53091, 53093, 53199, 59249, 62451, 62965, 65331, 65365]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor3_3 : goodFloor ([3, 12] : List Small) 3 stock3_3 :=
  floor_step _ 2 _ _ floor3_2 (by decide +kernel)
def stock3_4 : List (BitVec 16) := [34531, 34533, 36451, 36453, 42609, 42849, 43775, 44975, 50801, 51041, 52479, 53199, 62451, 62965, 65331, 65365]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor3_4 : goodFloor ([3, 12] : List Small) 4 stock3_4 :=
  floor_step _ 3 _ _ floor3_3 (by decide +kernel)
def stock3_5 : List (BitVec 16) := [34401, 43775, 44975, 52479, 53199, 62451, 62965, 65331, 65365]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor3_5 : goodFloor ([3, 12] : List Small) 5 stock3_5 :=
  floor_step _ 4 _ _ floor3_4 (by decide +kernel)
def stock3_6 : List (BitVec 16) := [43775, 44975, 52479, 53199, 62451, 62965, 65331, 65365]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor3_6 : goodFloor ([3, 12] : List Small) 6 stock3_6 :=
  floor_step _ 5 _ _ floor3_5 (by decide +kernel)
def stock3_7 : List (BitVec 16) := [43775, 44975, 52479, 53199, 62451, 62965, 65331, 65365]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor3_7 : goodFloor ([3, 12] : List Small) 7 stock3_7 :=
  floor_step _ 6 _ _ floor3_6 (by decide +kernel)
def stock3_8 : List (BitVec 16) := [43775, 44975, 52479, 53199, 62451, 62965, 65331, 65365]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor3_8 : goodFloor ([3, 12] : List Small) 8 stock3_8 :=
  floor_step _ 7 _ _ floor3_7 (by decide +kernel)
def stock3_9 : List (BitVec 16) := [43775, 44975, 52479, 53199, 62451, 62965, 65331, 65365]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor3_9 : goodFloor ([3, 12] : List Small) 9 stock3_9 :=
  floor_step _ 8 _ _ floor3_8 (by decide +kernel)
def stock3_10 : List (BitVec 16) := [43775, 44975, 52479, 53199, 62451, 62965, 65331, 65365]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor3_10 : goodFloor ([3, 12] : List Small) 10 stock3_10 :=
  floor_step _ 9 _ _ floor3_9 (by decide +kernel)
def stock3_11 : List (BitVec 16) := [43775, 44975, 52479, 53199, 62451, 62965, 65331, 65365]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor3_11 : goodFloor ([3, 12] : List Small) 11 stock3_11 :=
  floor_step _ 10 _ _ floor3_10 (by decide +kernel)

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

theorem ops_swap (a b : W) : basicOps a b = basicOps b a := by
  ext z
  simp [basicOps, ops, BitVec.and_comm, BitVec.or_comm]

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


def unitSep (i j : Nat) (w : W) := w.getLsbD i && !(w.getLsbD j)
theorem unitSep_gate (i j : Nat) (a b z : W) (h : z ∈ basicOps a b)
    (hd : unitSep i j z = true) : unitSep i j a = true ∨ unitSep i j b = true := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at h
  unfold unitSep at hd ⊢
  rcases h with rfl | rfl <;> revert hd <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or] <;>
    cases a.getLsbD i <;> cases a.getLsbD j <;>
    cases b.getLsbD i <;> cases b.getLsbD j <;> simp

def cover (pairs : List (Nat × Nat)) (ws : List W) : Bool :=
  pairs.all fun ij => ws.any (unitSep ij.1 ij.2)

def validPairs (T : Finset W) (pairs : List (Nat × Nat)) : Prop :=
  ∀ ij ∈ pairs, ∃ w ∈ T, unitSep ij.1 ij.2 w = true

theorem cover_live {T : Finset W} {pairs : List (Nat × Nat)} (hp : validPairs T pairs)
    {k : Nat} {ws : List W} (h : live basicOps T k ws.toFinset) : cover pairs ws = true := by
  apply List.all_eq_true.mpr
  intro ij hij
  obtain ⟨w,hw,hd⟩ := live_separates (fun v => unitSep ij.1 ij.2 v = true)
    (hp ij hij) (unitSep_gate ij.1 ij.2) h
  exact List.any_eq_true.mpr ⟨w,List.mem_toFinset.mp hw,hd⟩

def finalBank (T ws : List W) : Bool := T.all fun w => ws.contains w

theorem finalBank_true {T ws : List W} (hd : ws.toFinset=T.toFinset) : finalBank T ws=true := by
  apply List.all_eq_true.mpr
  intro w hw
  apply List.contains_iff_mem.mpr
  exact List.mem_toFinset.mp (hd.symm ▸ List.mem_toFinset.mpr hw)

def stepTest (ws : List W) (next : List W → Bool) :=
  (pairs ws).any fun (a,b,r) =>
    (ops a b).any fun z => !(ws.contains z) && (keepChoices a b r).any fun kept => next (z::kept)

theorem stepTest_pos {T : Finset W} {ws : List W} (hn : ws.Nodup) {k : Nat}
    (h : live basicOps T (k+1) ws.toFinset) (nd : ws.toFinset ≠ T)
    (next : List W → Bool) (ht : ∀ xs, xs.Nodup → live basicOps T k xs.toFinset → next xs=true) :
    stepTest ws next=true := by
  rcases first_live h with done|⟨a,ha,b,hb,hab,z,hz,hout,needed,hs,tail⟩
  · exact False.elim (nd done)
  obtain ⟨r,hm,hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
  have go {a b : W} (perm : ws.Perm (a::b::r)) (hs : ws.toFinset=insert a (insert b needed))
      (hz : z∈basicOps a b) : (ops a b).any (fun z => !(ws.contains z) &&
      (keepChoices a b r).any (fun kept => next (z::kept))) = true := by
    obtain ⟨kept,hk,hnd,heq⟩ := recover_kept perm hn hs
    have hneg : z ∉ ws := fun hh => hout (List.mem_toFinset.mpr hh)
    have hneg' : z ∉ kept := by
      intro hh; apply hout; rw [hs]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (heq ▸ List.mem_toFinset.mpr hh))
    have hst : live basicOps T k (z::kept).toFinset := by simpa only [List.toFinset_cons, heq] using tail
    apply List.any_eq_true.mpr
    refine ⟨z,List.mem_toFinset.mp hz,?_⟩
    apply Bool.and_eq_true_iff.mpr
    exact ⟨by simpa using hneg,List.any_eq_true.mpr ⟨kept,hk,ht _ (List.nodup_cons.mpr ⟨hneg',hnd⟩) hst⟩⟩
  apply List.any_eq_true.mpr
  rcases hm with hh|hh
  · exact ⟨(a,b,r),hh,go hp hs hz⟩
  · exact ⟨(b,a,r),hh,go (hp.trans (.swap _ _ _)) (by rw [hs,Finset.insert_comm]) (ops_swap a b ▸ hz)⟩

def search (T : List W) (ps : List (Nat × Nat)) : Nat → List W → Bool
  | 0, ws => finalBank T ws
  | k+1, ws => decide (ws.length ≤ k+1+T.length) && cover ps ws && (finalBank T ws || stepTest ws (search T ps k))

theorem search_live (T : List W) (ps : List (Nat × Nat)) (hp : validPairs T.toFinset ps)
    (k : Nat) (ws : List W) (hn : ws.Nodup) (hl : live basicOps T.toFinset k ws.toFinset) :
    search T ps k ws=true := by
  induction k generalizing ws with
  | zero => exact finalBank_true hl
  | succ k ih =>
    have hc := live_card hl
    rw [List.toFinset_card_of_nodup hn] at hc
    have hs : T.toFinset.card ≤ T.length := List.toFinset_card_le T
    have hw : ws.length ≤ k+1+T.length := by omega
    simp only [search, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true]
    refine ⟨⟨hw,cover_live hp hl⟩,?_⟩
    by_cases done : ws.toFinset=T.toFinset
    · exact Or.inl (finalBank_true done)
    · exact Or.inr (stepTest_pos hn hl done _ ih)

theorem all_start (T : List W) (ps : List (Nat × Nat)) (hp : validPairs T.toFinset ps)
    (ins : List W) (hn : ins.Nodup) (k : Nat)
    (h : ∃ s ⊆ ins.toFinset, live basicOps T.toFinset k s) :
    ins.sublists.any (search T ps k)=true := by
  obtain ⟨s,hsub,hl⟩ := h
  let ws := ins.filter (fun w => decide (w∈s))
  have he : ws.toFinset=s := by
    ext v
    simp only [ws,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => h.2,fun hv => ⟨List.mem_toFinset.mp (hsub hv),hv⟩⟩
  apply List.any_eq_true.mpr
  exact ⟨ws,List.mem_sublists.mpr List.filter_sublist,search_live T ps hp k ws (hn.filter _) (he ▸ hl)⟩

def targets : List W := [362,65173]
def flags : List (Nat × Nat) :=
  ((List.range 16).flatMap fun i => (List.range 16).map fun j => (i,j)).filter
    fun ij => targets.any (unitSep ij.1 ij.2)
theorem valid_flags : validPairs targets.toFinset flags := by
  intro ij hij
  obtain ⟨_, hh⟩ := List.mem_filter.mp hij
  obtain ⟨z,hz,good⟩ := List.any_eq_true.mp hh
  exact ⟨z,List.mem_toFinset.mpr hz,good⟩
theorem lift_live_budget {d n : Nat} {T s : Finset W} (h : live basicOps T d s) (le : d≤n) :
    live basicOps T n s := by
  induction le with
  | refl => exact h
  | step _ ih => exact Or.inl ih
theorem force_search {C : Circuit} {j k : Nat} (hm : Monotone2 C) (hs : C.size ≤ k)
    (hf : PEqualNP.Represents.Represents A C)
    (hc : PEqualNP.Represents.Represents (fun u v => !(A u v)) {C with output := j}) :
    inputs.sublists.any (search targets flags k)=true := by
  obtain ⟨s,hu,hl⟩ := joint_live C j hm hf hc
  apply all_start targets flags valid_flags inputs (by decide) k
  exact ⟨s,hu,by simpa [goals,targets] using lift_live_budget hl hs⟩


def shape (b : Bool) : List Small := if b then [3,12] else [1,14]
def floors (b : Bool) : Nat → List (BitVec 16)
  | 0 => if b then stock3_0 else stock1_0
  | 1 => if b then stock3_1 else stock1_1
  | 2 => if b then stock3_2 else stock1_2
  | 3 => if b then stock3_3 else stock1_3
  | 4 => if b then stock3_4 else stock1_4
  | 5 => if b then stock3_5 else stock1_5
  | 6 => if b then stock3_6 else stock1_6
  | 7 => if b then stock3_7 else stock1_7
  | 8 => if b then stock3_8 else stock1_8
  | 9 => if b then stock3_9 else stock1_9
  | 10 => if b then stock3_10 else stock1_10
  | 11 => if b then stock3_11 else stock1_11
  | _ => []
theorem floors_safe (b : Bool) (k : Nat) : goodFloor (shape b) k (floors b k) := by
  by_cases lim : k ≤ 11
  · interval_cases k <;> cases b <;> first
    | exact floor1_0
    | exact floor3_0
    | exact floor1_1
    | exact floor3_1
    | exact floor1_2
    | exact floor3_2
    | exact floor1_3
    | exact floor3_3
    | exact floor1_4
    | exact floor3_4
    | exact floor1_5
    | exact floor3_5
    | exact floor1_6
    | exact floor3_6
    | exact floor1_7
    | exact floor3_7
    | exact floor1_8
    | exact floor3_8
    | exact floor1_9
    | exact floor3_9
    | exact floor1_10
    | exact floor3_10
    | exact floor1_11
    | exact floor3_11
  · have e : ∃ n, k=n+12 := ⟨k-12,by omega⟩
    obtain ⟨n,rfl⟩ := e
    intro s h; simp [floors,below] at h

def imageTargets (T : List W) (code : Nat) := (T.map (proj code)).toFinset
def gateCredit (ws : List W) (code : Nat) := mass (proj code) ws.toFinset
def projectedStock (ws : List W) (code : Nat) := board (0::allBits::ws.map (proj code))
def checkCut (T : List W) (k : Nat) (ws : List W) (b : Bool) (code : Nat) : Bool :=
  decide (imageTargets T code = (shape b).toFinset) &&
   (decide (k < gateCredit ws code) || below (floors b (k-gateCredit ws code)) (projectedStock ws code))
theorem checkCut_sound (T : List W) (k : Nat) (ws : List W) (b : Bool) (code : Nat)
    (chk : checkCut T k ws b code=true) : ¬live basicOps T.toFinset k ws.toFinset := by
  intro h
  have H := Bool.and_eq_true_iff.mp chk
  have im : T.toFinset.image (proj code) = (shape b).toFinset := by
    have eq := of_decide_eq_true H.1
    change imageTargets T code = (shape b).toFinset at eq
    rw [←eq]; ext t; simp [imageTargets]
  have nc : ∀ t∈T.toFinset, ¬constant (proj code t) := by
    intro t ht hc
    have hm : proj code t ∈ (shape b).toFinset := im ▸ Finset.mem_image_of_mem _ ht
    have nn : ∀ u ∈ (shape b).toFinset, ¬constant u := by cases b <;> decide +kernel
    exact nn _ hm hc
  obtain ⟨q,hb,le⟩ := contract_aux (proj code) (proj_hom code) nc h
  change q + gateCredit ws code ≤ k at le
  have casesCut := H.2
  rw [Bool.or_eq_true] at casesCut
  rcases casesCut with cc|bad
  · have := of_decide_eq_true cc; omega
  · apply floors_safe b _ _ bad
    apply extendSmall _ (show q ≤ k-gateCredit ws code by omega)
    rw [im] at hb
    apply build_lift hb
    intro v hv
    apply mem_members.mpr
    apply (member_board _ _).mpr
    simpa [stock] using hv

theorem blockedConst {T : Finset W} (nc : ∀ w ∈ T, w ≠ 0 ∧ w ≠ BitVec.allOnes 16)
    {k : Nat} {s : Finset W} (h : live basicOps T k s) :
    ∀ w∈s, w≠0 ∧ w≠BitVec.allOnes 16 := by
  induction k generalizing s with
  | zero => change s=T at h; exact h ▸ nc
  | succ k ih =>
    rcases h with h|⟨a,ha,b,hb,hn,z,hz,notOld,r,eq,tail⟩
    · exact ih h
    · intro w hw
      by_cases hr : w∈r
      · exact ih tail w (Finset.mem_insert_of_mem hr)
      · have hp : w=a ∨ w=b := by rw [eq] at hw; simpa [hr] using hw
        have child := ih tail z (Finset.mem_insert_self _ _)
        have za : z ≠ a := fun h => notOld (h ▸ ha)
        have zb : z ≠ b := fun h => notOld (h ▸ hb)
        simp only [basicOps,ops,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hz
        have la (x : W) : BitVec.allOnes 16 &&& x=x := BitVec.allOnes_and
        have ra (x : W) : x &&& BitVec.allOnes 16=x := BitVec.and_allOnes
        have lo (x : W) : BitVec.allOnes 16 ||| x=BitVec.allOnes 16 := BitVec.allOnes_or
        have ro (x : W) : x ||| BitVec.allOnes 16=BitVec.allOnes 16 := BitVec.or_allOnes
        rcases hp with rfl|rfl <;> constructor <;> intro bad <;>
          rcases hz with hz|hz <;> rw [bad] at hz <;>
          (try simp only [la,ra,lo,ro] at hz) <;> simp_all



theorem nonconstantList (T : List W)
    (small : T.all (fun w => decide (w≠0 ∧ w≠BitVec.allOnes 16))=true) :
    ∀ w ∈ T.toFinset, w≠0 ∧ w≠BitVec.allOnes 16 := by
  intro w hw
  exact of_decide_eq_true (List.all_eq_true.mp small w (List.mem_toFinset.mp hw))

def sortBank (ws : List W) := ws.insertionSort (fun a b => a.toNat ≤ b.toNat)
def bankLT : List W → List W → Bool
  | [],[] => false
  | [],_::_ => true
  | _::_,[] => false
  | a::aa,b::bb => decide (a.toNat < b.toNat) || ((a==b) && bankLT aa bb)
inductive Cache where
  | leaf
  | node (src : List W) (tag : Nat) (left right : Cache)
def Cache.contains : Cache → List W → Bool
  | .leaf,_ => false
  | .node src _ l r,ws => if src=ws then true else if bankLT ws src then l.contains ws else r.contains ws
def Cache.inspect (p : List W → Nat → Bool) : Cache → Bool
  | .leaf => true
  | .node src tag l r => p src tag && l.inspect p && r.inspect p
theorem Cache.sound {p : List W → Nat → Bool} {tree : Cache} (hp : tree.inspect p=true)
    (ws : List W) (hit : tree.contains ws=true) : ∃ tag,p ws tag=true := by
  induction tree with
  | leaf => simp [Cache.contains] at hit
  | node src tag l r ihL ihR =>
    simp only [Cache.inspect,Bool.and_eq_true] at hp
    change (if src=ws then true else if bankLT ws src then l.contains ws else r.contains ws)=true at hit
    split at hit
    · rename_i eq; exact ⟨tag,eq ▸ hp.1.1⟩
    · split at hit
      · exact ihL hp.1.2 hit
      · exact ihR hp.2 hit

def knownSafe (T : List W) (k : Nat) (tree : Cache) := ∀ w, tree.contains w=true →
  w.Nodup → ¬live basicOps T.toFinset k w.toFinset

def candidate (T : List W) (flags : List (Nat × Nat)) (k : Nat) (prev : Cache) (ws : List W) :=
  decide (ws.length ≤ k+T.length) && !(ws.contains 0 || ws.contains (BitVec.allOnes 16)) &&
    cover flags ws && (if k=0 then finalBank T ws else !(prev.contains (sortBank ws)))

theorem candidate_live (T : List W) (ps : List (Nat × Nat)) (hp : validPairs T.toFinset ps)
    (nc : ∀ w∈T.toFinset,w≠0 ∧ w≠BitVec.allOnes 16) (k : Nat) (prev : Cache)
    (old : knownSafe T k prev) {ws : List W} (hn : ws.Nodup) (h : live basicOps T.toFinset k ws.toFinset) :
    candidate T ps k prev ws=true := by
  have cap := live_card h
  rw [List.toFinset_card_of_nodup hn] at cap
  have len := List.toFinset_card_le T
  have clip := blockedConst nc h
  have hz : (0 : W) ∉ ws := fun e => (clip _ (List.mem_toFinset.mpr e)).1 rfl
  have ho : BitVec.allOnes 16 ∉ ws := fun e => (clip _ (List.mem_toFinset.mpr e)).2 rfl
  simp only [candidate,Bool.and_eq_true]
  refine ⟨⟨⟨by exact decide_eq_true (by omega),by simp [hz,ho] <;> exact ⟨hz,ho⟩⟩,cover_live hp h⟩,?_⟩
  split
  · rename_i eq; subst k; exact finalBank_true h
  · have sort : (sortBank ws).Perm ws := List.perm_insertionSort _ _
    have eq : (sortBank ws).toFinset=ws.toFinset := by ext u; exact List.mem_toFinset.trans (sort.mem_iff.trans List.mem_toFinset.symm)
    have no : prev.contains (sortBank ws) ≠ true := fun hit => old _ hit (sort.nodup_iff.mpr hn) (eq.symm ▸ h)
    cases e : prev.contains (sortBank ws) <;> simp_all

def audit (T : List W) (ps : List (Nat×Nat)) (k : Nat) (prev : Cache) (ws : List W) (tag : Nat) :=
  if tag=0 then !(finalBank T ws || stepTest ws (candidate T ps k prev))
  else checkCut T (k+1) ws (decide (65536 ≤ tag-1)) ((tag-1) % 65536)
theorem safe_layer (T : List W) (ps : List (Nat × Nat)) (hp : validPairs T.toFinset ps)
    (nc : ∀ w∈T.toFinset,w≠0 ∧ w≠BitVec.allOnes 16) (k : Nat) (prev next : Cache) (old : knownSafe T k prev)
    (ok : next.inspect (audit T ps k prev)=true) : knownSafe T (k+1) next := by
  intro ws hit hn h
  obtain ⟨tag,good⟩ := Cache.sound ok ws hit
  by_cases eq : tag=0
  · simp only [audit,if_pos eq,Bool.not_eq_true'] at good
    have yes : (finalBank T ws || stepTest ws (candidate T ps k prev))=true := by
      rw [Bool.or_eq_true]
      by_cases done : ws.toFinset=T.toFinset
      · exact Or.inl (finalBank_true done)
      · exact Or.inr (stepTest_pos hn h done _ (fun xs hnd run => candidate_live T ps hp nc k prev old hnd run))
    simp_all
  · simp only [audit,if_neg eq] at good
    exact checkCut_sound _ _ _ _ _ good h

def pairList (T : List W) (m : Nat) :=
  ((List.range m).flatMap fun i => (List.range m).map fun j => (i,j)).filter
    fun ij => T.any (unitSep ij.1 ij.2)
theorem pairList_ok (T : List W) (m : Nat) : validPairs T.toFinset (pairList T m) := by
  intro ij hij
  obtain ⟨_,hh⟩ := List.mem_filter.mp hij
  obtain ⟨z,hz,ok⟩ := List.any_eq_true.mp hh
  exact ⟨z,List.mem_toFinset.mpr hz,ok⟩

namespace Minor0
def minorT := ([84, 65451] : List W)
def minorRaw := ([65031, 56, 448, 65097, 146, 292] : List W)
def minorPairs := pairList minorT 9

inductive Blob where
  | data (word : Nat)
  | branch (cut : Nat) (left right : Blob)
def Blob.read : Blob → Nat → Nat
  | .data w,_ => w
  | .branch m a b,i => if i < m then a.read i else b.read (i-m)
def grab (t : Blob) (i : Nat) := (t.read (i/8) >>> (7*(i%8))) % 128
def bankHash (ws : List W) := (ws.foldl (fun (h : Nat) w =>
  let x := w.toNat % 512 + 47
  h+(x*x*x*x*x)%4294967291) 0)%4294967291
def coord (i : Fin 16) (m code : Nat) :=
  (code >>> (4*(if i.val<m then i.val else 0))) % 16
def rect (m code : Nat) (w : W) : W :=
  (BitVec.ofBoolListLE (List.ofFn fun i : Fin 16 => w.getLsbD (coord i m code))).cast List.length_ofFn
theorem rect_bit (m code : Nat) (w : W) (i : Fin 16) :
    (rect m code w).getLsbD i.val = w.getLsbD (coord i m code) := by
  simp only [rect,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  simp [i.isLt]
def permAnd (f : W → W) := ∀ a b, f (a &&& b) = f a &&& f b
def permOr (f : W → W) := ∀ a b, f (a ||| b) = f a ||| f b
theorem rectAnd (c : Nat) : permAnd (rect 9 c) := by
  intro a b
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [rect_bit 9 c _ ⟨i,hi⟩,BitVec.getLsbD_and,BitVec.getLsbD_and,rect_bit 9 c a ⟨i,hi⟩,rect_bit 9 c b ⟨i,hi⟩]
theorem rectOr (c : Nat) : permOr (rect 9 c) := by
  intro a b
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [rect_bit 9 c _ ⟨i,hi⟩,BitVec.getLsbD_or,BitVec.getLsbD_or,rect_bit 9 c a ⟨i,hi⟩,rect_bit 9 c b ⟨i,hi⟩]
theorem liveImage (f g : W → W) (fa : permAnd f) (fo : permOr f) (ga : permAnd g) (go : permOr g)
    {k : Nat} {T s : Finset W} (fix : ∀ w∈s, g (f w)=w) (h : live basicOps T k s) :
    live basicOps (T.image f) k (s.image f) := by
  induction k generalizing s with
  | zero => change s=T at h; rw [h]; rfl
  | succ k ih =>
    rcases h with prev|⟨a,ha,b,hb,ab,z,hz,nz,r,eq,tail⟩
    · exact Or.inl (ih fix prev)
    have inj {x y : W} (xfix : g (f x)=x) (yfix : g (f y)=y) (eq : f x=f y) : x=y := by
      exact xfix.symm.trans ((congrArg g eq).trans yfix)
    have facts : f z ∈ basicOps (f a) (f b) ∧ g (f z)=z := by
      simp only [basicOps,ops,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hz ⊢
      rcases hz with h|h
      · subst z; exact ⟨Or.inl (fa a b),by rw [fa a b,ga (f a) (f b),fix _ ha,fix _ hb]⟩
      · subst z; exact ⟨Or.inr (fo a b),by rw [fo a b,go (f a) (f b),fix _ ha,fix _ hb]⟩
    have remain : ∀ w∈r, w∈s := by intro w hw; rw [eq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw)
    have next := ih (s:=insert z r) (by intro w hw; rcases Finset.mem_insert.mp hw with h|h
                                        · subst w; exact facts.2
                                        · exact fix _ (remain _ h)) tail
    apply Or.inr
    refine ⟨f a,Finset.mem_image_of_mem _ ha,f b,Finset.mem_image_of_mem _ hb,
      (fun he => ab (inj (fix _ ha) (fix _ hb) he)),f z,facts.1,?_,r.image f,?_,?_⟩
    · intro hz'
      obtain ⟨w,hw,he⟩ := Finset.mem_image.mp hz'
      exact nz ((inj (fix _ hw) facts.2 he) ▸ hw)
    · rw [eq]; simp
    · simpa only [Finset.image_insert] using next
theorem ndImage (f g : W → W) (ws : List W) (hn : ws.Nodup)
    (fix : ∀w∈ws,g (f w)=w) : (ws.map f).Nodup := by
  induction ws with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨notmem,nd⟩:=List.nodup_cons.mp hn
    apply List.nodup_cons.mpr
    constructor
    · intro h
      obtain ⟨v,hv,he⟩:=List.mem_map.mp h
      have eq := (fix v (List.mem_cons_of_mem _ hv)).symm.trans ((congrArg g he).trans (fix a (by simp)))
      exact notmem (eq ▸ hv)
    · exact ih nd (fun w hw=>fix _ (List.mem_cons_of_mem _ hw))
def symmetryHit (T : List W) (prev : Cache) (ws : List W) (cs : Nat × Nat) :=
  let f := rect 9 cs.1
  let g := rect 9 cs.2
  (ws.all fun w => g (f w) == w) && decide (T.toFinset.image f = T.toFinset) &&
    prev.contains (sortBank (ws.map f))
theorem symmetrySound {T : List W} {prev : Cache} {k : Nat} (old : knownSafe T k prev)
    {ws : List W} (nd : ws.Nodup) (cs : Nat × Nat) (hit : symmetryHit T prev ws cs=true)
    (h : live basicOps T.toFinset k ws.toFinset) : False := by
  let f:=rect 9 cs.1
  let g:=rect 9 cs.2
  change ((_ && _) && _)=true at hit
  obtain ⟨fg,found⟩ := Bool.and_eq_true_iff.mp hit
  obtain ⟨valid,goal⟩ := Bool.and_eq_true_iff.mp fg
  have fix : ∀ w∈ws,g (f w)=w := by intro w hw; exact beq_iff_eq.mp (List.all_eq_true.mp valid w hw)
  have eg : T.toFinset.image f=T.toFinset := of_decide_eq_true goal
  have tr := liveImage f g (rectAnd _) (rectOr _) (rectAnd _) (rectOr _) (fun w hw=>fix _ (List.mem_toFinset.mp hw)) h
  rw [eg] at tr
  let ys:=ws.map f
  have sp : (sortBank ys).Perm ys := List.perm_insertionSort _ _
  have mem : (sortBank ys).toFinset=ws.toFinset.image f := by
    ext w
    rw [List.mem_toFinset,sp.mem_iff]
    simp [ys]
  exact old _ found (sp.nodup_iff.mpr (ndImage f g ws nd fix)) (mem.symm ▸ tr)

def symCodes : List (Nat×Nat) := [(36344967696,36344967696),(907309656,907309656),(22356062721,22356062721),(6241530501,6241530501),(32314098771,32314098771),(12990972951,12990972951),(14294324871,4336288821),(30408857091,23659414641),(4336288821,14294324871),(23659414641,30408857091),(305419896,305419896),(35743077936,35743077936)]

def priced (T : List W) (ps : List (Nat×Nat)) (k : Nat) (tree : Cache)
    (hint : List W → Nat) (ws : List W) :=
  candidate T ps k tree ws && (let t:=hint ws
    if 131072 ≤ t then !(symmetryHit T tree ws (symCodes.getD (t-131072) (0,0))) else (t == 0) || !(checkCut T k ws (decide (65536 ≤ t-1)) ((t-1)%65536)))
theorem priced_live (T : List W) (ps : List (Nat × Nat)) (hp : validPairs T.toFinset ps)
    (nc : ∀ w∈T.toFinset,w≠0 ∧ w≠BitVec.allOnes 16) (k : Nat) (tree : Cache) (hint : List W → Nat)
    (old : knownSafe T k tree) {ws : List W} (hn : ws.Nodup) (h : live basicOps T.toFinset k ws.toFinset) :
    priced T ps k tree hint ws=true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨candidate_live T ps hp nc k tree old hn h,?_⟩
  let t:=hint ws
  have no := fun eq => checkCut_sound T k ws (decide (65536 ≤ t-1)) ((t-1)%65536) eq h
  dsimp only
  split
  · rename_i high
    cases e : symmetryHit T tree ws (symCodes.getD (hint ws-131072) (0,0)) with
    | false => rfl
    | true => exact (symmetrySound old hn _ e h).elim
  · cases e : checkCut T k ws (decide (65536 ≤ hint ws-1)) ((hint ws-1)%65536) with
    | false => simp
    | true => exact (no e).elim
def pricedAudit (T : List W) (ps : List (Nat×Nat)) (k : Nat) (prev : Cache)
    (hint : List W → Nat) (ws : List W) (_ : Nat) :=
  !(finalBank T ws || stepTest ws (priced T ps k prev hint))
theorem safe_prices (T : List W) (ps : List (Nat × Nat)) (hp : validPairs T.toFinset ps)
    (nc : ∀ w∈T.toFinset,w≠0 ∧ w≠BitVec.allOnes 16) (k : Nat) (prev next : Cache) (hint : List W → Nat)
    (old : knownSafe T k prev) (ok : next.inspect (pricedAudit T ps k prev hint)=true) :
    knownSafe T (k+1) next := by
  intro ws hit hn h
  obtain ⟨tag,good⟩ := Cache.sound ok ws hit
  have yes : (finalBank T ws || stepTest ws (priced T ps k prev hint))=true := by
    rw [Bool.or_eq_true]
    by_cases done : ws.toFinset=T.toFinset
    · exact Or.inl (finalBank_true done)
    · exact Or.inr (stepTest_pos hn h done _ (fun xs hnd run => priced_live T ps hp nc k prev hint old hnd run))
  change (!(_ || _))=true at good
  rw [yes] at good
  contradiction
def tagTable : List Nat := [0,69699,69731,69733,77891,77923,77925,78147,78179,78181,86083,86115,86117,86339,86371,86373,86851,86883,86885,94275,94307,94309,94531,94563,94565,95043,95075,95077,95555,95587,95589,98371,98403,98405,98627,98659,98661,99139,99171,99173,99651,99683,100195,100197,131072,131073,131074,131075,131076,131077,131078,131079,131080,131081,131082,131083]
def hint0 (_ : List W) := 0
def bank0 : Cache := .leaf
theorem safe0 : knownSafe minorT 0 bank0 := by intro w h; simp [bank0, Cache.contains] at h
def hint1 (_ : List W) := 0
def bank1 : Cache := .leaf
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit1 : bank1.inspect (pricedAudit minorT minorPairs 0 bank0 hint0)=true := by decide +kernel
theorem safe1 : knownSafe minorT 1 bank1 :=
  safe_prices minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 0 _ _ _ safe0 audit1
def hint2 (_ : List W) := 0
def bank2 : Cache := (.node [84, 186, 65319, 65481] 0 .leaf .leaf)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit2 : bank2.inspect (pricedAudit minorT minorPairs 1 bank1 hint1)=true := by decide +kernel
theorem safe2 : knownSafe minorT 2 bank2 :=
  safe_prices minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 1 _ _ _ safe1 audit2
def tab3 : Blob := (.branch 2 (.branch 1 (.data 27067227509358621) (.data 27023522019328045)) (.data 15837691904))
def hint3 (ws : List W) :=
  let h := bankHash ws
  tagTable.getD ((grab tab3 (0 + ((h*2531393088+2473248196)%4294967291)%7)) ^^^ (grab tab3 (7 + ((h*3897758960+2935933554)%4294967291)%7)) ^^^ (grab tab3 (14 + ((h*1553120324+208019145)%4294967291)%7))) 0
def bank3 : Cache := (.node [84, 186, 65031, 65319, 65481] 0 (.node [20, 68, 186, 65319, 65481] 0 (.node [4, 84, 186, 65319, 65481] 0 (.node [4, 80, 186, 65319, 65481] 0 .leaf .leaf) .leaf) (.node [84, 186, 292, 65031, 65481] 0 (.node [20, 84, 186, 65319, 65481] 0 .leaf .leaf) .leaf)) (.node [84, 442, 484, 65031, 65097] 0 (.node [84, 186, 65319, 65481] 0 (.node [84, 186, 65103, 65319, 65481] 0 .leaf .leaf) .leaf) (.node [186, 500, 65119, 65319, 65481] 0 (.node [186, 372, 65111, 65319, 65481] 0 .leaf .leaf) .leaf)))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit3 : bank3.inspect (pricedAudit minorT minorPairs 2 bank2 hint2)=true := by decide +kernel
theorem safe3 : knownSafe minorT 3 bank3 :=
  safe_prices minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 2 _ _ _ safe2 audit3
def tab4 : Blob := (.branch 36 (.branch 18 (.branch 9 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 10230715291655428) (.data 18278602081437312)) (.data 20368281388978990)) (.branch 1 (.data 14636712510623108) (.data 23663012258940193))) (.branch 2 (.branch 1 (.data 216809977206958) (.data 49557499206276)) (.branch 1 (.data 1689023152134) (.data 15230436687774627)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 8864821477405) (.data 7562372330232852)) (.data 1878343916830861)) (.branch 1 (.data 17509931616211344) (.data 246297601086907))) (.branch 2 (.branch 1 (.data 23736610818364075) (.data 140878480785434)) (.branch 1 (.data 596746700047) (.data 150736172436632))))) (.branch 9 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 7393672383643706) (.data 33224080409730739)) (.data 16326038894149928)) (.branch 1 (.data 15340639389221005) (.data 25034790015074312))) (.branch 2 (.branch 1 (.data 25400134330408869) (.data 19190269310141452)) (.branch 1 (.data 16998594272495236) (.data 28816014164628003)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 33918803335479296) (.data 12386410804428853)) (.data 31571118108180480)) (.branch 1 (.data 172496445790222) (.data 29275544003069584))) (.branch 2 (.branch 1 (.data 26543733529413014) (.data 211106278792071)) (.branch 1 (.data 10133868527014656) (.data 2933947856060841)))))) (.branch 18 (.branch 9 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 32308135060309925) (.data 31012309577138829)) (.data 167139747045005)) (.branch 1 (.data 35186788565004) (.data 15455983937519642))) (.branch 2 (.branch 1 (.data 27030397100412311) (.data 4178607236828474)) (.branch 1 (.data 14316231415089413) (.data 31059966534303782)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 19704623833301779) (.data 12960399404)) (.data 247130938234496)) (.branch 1 (.data 26696485922101012) (.data 7063470118))) (.branch 2 (.branch 1 (.data 34902897219076096) (.data 4108909407111808)) (.branch 1 (.data 7562004285888896) (.data 11269182744281115))))) (.branch 9 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 44432888807457) (.data 17602761982467)) (.data 155421240098832)) (.branch 1 (.data 9646374765200045) (.data 33215080784986112))) (.branch 2 (.branch 1 (.data 32840527659552135) (.data 28710771735353375)) (.branch 1 (.data 3379144192689408) (.data 9047228447185152)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 24890057072741304) (.data 1187480471032861)) (.data 16901694942266112)) (.branch 1 (.data 19364603123646464) (.data 12947848998567999))) (.branch 2 (.branch 1 (.data 36799282909824) (.data 57177389670157)) (.branch 1 (.data 48722109644851) (.data 16965964164)))))))
def hint4 (ws : List W) :=
  let h := bankHash ws
  tagTable.getD ((grab tab4 (0 + ((h*3187331732+3078447564)%4294967291)%191)) ^^^ (grab tab4 (191 + ((h*46600074+3751653108)%4294967291)%191)) ^^^ (grab tab4 (382 + ((h*625902371+3124305063)%4294967291)%191))) 0
def bank4 : Cache := (.node [20, 84, 186, 292, 65031, 65481] 0 (.node [4, 80, 186, 65145, 65319, 65481] 0 (.node [4, 56, 80, 466, 65097, 65447] 0 (.node [4, 56, 80, 146, 65319, 65481] 0 (.node [4, 16, 68, 186, 65319, 65481] 0 (.node [4, 16, 64, 186, 65319, 65481] 0 .leaf .leaf) .leaf) (.node [4, 56, 80, 186, 65319, 65481] 0 .leaf .leaf)) (.node [4, 80, 186, 292, 65031, 65481] 0 (.node [4, 56, 84, 146, 65319, 65481] 0 .leaf .leaf) (.node [4, 80, 186, 65031, 65319, 65481] 0 .leaf .leaf))) (.node [4, 186, 466, 65145, 65319, 65481] 0 (.node [4, 186, 464, 65113, 65319, 65481] 0 (.node [4, 84, 186, 292, 65031, 65481] 0 (.node [4, 80, 186, 65319, 65481] 0 .leaf .leaf) .leaf) (.node [4, 186, 466, 65113, 65319, 65481] 0 .leaf .leaf)) (.node [20, 68, 186, 292, 65031, 65481] 0 (.node [4, 186, 470, 65145, 65319, 65481] 0 .leaf .leaf) (.node [20, 80, 186, 292, 65031, 65481] 0 .leaf .leaf)))) (.node [84, 186, 292, 448, 65025, 65103] 0 (.node [80, 186, 292, 65031, 65319, 65481] 0 (.node [56, 84, 402, 484, 65031, 65097] 0 (.node [56, 84, 146, 65031, 65319, 65481] 0 (.node [56, 84, 146, 292, 65031, 65481] 0 .leaf .leaf) .leaf) (.node [80, 84, 186, 292, 65031, 65481] 0 .leaf .leaf)) (.node [80, 186, 316, 65031, 65319, 65481] 0 (.node [80, 186, 308, 65031, 65319, 65481] 0 .leaf .leaf) (.node [80, 186, 372, 65031, 65319, 65481] 0 .leaf .leaf))) (.node [186, 292, 468, 65031, 65117, 65481] 0 (.node [84, 186, 292, 65031, 65481] 0 (.node [84, 186, 292, 65031, 65145, 65481] 0 (.node [84, 186, 292, 65031, 65103, 65481] 0 .leaf .leaf) .leaf) (.node [186, 292, 372, 65031, 65111, 65481] 0 .leaf .leaf)) (.node [186, 292, 500, 65031, 65119, 65481] 0 (.node [186, 292, 470, 65031, 65149, 65481] 0 .leaf .leaf) (.node [186, 500, 65031, 65113, 65319, 65481] 0 .leaf .leaf)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit4 : bank4.inspect (pricedAudit minorT minorPairs 3 bank3 hint3)=true := by decide +kernel
theorem safe4 : knownSafe minorT 4 bank4 :=
  safe_prices minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 3 _ _ _ safe3 audit4
def t5p0 : Blob := (.branch 18 (.branch 9 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 7324377925162416) (.data 27586339356885654)) (.data 28171137202799538)) (.branch 1 (.data 21432402304172094) (.data 6192901025431574))) (.branch 2 (.branch 1 (.data 25526883471180544) (.data 17029310575791509)) (.branch 1 (.data 164007111835693) (.data 105587830703025)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 28909298836834099) (.data 7394397459062016)) (.data 12024503989297024)) (.branch 1 (.data 10917508951949318) (.data 1275437618171936))) (.branch 2 (.branch 1 (.data 10229866923147792) (.data 31556026140466706)) (.branch 1 (.data 14073751065034794) (.data 7555844992682240))))) (.branch 9 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 9189070262224516) (.data 14228062261)) (.data 44054821962024)) (.branch 1 (.data 206227850240) (.data 29273643559665704))) (.branch 2 (.branch 1 (.data 7556776450850879) (.data 27220852421330200)) (.branch 1 (.data 9601763658073746) (.data 3018949734172941)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 9720617070776884) (.data 7579346019598363)) (.data 24871749199855626)) (.branch 1 (.data 9602997118042169) (.data 34339947186585612))) (.branch 2 (.branch 1 (.data 7464412655243531) (.data 10379392574625424)) (.branch 1 (.data 10203742802549149) (.data 7882536384774179))))))
def t5p1 : Blob := (.branch 18 (.branch 9 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 27232704060490123) (.data 49718569566208)) (.data 15763045408051097)) (.branch 1 (.data 17451452696739847) (.data 48378522458645))) (.branch 2 (.branch 1 (.data 32651112677380024) (.data 225927360007844)) (.branch 1 (.data 13749837499412) (.data 22071124009441948)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 14708341555070465) (.data 27023762490872124)) (.data 30069445672194850)) (.branch 1 (.data 25334299795097750) (.data 8501836287951243))) (.branch 2 (.branch 1 (.data 20939114757200400) (.data 6193652180158618)) (.branch 1 (.data 6962111762664320) (.data 16563050142962716))))) (.branch 9 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 31059257946866560) (.data 110963726729387)) (.data 48550405308431)) (.branch 1 (.data 19194208873438481) (.data 1619740033037))) (.branch 2 (.branch 1 (.data 261525993029658) (.data 446804741662)) (.branch 1 (.data 7358275448770055) (.data 12043235511798528)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 30483116042965641) (.data 20323379689149199)) (.data 28218157428851853)) (.branch 1 (.data 10753225712606002) (.data 17508663751432468))) (.branch 2 (.branch 1 (.data 1940917530090036) (.data 14669078894184112)) (.branch 1 (.data 15986915443163830) (.data 9053182541987892))))))
def t5p2 : Blob := (.branch 36 t5p0 t5p1)
def t5p3 : Blob := (.branch 18 (.branch 9 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 273235888084254) (.data 27120004166059789)) (.data 5089025413365760)) (.branch 1 (.data 35193835379200) (.data 27021603401959054))) (.branch 2 (.branch 1 (.data 32952393108875) (.data 7034484117473793)) (.branch 1 (.data 17592197707186183) (.data 16383925871969664)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 5770250013137933) (.data 28421148914977536)) (.data 109951274146944)) (.branch 1 (.data 151564127837568) (.data 10397428628848768))) (.branch 2 (.branch 1 (.data 7406757106696449) (.data 265613662863397)) (.branch 1 (.data 57191295950080) (.data 19739543064498469))))) (.branch 9 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 5661976325837360) (.data 10133562508809613)) (.data 12017387599563546)) (.branch 1 (.data 22531329774190606) (.data 40585108970409))) (.branch 2 (.branch 1 (.data 85017036554279) (.data 268284095043073)) (.branch 1 (.data 9654484160626695) (.data 4398164399634)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 215505482809356) (.data 5662222649459478)) (.data 18073085479638688)) (.branch 1 (.data 18020896560731405) (.data 12433461168051587))) (.branch 2 (.branch 1 (.data 9178726078093243) (.data 7318901399356160)) (.branch 1 (.data 15223223113226240) (.data 224856153080760))))))
def t5p4 : Blob := (.branch 18 (.branch 9 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 189568045291051) (.data 6782509293504768)) (.data 34904271628343040)) (.branch 1 (.data 83565696697741) (.data 167538084730030))) (.branch 2 (.branch 1 (.data 33385918180527519) (.data 29950709944617406)) (.branch 1 (.data 12992046566724525) (.data 14763955124)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 5630779702904456) (.data 23350191015067648)) (.data 7952973837653133)) (.branch 1 (.data 17135655528173092) (.data 1166968923471930))) (.branch 2 (.branch 1 (.data 11887919719977232) (.data 21572421901565952)) (.branch 1 (.data 33825825402919956) (.data 29836363955164032))))) (.branch 9 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 3536106435972621) (.data 32791849395552277)) (.data 7402404857251878)) (.branch 1 (.data 26508854136127499) (.data 36396672745791))) (.branch 2 (.branch 1 (.data 32242220526993408) (.data 206711714172418)) (.branch 1 (.data 22518860888428557) (.data 7925291188895744)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 563224898502656) (.data 8463732938539136)) (.data 3955871055713411)) (.branch 1 (.data 71097278006272) (.data 1688884318570137))) (.branch 2 (.branch 1 (.data 66046933704064) (.data 27158768322909440)) (.branch 1 (.data 19703252147486737) (.data 3417290998519833))))))
def t5p5 : Blob := (.branch 36 t5p3 t5p4)
def t5p6 : Blob := (.branch 72 t5p2 t5p5)
def t5p7 : Blob := (.branch 18 (.branch 9 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 1746024573968135) (.data 26700955376849955)) (.data 225949761918859)) (.branch 1 (.data 27788610227424685) (.data 747677847994651))) (.branch 2 (.branch 1 (.data 24990387471617920) (.data 7318661316641933)) (.branch 1 (.data 5344738127797504) (.data 35193545034368)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 13512521787393280) (.data 18577358737085068)) (.data 8444259252903739)) (.branch 1 (.data 10965093410147007) (.data 15305203470024706))) (.branch 2 (.branch 1 (.data 24775134290218633) (.data 33364720389980189)) (.branch 1 (.data 207407232065437) (.data 26459542053666865))))) (.branch 9 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 20829500483225260) (.data 163767372432144)) (.data 25389922561102090)) (.branch 1 (.data 2252399886974976) (.data 5740584640053310))) (.branch 2 (.branch 1 (.data 9571871221914267) (.data 584940471356825)) (.branch 1 (.data 175932948365856) (.data 9008720260808764)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 5208256658015664) (.data 28948743953225997)) (.data 23146930599478176)) (.branch 1 (.data 10134858219986622) (.data 26685016543074956))) (.branch 2 (.branch 1 (.data 15199861343600640) (.data 11261129400270889)) (.branch 1 (.data 21472679360860172) (.data 24329995785443001))))))
def t5p8 : Blob := (.branch 18 (.branch 9 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 16888952896213504) (.data 16479519204446720)) (.data 1763626585557161)) (.branch 1 (.data 7322820780490772) (.data 5176500764647058))) (.branch 2 (.branch 1 (.data 3074234595267840) (.data 33341590666318208)) (.branch 1 (.data 31038655011328) (.data 9227103558647827)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 33786377477051904) (.data 198396619490972)) (.data 33779101240822530)) (.branch 1 (.data 5881873714649267) (.data 14074679268499076))) (.branch 2 (.branch 1 (.data 3528710770662417) (.data 4504527368458630)) (.branch 1 (.data 54197746436864) (.data 27690138775588480))))) (.branch 9 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 29543260939078546) (.data 7377671218677423)) (.data 4068656636510720)) (.branch 1 (.data 10754941707272210) (.data 10033138817071))) (.branch 2 (.branch 1 (.data 2035881820800) (.data 58392798841605)) (.branch 1 (.data 27022812972056605) (.data 563710179709857)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 29933104644972346) (.data 10192281687246863)) (.data 23648365147914253)) (.branch 1 (.data 260412457439104) (.data 28711932609600514))) (.branch 2 (.branch 1 (.data 25455965453501335) (.data 5670561158400698)) (.branch 1 (.data 120859433893922) (.data 26604333129293326))))))
def t5p9 : Blob := (.branch 36 t5p7 t5p8)
def t5p10 : Blob := (.branch 18 (.branch 9 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 26458657206050688) (.data 30962706462802087)) (.data 29313669890805504)) (.branch 1 (.data 226266210893827) (.data 13539180099837696))) (.branch 2 (.branch 1 (.data 22638051186704703) (.data 215514307657785)) (.branch 1 (.data 133143995390654) (.data 131952156545331)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 11263606809657382) (.data 5845038179817480)) (.data 2252157906583597)) (.branch 1 (.data 27934528115263) (.data 168366287570176))) (.branch 2 (.branch 1 (.data 18805378976903) (.data 61573838537216)) (.branch 1 (.data 17588890794677816) (.data 6291302455936663))))) (.branch 9 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 30571797441480589) (.data 3065438418865040)) (.data 24770004109035692)) (.branch 1 (.data 168569170382872) (.data 9795523372598656))) (.branch 2 (.branch 1 (.data 21409724837432112) (.data 141463738565519)) (.branch 1 (.data 7350114167507227) (.data 11260040666022021)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 26159580667761717) (.data 10860749299892239)) (.data 15795106621969933)) (.branch 1 (.data 31530813424320556) (.data 834075148416))) (.branch 2 (.branch 1 (.data 11822678480521245) (.data 28756298652716087)) (.branch 1 (.data 79995406483999) (.data 1351841897856))))))
def t5p11 : Blob := (.branch 18 (.branch 9 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 22519241798434960) (.data 17548666250201477)) (.data 30789037326336)) (.branch 1 (.data 140753366679578) (.data 12516854597894147))) (.branch 2 (.branch 1 (.data 2348707742030890) (.data 18226466893104288)) (.branch 1 (.data 1394490009273101) (.data 12384949199969408)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 34032083903856645) (.data 32677831913888128)) (.data 25931652719628973)) (.branch 1 (.data 84633414913664) (.data 22154887169261625))) (.branch 2 (.branch 1 (.data 17607312651239708) (.data 57187795948672)) (.branch 1 (.data 21955053862522752) (.data 48380204028928))))) (.branch 9 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 30400190915726138) (.data 14757309792344205)) (.data 17606814647680)) (.branch 1 (.data 14690403618816022) (.data 1148344447535498))) (.branch 2 (.branch 1 (.data 5067725919492864) (.data 15353583126630839)) (.branch 1 (.data 9266684076497937) (.data 22712345159532704)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 9829640709554843) (.data 150739666665496)) (.data 1926352961929216)) (.branch 1 (.data 23080956680214541) (.data 13779526396792192))) (.branch 2 (.branch 1 (.data 26503040607522318) (.data 4210416152477723)) (.branch 1 (.data 3377707506079504) (.data 19142119799245696))))))
def t5p12 : Blob := (.branch 36 t5p10 t5p11)
def t5p13 : Blob := (.branch 72 t5p9 t5p12)
def t5p14 : Blob := (.branch 144 t5p6 t5p13)
def t5p15 : Blob := (.branch 18 (.branch 9 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 34348756707180585) (.data 35768838116237)) (.data 65974299410492)) (.branch 1 (.data 15780191011979283) (.data 19743351822190375))) (.branch 2 (.branch 1 (.data 21956024764744839) (.data 31418245824521)) (.branch 1 (.data 22624938891266061) (.data 9814137731356933)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 19141191830871192) (.data 21392101564891199)) (.data 7318698700718086)) (.branch 1 (.data 22689521960013974) (.data 25334129564319801))) (.branch 2 (.branch 1 (.data 26459097761645314) (.data 4085791781404730)) (.branch 1 (.data 15455644362481574) (.data 89575850606648))))) (.branch 9 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 3040127941396352) (.data 18133319515313698)) (.data 19141538625880115)) (.branch 1 (.data 22606955524702224) (.data 23751456104546560))) (.branch 2 (.branch 1 (.data 791659403070864) (.data 24770497506844086)) (.branch 1 (.data 23340538186964113) (.data 21028675546011264)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 1126498032353286) (.data 3566815800197120)) (.data 75285987000372)) (.branch 1 (.data 9007207846772755) (.data 14721601751400973))) (.branch 2 (.branch 1 (.data 4503599755299226) (.data 33425191718604592)) (.branch 1 (.data 15909527478831769) (.data 14883307296653370))))))
def t5p16 : Blob := (.branch 18 (.branch 9 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 2977924261298692) (.data 17453276870606875)) (.data 24207955650347019)) (.branch 1 (.data 44507672350224) (.data 12482790407427754))) (.branch 2 (.branch 1 (.data 806696834590) (.data 21573876010191104)) (.branch 1 (.data 118757580079744) (.data 76519231717790)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 149546292463502) (.data 6826837150750464)) (.data 264707469344792)) (.branch 1 (.data 2864091991868853) (.data 15257441872643840))) (.branch 2 (.branch 1 (.data 2872687349416860) (.data 33988693212022410)) (.branch 1 (.data 22607711959618944) (.data 1962635345940))))) (.branch 9 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 261560400993408) (.data 7920892577323831)) (.data 11294633624259213)) (.branch 1 (.data 7881302908862512) (.data 4400808775851))) (.branch 2 (.branch 1 (.data 5709599139233792) (.data 32181442471968788)) (.branch 1 (.data 25333757314472090) (.data 24770863182643213)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 24842164125048635) (.data 9570160268710812)) (.data 1689647382284600)) (.branch 1 (.data 19338216773965340) (.data 35018415127250561))) (.branch 2 (.branch 1 (.data 16325937137124768) (.data 248867782713)) (.branch 1 (.data 31597524695580679) (.data 652887556768))))))
def t5p17 : Blob := (.branch 36 t5p15 t5p16)
def t5p18 : Blob := (.branch 18 (.branch 9 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 21106227377799168) (.data 30962247465435136)) (.data 29366995384795181)) (.branch 1 (.data 35013165834672540) (.data 12389950930558131))) (.branch 2 (.branch 1 (.data 1363876260091520) (.data 19950535407213355)) (.branch 1 (.data 12495995363557438) (.data 8444628112444929)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 1183074560739981) (.data 123399250969873)) (.data 32208862828675079)) (.branch 1 (.data 7327489163053958) (.data 562959348666523))) (.branch 2 (.branch 1 (.data 119029950747023) (.data 6390373128373513)) (.branch 1 (.data 12446486980231220) (.data 7437963997134901))))) (.branch 9 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 3567743507614738) (.data 621983534546944)) (.data 30792527433230)) (.branch 1 (.data 17087490364016133) (.data 12587383330406400))) (.branch 2 (.branch 1 (.data 207479495824896) (.data 176746534964410)) (.branch 1 (.data 140737488471296) (.data 14074126827175956)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 8444257354386091) (.data 25508672268558115)) (.data 27193618720833557)) (.branch 1 (.data 2944286106864128) (.data 620133515007674))) (.branch 2 (.branch 1 (.data 4398166048804) (.data 15201168892583552)) (.branch 1 (.data 3941345559822626) (.data 29973134455128102))))))
def t5p19 : Blob := (.branch 18 (.branch 9 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 2180301985937) (.data 27079775512215611)) (.data 16935062407)) (.branch 1 (.data 31657146138434816) (.data 193530525910793))) (.branch 2 (.branch 1 (.data 185778313386) (.data 58514635279384)) (.branch 1 (.data 62135380778764) (.data 2816001528142246)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 238834568675357) (.data 91078696)) (.data 4188349138994592)) (.branch 1 (.data 34926711916158356) (.data 20829148276788512))) (.branch 2 (.branch 1 (.data 27508796) (.data 774310448860079)) (.branch 1 (.data 6814132093684280) (.data 12385696812531725))))) (.branch 9 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 16893071977353612) (.data 8510220026447915)) (.data 18208099236053001)) (.branch 1 (.data 4415061542579) (.data 88248491))) (.branch 2 (.branch 1 (.data 6232143406270080) (.data 33218582804647562)) (.branch 1 (.data 30967817226453049) (.data 1891168880006400)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 4503805912367110) (.data 30558495319546885)) (.data 11823328243273221)) (.branch 1 (.data 27144747630151044) (.data 626071011950653))) (.branch 2 (.branch 1 (.data 33215433230254130) (.data 15208459339513888)) (.branch 1 (.data 23222346809298324) (.data 20378283306664192))))))
def t5p20 : Blob := (.branch 36 t5p18 t5p19)
def t5p21 : Blob := (.branch 72 t5p17 t5p20)
def t5p22 : Blob := (.branch 18 (.branch 9 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 518998985890) (.data 12949807434760210)) (.data 26516750145994758)) (.branch 1 (.data 14146217097300240) (.data 8444983552688151))) (.branch 2 (.branch 1 (.data 835908010011) (.data 19140298443906981)) (.branch 1 (.data 11260140456069551) (.data 18577739596513280)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 17470827494643072) (.data 7320040317779968)) (.data 145343610101017)) (.branch 1 (.data 57179540068891) (.data 35001131627957632))) (.branch 2 (.branch 1 (.data 268284327223060) (.data 172863968247850)) (.branch 1 (.data 247355756530560) (.data 23271852512116744))))) (.branch 9 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 7320273579825408) (.data 248327224678528)) (.data 699533529341611)) (.branch 1 (.data 111066780666624) (.data 25426964017841819))) (.branch 2 (.branch 1 (.data 261659921258144) (.data 19703257259577119)) (.branch 1 (.data 136347052416136) (.data 29301847510486960)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 8564762365578151) (.data 21049050659655051)) (.data 12504376650632623)) (.branch 1 (.data 14901036846154639) (.data 1065180103936))) (.branch 2 (.branch 1 (.data 6756133649776680) (.data 109965390125058)) (.branch 1 (.data 1750425743822368) (.data 9222703617887256))))))
def t5p23 : Blob := (.branch 18 (.branch 9 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 6228094320904064) (.data 7397519602696199)) (.data 16902105864339462)) (.branch 1 (.data 25897835411685660) (.data 15249127932002310))) (.branch 2 (.branch 1 (.data 230426337607708) (.data 10392721458429952)) (.branch 1 (.data 265436053127300) (.data 7596560308224044)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 28719862325085698) (.data 25895697952378368)) (.data 225654092071296)) (.branch 1 (.data 34494394304302208) (.data 549756031360))) (.branch 2 (.branch 1 (.data 9057467551977754) (.data 2402089370521654)) (.branch 1 (.data 93080548283579) (.data 24831379460098230))))) (.branch 9 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 19140300027055881) (.data 31135764174049825)) (.data 18723516245511869)) (.branch 1 (.data 15358815145760799) (.data 9675703232495644))) (.branch 2 (.branch 1 (.data 31182300473787905) (.data 128750805273344)) (.branch 1 (.data 14770390656) (.data 18644762395410728)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 1211285636029) (.data 18124349783475493)) (.data 14152913779923344)) (.branch 1 (.data 190152731459604) (.data 11259450138860674))) (.branch 2 (.branch 1 (.data 26663019537222283) (.data 15476832824874655)) (.branch 1 (.data 15257181708815104) (.data 35131595530948621))))))
def t5p24 : Blob := (.branch 36 t5p22 t5p23)
def t5p25 : Blob := (.branch 18 (.branch 9 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 80202195697716) (.data 7323437857521684)) (.data 20873142279199757)) (.branch 1 (.data 34904856155078680) (.data 70368793414063))) (.branch 2 (.branch 1 (.data 65985775000192) (.data 33214300778709044)) (.branch 1 (.data 7318353152693509) (.data 23168909085721088)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 221932503187456) (.data 29343777879588874)) (.data 18124360216739848)) (.branch 1 (.data 1127411790856253) (.data 23081231679979520))) (.branch 2 (.branch 1 (.data 10134370509979688) (.data 141232783939516)) (.branch 1 (.data 268280865180591) (.data 3993433010077722))))) (.branch 9 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 11329368909480320) (.data 123492658496034)) (.data 13512588300129558)) (.branch 1 (.data 21653725089302159) (.data 128472694033206))) (.branch 2 (.branch 1 (.data 167161200908672) (.data 27633373281737216)) (.branch 1 (.data 3942071878557343) (.data 4505159327876746)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 7969982426124603) (.data 10190281660088320)) (.data 29841193443852304)) (.branch 1 (.data 8080517157393152) (.data 177751590078213))) (.branch 2 (.branch 1 (.data 7318356669923345) (.data 16582260849377280)) (.branch 1 (.data 7508570929909120) (.data 57280978492294))))))
def t5p26 : Blob := (.branch 18 (.branch 9 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 13154603088698396) (.data 424933460886)) (.data 220974212271678)) (.branch 1 (.data 762751925306533) (.data 14636715163517348))) (.branch 2 (.branch 1 (.data 27166733355712573) (.data 12386867681234204)) (.branch 1 (.data 448019028241) (.data 19924525166626176)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 11496493580698670) (.data 15200076177611443)) (.data 57243618066482)) (.branch 1 (.data 11501166505381892) (.data 3465936065528987))) (.branch 2 (.branch 1 (.data 23644690242867073) (.data 927801607853)) (.branch 1 (.data 217169428512768) (.data 18678503616550300))))) (.branch 9 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 3967965754101640) (.data 10496573488)) (.data 26064267392322688)) (.branch 1 (.data 14074615077410304) (.data 32120192))) (.branch 2 (.branch 1 (.data 22519661646272424) (.data 103079215166)) (.branch 1 (.data 180766584359680) (.data 45951942066494)))) (.branch 4 (.branch 2 (.branch 1 (.data 27602798171357240) (.data 92370332815286)) (.branch 1 (.data 13741427620839856) (.data 2846262861348886))) (.branch 2 (.branch 1 (.data 4295901222) (.data 22096301072532881)) (.branch 1 (.data 57312058674048) (.data 8811524234430))))))
def t5p27 : Blob := (.branch 36 t5p25 t5p26)
def t5p28 : Blob := (.branch 72 t5p24 t5p27)
def t5p29 : Blob := (.branch 144 t5p21 t5p28)
def t5p30 : Blob := (.branch 288 t5p14 t5p29)
def t5p31 : Blob := (.branch 18 (.branch 9 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 1698197600731155) (.data 12398098215272586)) (.data 3379349017952256)) (.branch 1 (.data 8444707036201600) (.data 198152703447552))) (.branch 2 (.branch 1 (.data 35562987146691494) (.data 33214054588225081)) (.branch 1 (.data 34951275659397760) (.data 20830082021707055)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 14795028538851328) (.data 11872389770)) (.data 1697156562944)) (.branch 1 (.data 202323567575053) (.data 106858849304576))) (.branch 2 (.branch 1 (.data 234480363328524) (.data 10152824677601920)) (.branch 1 (.data 176274685744512) (.data 5629946211485476))))) (.branch 9 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 9007852708659200) (.data 26569217449234944)) (.data 656660305188)) (.branch 1 (.data 10696062067017354) (.data 33848134750703638))) (.branch 2 (.branch 1 (.data 32652131355855360) (.data 3379429378854154)) (.branch 1 (.data 207308213522592) (.data 717365033649413)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 7377551299183413) (.data 52780048305469)) (.data 6813948544614400)) (.branch 1 (.data 18634523067729572) (.data 4082492365881385))) (.branch 2 (.branch 1 (.data 25895805093158272) (.data 565056656105109)) (.branch 1 (.data 8444259502833674) (.data 29899987185834281))))))
def t5p32 : Blob := (.branch 18 (.branch 9 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 32708276034469925) (.data 21521301602917279)) (.data 49347832692751)) (.branch 1 (.data 11276694359463704) (.data 7354289681089804))) (.branch 2 (.branch 1 (.data 109951467896891) (.data 22154094194547840)) (.branch 1 (.data 136354476720128) (.data 54085728504093)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 40145728771980) (.data 10133112583750538)) (.data 215655041843)) (.branch 1 (.data 15201650470473505) (.data 6840277462286336))) (.branch 2 (.branch 1 (.data 3940652939513856) (.data 34947157402338601)) (.branch 1 (.data 6192450125353728) (.data 7485483572040872))))) (.branch 9 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 14312003824900352) (.data 6755846940348544)) (.data 33284424076444928)) (.branch 1 (.data 563846259408896) (.data 15459133486665491))) (.branch 2 (.branch 1 (.data 4694227544670264) (.data 33214049240760326)) (.branch 1 (.data 18578042368563840) (.data 7318349394576000)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 18719735306780672) (.data 1821078978617)) (.data 2256197933842432)) (.branch 1 (.data 45916495316352) (.data 5068656799795742))) (.branch 2 (.branch 1 (.data 10960386125733127) (.data 30427781707862949)) (.branch 1 (.data 10275108013147779) (.data 6963186012897822))))))
def t5p33 : Blob := (.branch 36 t5p31 t5p32)
def t5p34 : Blob := (.branch 18 (.branch 9 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 32708684220210176) (.data 58415708413441)) (.data 20831281533181824)) (.branch 1 (.data 167137431787398) (.data 10133101967574545))) (.branch 2 (.branch 1 (.data 5862596039149056) (.data 4561636231233536)) (.branch 1 (.data 23292070161155771) (.data 13652987572389504)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 450166265013) (.data 215520116821565)) (.data 5770889866269992)) (.branch 1 (.data 7522829030327707) (.data 11264496627110274))) (.branch 2 (.branch 1 (.data 8143912972) (.data 10299572278)) (.branch 1 (.data 5629843161794176) (.data 290774781759))))) (.branch 9 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 35057447242666173) (.data 3053824826888337)) (.data 15975738100583976)) (.branch 1 (.data 180364257529600) (.data 181262481234560))) (.branch 2 (.branch 1 (.data 11536291311339304) (.data 29907931483799597)) (.branch 1 (.data 19703298668316292) (.data 50337090699264)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 124969615052428) (.data 11259001272538672)) (.data 35323212028094)) (.branch 1 (.data 29273887263313179) (.data 48394136324886))) (.branch 2 (.branch 1 (.data 27097651168151936) (.data 27021948609531820)) (.branch 1 (.data 162903009300352) (.data 1948440933074344))))))
def t5p35 : Blob := (.branch 18 (.branch 9 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 2392953165987901) (.data 27053247972167581)) (.data 1398579116198550)) (.branch 1 (.data 18762066422764571) (.data 15208616683323392))) (.branch 2 (.branch 1 (.data 15199654142738460) (.data 6249625470714890)) (.branch 1 (.data 5067377744265216) (.data 1786816020492)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 9570359393240448) (.data 2252521368436739)) (.data 17152387030665498)) (.branch 1 (.data 31767097734552205) (.data 31640516039232303))) (.branch 2 (.branch 1 (.data 2253390294204456) (.data 9007926984228864)) (.branch 1 (.data 12385728000460467) (.data 9095545411552285))))) (.branch 9 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 102084672232635) (.data 4143201199922827)) (.data 25334306256178366)) (.branch 1 (.data 22795664041707520) (.data 4200144887087649))) (.branch 2 (.branch 1 (.data 12011614795187712) (.data 5630477499105293)) (.branch 1 (.data 98793670314398) (.data 25895972863918111)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 24401874677415985) (.data 5310125787356557)) (.data 10265641596485646)) (.branch 1 (.data 5916459008) (.data 57189972644096))) (.branch 2 (.branch 1 (.data 1125901813448704) (.data 120032386351618)) (.branch 1 (.data 57809454504713) (.data 4174647813735690))))))
def t5p36 : Blob := (.branch 36 t5p34 t5p35)
def t5p37 : Blob := (.branch 72 t5p33 t5p36)
def t5p38 : Blob := (.branch 18 (.branch 9 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 212620477612054) (.data 15459479234265103)) (.data 26671506390351918)) (.branch 1 (.data 8444255233001636) (.data 7504991607066624))) (.branch 2 (.branch 1 (.data 31589041968896) (.data 6757254907518602)) (.branch 1 (.data 7452021957541928) (.data 9148530790793265)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 18015397626249229) (.data 27782887159897755)) (.data 92367346473089)) (.branch 1 (.data 110397875033730) (.data 202317925140992))) (.branch 2 (.branch 1 (.data 2296342940949895) (.data 18019105793641916)) (.branch 1 (.data 14189592226185222) (.data 24822588303738368))))) (.branch 9 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 3942370960195636) (.data 1192256172408832)) (.data 7575085911775126)) (.branch 1 (.data 26669768308217088) (.data 3378352555859391))) (.branch 2 (.branch 1 (.data 19796847851736064) (.data 17030409732964400)) (.branch 1 (.data 15201779060916230) (.data 22646994258576512)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 31674738276029824) (.data 255438749539105)) (.data 15199661953109760)) (.branch 1 (.data 25906181690101504) (.data 31556052472417664))) (.branch 2 (.branch 1 (.data 18231453809627165) (.data 29877957197567497)) (.branch 1 (.data 189700143775772) (.data 7415555023703957))))))
def t5p39 : Blob := (.branch 18 (.branch 9 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 3379428981948554) (.data 7516273934092928)) (.data 11885342748528527)) (.branch 1 (.data 18218778328585110) (.data 1351151206410))) (.branch 2 (.branch 1 (.data 31125082829081088) (.data 182415951773701)) (.branch 1 (.data 110399002233616) (.data 31526781460677387)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 24774644328711609) (.data 5736510899637254)) (.data 36359381896468)) (.branch 1 (.data 5741031377082003) (.data 1385842602639360))) (.branch 2 (.branch 1 (.data 189946807717120) (.data 7544211568776360)) (.branch 1 (.data 202320378059149) (.data 2876322726664077))))) (.branch 9 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 28147504694427706) (.data 158845097952898)) (.data 26489440924864800)) (.branch 1 (.data 259493195685517) (.data 142353834906880))) (.branch 2 (.branch 1 (.data 24771117900111751) (.data 7358594865430535)) (.branch 1 (.data 2380755938312192) (.data 6372808600852225)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 343705116318) (.data 45698452914176)) (.data 20852077228310531)) (.branch 1 (.data 25451502944837504) (.data 23276085635170363))) (.branch 2 (.branch 1 (.data 4411776565256) (.data 4523187362596364)) (.branch 1 (.data 26081973032189979) (.data 17012172534061440))))))
def t5p40 : Blob := (.branch 36 t5p38 t5p39)
def t5p41 : Blob := (.branch 18 (.branch 9 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 7318366391900444) (.data 6193562421035136)) (.data 17451654746638219)) (.branch 1 (.data 1689413060935733) (.data 17504992302727205))) (.branch 2 (.branch 1 (.data 118758800744251) (.data 4204532467073028)) (.branch 1 (.data 128721824520219) (.data 32088149012250624)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 35132969947500827) (.data 545920308)) (.data 34508424507839877)) (.branch 1 (.data 2274037565390848) (.data 25038080935399040))) (.branch 2 (.branch 1 (.data 5629747865160216) (.data 21966025377907968)) (.branch 1 (.data 19409025939020160) (.data 20829160695922701))))) (.branch 9 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 5831824733378048) (.data 2489329759307665)) (.data 18594940768521088)) (.branch 1 (.data 3497238860930842) (.data 12978635271162381))) (.branch 2 (.branch 1 (.data 14781028224) (.data 10555687439775)) (.branch 1 (.data 31526096489890944) (.data 14746657467925522)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 16384647401326778) (.data 22636751623619509)) (.data 26516374623684224)) (.branch 1 (.data 17020440009377408) (.data 15309843915083158))) (.branch 2 (.branch 1 (.data 15199726905851904) (.data 22641872881816127)) (.branch 1 (.data 7565030136528896) (.data 28147841874663168))))))
def t5p42 : Blob := (.branch 18 (.branch 9 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 604181696812309) (.data 193526488925716)) (.data 20412124146810880)) (.branch 1 (.data 89852440089021) (.data 25895707290435594))) (.branch 2 (.branch 1 (.data 3617223604289545) (.data 57279294479273)) (.branch 1 (.data 941973700655) (.data 15258281220166165)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 9752189786392202) (.data 10143102195193096)) (.data 83562918248507)) (.branch 1 (.data 5858197952790535) (.data 184855499707832))) (.branch 2 (.branch 1 (.data 7406670928004352) (.data 450797502466)) (.branch 1 (.data 7498669616008448) (.data 11823669255557376))))) (.branch 9 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 34340118957641767) (.data 15340764207645568)) (.data 35184497923072)) (.branch 1 (.data 21013869047136262) (.data 124316500885524))) (.branch 2 (.branch 1 (.data 16327033196298240) (.data 6755407895382144)) (.branch 1 (.data 10133099486642214) (.data 8568783044640800)))) (.branch 4 (.branch 2 (.branch 1 (.data 15311529199426997) (.data 5905927680)) (.branch 1 (.data 21664781690373929) (.data 7939265032263936))) (.branch 2 (.branch 1 (.data 13511974361399301) (.data 16519509491843072)) (.branch 1 (.data 13436667776) (.data 33303554477263245))))))
def t5p43 : Blob := (.branch 36 t5p41 t5p42)
def t5p44 : Blob := (.branch 72 t5p40 t5p43)
def t5p45 : Blob := (.branch 144 t5p37 t5p44)
def t5p46 : Blob := (.branch 18 (.branch 9 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 19172909333348364) (.data 12948095621185664)) (.data 127548724727552)) (.branch 1 (.data 18244649124872216) (.data 536870912))) (.branch 2 (.branch 1 (.data 8502113594251280) (.data 9641728367925120)) (.branch 1 (.data 14272124319645715) (.data 129716664097408)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 32089732781558194) (.data 10133511589599924)) (.data 4622346883648056)) (.branch 1 (.data 34432320695963574) (.data 22751108560683060))) (.branch 2 (.branch 1 (.data 1241633265911560) (.data 10236256237852319)) (.branch 1 (.data 4209556811252993) (.data 33267133119173120))))) (.branch 9 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 13124699334856882) (.data 3997836108661384)) (.data 9575073761892653)) (.branch 1 (.data 11392108806020003) (.data 5631366590889984))) (.branch 2 (.branch 1 (.data 9827263210510733) (.data 7375902070096768)) (.branch 1 (.data 1134699517689869) (.data 27022301732635908)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 2032056403647) (.data 19256709858165421)) (.data 10190411205991224)) (.branch 1 (.data 5710040971664312) (.data 14188201233093248))) (.branch 2 (.branch 1 (.data 17583406412815511) (.data 22518625497875844)) (.branch 1 (.data 57178652147850) (.data 11356934916381312))))))
def t5p47 : Blob := (.branch 18 (.branch 9 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 22014215653084072) (.data 270717083)) (.data 30497982229007519)) (.branch 1 (.data 16383138255209019) (.data 3474470486411824))) (.branch 2 (.branch 1 (.data 15821800525191168) (.data 12512442326241549)) (.branch 1 (.data 23134652464110080) (.data 25896358477611039)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 2372402495720108) (.data 13195824301455)) (.data 33834173779331726)) (.branch 1 (.data 1112143544986) (.data 19199192618588184))) (.branch 2 (.branch 1 (.data 12035048119746586) (.data 3080181208619035)) (.branch 1 (.data 172834049494847) (.data 111852816760847))))) (.branch 9 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 74772015203118) (.data 6290149868568626)) (.data 33215422771759623)) (.branch 1 (.data 57177649872919) (.data 25332747937515136))) (.branch 2 (.branch 1 (.data 2854345635676163) (.data 7890204426033343)) (.branch 1 (.data 7366975714247936) (.data 12082203467585438)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 1903554337055) (.data 23644825813778462)) (.data 20888154779732864)) (.branch 1 (.data 31525197494353920) (.data 30399297604485121))) (.branch 2 (.branch 1 (.data 32089287229660813) (.data 7376279932737050)) (.branch 1 (.data 24827591108451222) (.data 18810453033687936))))))
def t5p48 : Blob := (.branch 36 t5p46 t5p47)
def t5p49 : Blob := (.branch 18 (.branch 9 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 30436269906119974) (.data 23138136922571659)) (.data 13682838387918464)) (.branch 1 (.data 49787368364928) (.data 277076932461225))) (.branch 2 (.branch 1 (.data 14202396285492997) (.data 6919401962700813)) (.branch 1 (.data 1202618564665) (.data 20829162000449664)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 92366224496002) (.data 16941840033238176)) (.data 224302251116182)) (.branch 1 (.data 22518008337749142) (.data 20266450732880256))) (.branch 2 (.branch 1 (.data 25332748440829964) (.data 228978933630592)) (.branch 1 (.data 29836842618586530) (.data 114830246461447))))) (.branch 9 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 412381872141) (.data 2109930227238)) (.data 109959484276753)) (.branch 1 (.data 7543102989323141) (.data 260378139738240))) (.branch 2 (.branch 1 (.data 6782006274818183) (.data 172898214397465)) (.branch 1 (.data 1887247351879040) (.data 9688908007250104)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 72507665435904) (.data 163076150807317)) (.data 18014885288837168)) (.branch 1 (.data 159368838824962) (.data 26389361494448))) (.branch 2 (.branch 1 (.data 2330967951809679) (.data 102873178677174)) (.branch 1 (.data 22102279664436096) (.data 16325789171942404))))))
def t5p50 : Blob := (.branch 18 (.branch 9 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 19215079979358219) (.data 27021605635572376)) (.data 5273257821406889)) (.branch 1 (.data 7913563169931264) (.data 255335642404096))) (.branch 2 (.branch 1 (.data 246393705090432) (.data 32651101726212146)) (.branch 1 (.data 35466022421004557) (.data 27522150434048)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 17464652392826752) (.data 8717376010848928)) (.data 21392373169147264)) (.branch 1 (.data 25896292771678605) (.data 24986951509622811))) (.branch 2 (.branch 1 (.data 97690657327795) (.data 12086072332994048)) (.branch 1 (.data 8488246783675144) (.data 23644325520867627))))) (.branch 9 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 9663470340292608) (.data 15283215189149312)) (.data 12002268933948935)) (.branch 1 (.data 7951668119552288) (.data 4882679857198))) (.branch 2 (.branch 1 (.data 5876786571890176) (.data 11822334495165824)) (.branch 1 (.data 1932013753883416) (.data 17469045842759453)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 7424936793064320) (.data 18579170093845895)) (.data 1300)) (.branch 1 (.data 22553186118746135) (.data 30457445778706851))) (.branch 2 (.branch 1 (.data 1931693641644) (.data 175928088987008)) (.branch 1 (.data 74774038732055) (.data 33378784036212884))))))
def t5p51 : Blob := (.branch 36 t5p49 t5p50)
def t5p52 : Blob := (.branch 72 t5p48 t5p51)
def t5p53 : Blob := (.branch 18 (.branch 9 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 3452473891291155) (.data 18016087038544026)) (.data 18014414414551808)) (.branch 1 (.data 23644551000526374) (.data 22638913831050756))) (.branch 2 (.branch 1 (.data 149533634625547) (.data 1127107695280128)) (.branch 1 (.data 7380272890773936) (.data 20829633384022415)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 485168553741) (.data 1134710015737892)) (.data 1065225950772)) (.branch 1 (.data 149716959215629) (.data 32443948073367))) (.branch 2 (.branch 1 (.data 1580602490902) (.data 446676598791)) (.branch 1 (.data 32796992240344469) (.data 1580547966612))))) (.branch 9 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 1664590124288) (.data 199015900055691)) (.data 20483494946346629)) (.branch 1 (.data 19844849805710725) (.data 7882478630993931))) (.branch 2 (.branch 1 (.data 7403715986639140) (.data 25377182382080000)) (.branch 1 (.data 11298761730955424) (.data 24815570872764054)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 6757020351627451) (.data 202349062651904)) (.data 80676789420095)) (.branch 1 (.data 7463486895261476) (.data 15257579875835436))) (.branch 2 (.branch 1 (.data 27145988632231987) (.data 162727811390227)) (.branch 1 (.data 32088765923069318) (.data 23905478784730687))))))
def t5p54 : Blob := (.branch 18 (.branch 9 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 585469878601100) (.data 17513027750330375)) (.data 5256423161037866)) (.branch 1 (.data 11291786607591424) (.data 256089036050176))) (.branch 2 (.branch 1 (.data 224300414779455) (.data 9121720320187435)) (.branch 1 (.data 115119351039547) (.data 927713050633)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 10257654555345823) (.data 3642003686506517)) (.data 10014441526)) (.branch 1 (.data 22024593211402) (.data 88411744503296))) (.branch 2 (.branch 1 (.data 133934360828928) (.data 2251815116999168)) (.branch 1 (.data 23204754549246350) (.data 18062785611567234))))) (.branch 9 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 7553547776296974) (.data 15296442599997446)) (.data 145525874378011)) (.branch 1 (.data 7353980980838462) (.data 7987139690334592))) (.branch 2 (.branch 1 (.data 18014472958676992) (.data 16404722726474501)) (.branch 1 (.data 274238763042450) (.data 7319040616481961)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 3602003045384475) (.data 105562059145216)) (.data 7530282144171661)) (.branch 1 (.data 105553385048594) (.data 33896500375912475))) (.branch 2 (.branch 1 (.data 17544819803740437) (.data 10753225969901188)) (.branch 1 (.data 15865452558) (.data 7597590989062151))))))
def t5p55 : Blob := (.branch 36 t5p53 t5p54)
def t5p56 : Blob := (.branch 18 (.branch 9 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 604540859125120) (.data 96757044222464)) (.data 12052296707866809)) (.branch 1 (.data 21400899692334655) (.data 7319935848825088))) (.branch 2 (.branch 1 (.data 76278619180288) (.data 32088150834675722)) (.branch 1 (.data 21664782214545408) (.data 1400402809474189)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 277252218568981) (.data 48997089984794)) (.data 15819773300446618)) (.branch 1 (.data 14251122439195008) (.data 13511796225638403))) (.branch 2 (.branch 1 (.data 259497629802378) (.data 33215941601006366)) (.branch 1 (.data 31052039366893457) (.data 2383741209739264))))) (.branch 9 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 10697265933537024) (.data 343629840409)) (.data 30601611193811353)) (.branch 1 (.data 14896183638114364) (.data 5629745765142966))) (.branch 2 (.branch 1 (.data 33997140661813248) (.data 132812527208064)) (.branch 1 (.data 9570163703676989) (.data 32088502219021824)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 5213403230933025) (.data 4504234607249024)) (.data 3758506894)) (.branch 1 (.data 24796193263976448) (.data 14104536050718219))) (.branch 2 (.branch 1 (.data 175921860860177) (.data 15854963340022050)) (.branch 1 (.data 350438293559) (.data 8079211441098528))))))
def t5p57 : Blob := (.branch 18 (.branch 9 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 5631289048694784) (.data 88489214247851)) (.data 21955049525609526)) (.branch 1 (.data 18578722904886333) (.data 34458694431391754))) (.branch 2 (.branch 1 (.data 140737509875339) (.data 28312232505757230)) (.branch 1 (.data 806261249) (.data 34946877623764608)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 31622275746759993) (.data 239462445484732)) (.data 96963182090368)) (.branch 1 (.data 2065363372298) (.data 20464462603573280))) (.branch 2 (.branch 1 (.data 89680263512073) (.data 32890318510882816)) (.branch 1 (.data 4728120504500262) (.data 33440271769486222))))) (.branch 9 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 22056651836932096) (.data 30412500069583872)) (.data 89794173439421)) (.branch 1 (.data 21662040418418718) (.data 22184846113640357))) (.branch 2 (.branch 1 (.data 12384906303262774) (.data 1446691867139)) (.branch 1 (.data 10108272647183) (.data 12947851881484553)))) (.branch 4 (.branch 2 (.branch 1 (.data 33803946027911959) (.data 26042070342865056)) (.branch 1 (.data 29885189362877331) (.data 21604547002892288))) (.branch 2 (.branch 1 (.data 11823506048848922) (.data 33394375810108928)) (.branch 1 (.data 215952396453504) (.data 17593260299175))))))
def t5p58 : Blob := (.branch 36 t5p56 t5p57)
def t5p59 : Blob := (.branch 72 t5p55 t5p58)
def t5p60 : Blob := (.branch 144 t5p52 t5p59)
def t5p61 : Blob := (.branch 287 t5p45 t5p60)
def tab5 : Blob := (.branch 575 t5p30 t5p61)
def hint5 (ws : List W) :=
  let h := bankHash ws
  tagTable.getD ((grab tab5 (0 + ((h*1691237589+697568963)%4294967291)%3064)) ^^^ (grab tab5 (3064 + ((h*1937188280+1761626695)%4294967291)%3064)) ^^^ (grab tab5 (6128 + ((h*1366498744+3846329597)%4294967291)%3064))) 0
def b5p0 : Cache := (.node [4, 56, 60, 466, 65097, 65447] 0 (.node [4, 16, 80, 186, 292, 65031, 65481] 0 (.node [4, 16, 64, 186, 65319, 65481] 0 (.node [4, 16, 64, 186, 65031, 65319, 65481] 0 (.node [4, 16, 64, 186, 292, 65031, 65481] 0 .leaf .leaf) .leaf) (.node [4, 16, 68, 186, 448, 65097, 65319] 0 (.node [4, 16, 68, 186, 292, 65031, 65481] 0 .leaf .leaf) .leaf)) (.node [4, 16, 186, 466, 65097, 65319, 65481] 0 (.node [4, 16, 186, 452, 65097, 65319, 65481] 0 (.node [4, 16, 186, 448, 65097, 65319, 65481] 0 .leaf .leaf) .leaf) (.node [4, 20, 186, 448, 65097, 65319, 65481] 0 .leaf .leaf))) (.node [4, 56, 80, 146, 65145, 65319, 65481] 0 (.node [4, 56, 80, 146, 65031, 65319, 65481] 0 (.node [4, 56, 80, 146, 448, 65097, 65319] 0 (.node [4, 56, 80, 146, 292, 65031, 65481] 0 .leaf .leaf) .leaf) (.node [4, 56, 80, 146, 65097, 65319, 65481] 0 .leaf .leaf)) (.node [4, 56, 80, 420, 466, 65031, 65097] 0 (.node [4, 56, 80, 186, 292, 65031, 65481] 0 (.node [4, 56, 80, 146, 65319, 65481] 0 .leaf .leaf) .leaf) (.node [4, 56, 84, 146, 292, 65031, 65481] 0 .leaf .leaf))))
def b5p1 : Cache := (.node [4, 56, 186, 466, 65101, 65319, 65481] 0 (.node [4, 56, 146, 470, 65145, 65319, 65481] 0 (.node [4, 56, 146, 464, 65113, 65319, 65481] 0 (.node [4, 56, 120, 146, 466, 65319, 65481] 0 (.node [4, 56, 120, 146, 210, 65319, 65481] 0 .leaf .leaf) .leaf) (.node [4, 56, 146, 466, 65145, 65319, 65481] 0 (.node [4, 56, 146, 466, 65113, 65319, 65481] 0 .leaf .leaf) .leaf)) (.node [4, 56, 186, 210, 65097, 65319, 65481] 0 (.node [4, 56, 150, 466, 65145, 65319, 65481] 0 (.node [4, 56, 150, 466, 65097, 65447] 0 .leaf .leaf) .leaf) (.node [4, 56, 186, 466, 65097, 65319, 65481] 0 .leaf .leaf))) (.node [4, 56, 466, 65097, 65145, 65319, 65447] 0 (.node [4, 56, 466, 470, 65097, 65447] 0 (.node [4, 56, 186, 470, 65097, 65319, 65481] 0 (.node [4, 56, 186, 466, 65145, 65319, 65481] 0 .leaf .leaf) .leaf) (.node [4, 56, 466, 65031, 65097, 65145, 65447] 0 .leaf .leaf)) (.node [4, 56, 466, 65097, 65447] 0 (.node [4, 56, 466, 65097, 65175, 65447] 0 (.node [4, 56, 466, 65097, 65145, 65447] 0 .leaf .leaf) .leaf) (.node [4, 56, 466, 65145, 65175, 65319, 65481] 0 .leaf .leaf))))
def b5p2 : Cache := (.node [4, 56, 84, 146, 448, 65097, 65319] 0 b5p0 b5p1)
def b5p3 : Cache := (.node [12, 80, 146, 292, 448, 65031, 65145] 0 (.node [4, 186, 292, 466, 65031, 65113, 65481] 0 (.node [4, 146, 448, 65065, 65145, 65327] 0 (.node [4, 146, 448, 466, 65039, 65145, 65327] 0 (.node [4, 80, 186, 292, 65031, 65481] 0 .leaf .leaf) .leaf) (.node [4, 186, 292, 464, 65031, 65113, 65481] 0 (.node [4, 146, 448, 65071, 65145, 65327] 0 .leaf .leaf) .leaf)) (.node [4, 186, 466, 65031, 65145, 65319, 65481] 0 (.node [4, 186, 292, 470, 65031, 65145, 65481] 0 (.node [4, 186, 292, 466, 65031, 65145, 65481] 0 .leaf .leaf) .leaf) (.node [4, 186, 466, 65145, 65319, 65481] 0 .leaf .leaf))) (.node [20, 80, 186, 292, 448, 65031, 65097] 0 (.node [20, 56, 84, 146, 292, 65031, 65481] 0 (.node [20, 56, 68, 146, 292, 65031, 65481] 0 (.node [16, 68, 186, 292, 448, 65025, 65103] 0 .leaf .leaf) .leaf) (.node [20, 56, 466, 484, 65031, 65097, 65471] 0 .leaf .leaf)) (.node [20, 146, 316, 480, 65031, 65097, 65471] 0 (.node [20, 146, 316, 448, 65031, 65097, 65513] 0 (.node [20, 84, 186, 292, 448, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [20, 146, 316, 480, 65031, 65097, 65513] 0 .leaf .leaf))))
def b5p4 : Cache := (.node [20, 186, 448, 484, 65031, 65097, 65471] 0 (.node [20, 186, 292, 466, 65031, 65097, 65481] 0 (.node [20, 186, 292, 452, 65031, 65097, 65481] 0 (.node [20, 186, 292, 448, 65031, 65097, 65481] 0 (.node [20, 146, 480, 65031, 65097, 65471] 0 .leaf .leaf) .leaf) (.node [20, 186, 292, 464, 65031, 65097, 65481] 0 .leaf .leaf)) (.node [20, 186, 316, 484, 65031, 65097, 65481] 0 (.node [20, 186, 292, 484, 65031, 65097, 65481] 0 (.node [20, 186, 292, 468, 65031, 65097, 65481] 0 .leaf .leaf) .leaf) (.node [20, 186, 448, 484, 65031, 65097, 65343] 0 .leaf .leaf))) (.node [56, 84, 146, 292, 65031, 65103, 65481] 0 (.node [56, 84, 146, 292, 448, 65031, 65097] 0 (.node [56, 84, 146, 292, 448, 65025, 65103] 0 (.node [20, 186, 448, 65031, 65097, 65319, 65481] 0 .leaf .leaf) .leaf) (.node [56, 84, 146, 292, 65031, 65097, 65481] 0 .leaf .leaf)) (.node [56, 146, 292, 372, 65031, 65111, 65481] 0 (.node [56, 84, 146, 292, 65031, 65481] 0 (.node [56, 84, 146, 292, 65031, 65175, 65481] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 380, 65031, 65239, 65481] 0 .leaf .leaf))))
def b5p5 : Cache := (.node [20, 146, 480, 65031, 65097, 65175, 65471] 0 b5p3 b5p4)
def b5p6 : Cache := (.node [4, 80, 186, 292, 65031, 65145, 65481] 0 b5p2 b5p5)
def b5p7 : Cache := (.node [56, 442, 484, 65031, 65047, 65097] 0 (.node [56, 186, 292, 470, 65031, 65101, 65481] 0 (.node [56, 146, 316, 484, 65031, 65117, 65481] 0 (.node [56, 146, 308, 484, 65031, 65119, 65481] 0 (.node [56, 146, 292, 500, 65031, 65119, 65481] 0 .leaf .leaf) .leaf) (.node [56, 186, 210, 356, 65031, 65319, 65481] 0 (.node [56, 146, 316, 484, 65031, 65119, 65481] 0 .leaf .leaf) .leaf)) (.node [56, 402, 442, 484, 65031, 65047, 65097] 0 (.node [56, 402, 442, 484, 500, 65031, 65097] 0 (.node [56, 402, 442, 464, 484, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [56, 402, 484, 65031, 65103, 65145, 65519] 0 .leaf .leaf))) (.node [60, 186, 292, 466, 65031, 65101, 65481] 0 (.node [60, 146, 466, 65031, 65145, 65319, 65481] 0 (.node [56, 466, 484, 65031, 65097, 65175, 65447] 0 (.node [56, 452, 466, 65031, 65097, 65447] 0 .leaf .leaf) .leaf) (.node [60, 150, 292, 466, 65031, 65145, 65481] 0 .leaf .leaf)) (.node [60, 186, 466, 65031, 65097, 65319, 65481] 0 (.node [60, 186, 292, 466, 65031, 65149, 65481] 0 (.node [60, 186, 292, 466, 65031, 65145, 65481] 0 .leaf .leaf) .leaf) (.node [60, 292, 466, 65031, 65145, 65175, 65481] 0 .leaf .leaf))))
def b5p8 : Cache := (.node [80, 186, 292, 65031, 65111, 65481] 0 (.node [80, 186, 292, 466, 65031, 65145, 65481] 0 (.node [80, 186, 292, 464, 65031, 65113, 65481] 0 (.node [80, 186, 250, 292, 65031, 65481] 0 (.node [80, 186, 250, 292, 65031, 65145, 65481] 0 .leaf .leaf) .leaf) (.node [80, 186, 292, 466, 65031, 65113, 65481] 0 (.node [80, 186, 292, 466, 65031, 65103, 65481] 0 .leaf .leaf) .leaf)) (.node [80, 186, 292, 65031, 65103, 65481] 0 (.node [80, 186, 292, 65031, 65103, 65145, 65481] 0 (.node [80, 186, 292, 65031, 65047, 65481] 0 .leaf .leaf) .leaf) (.node [80, 186, 292, 65031, 65111, 65145, 65481] 0 .leaf .leaf))) (.node [80, 186, 292, 65031, 65145, 65319, 65481] 0 (.node [80, 186, 292, 65031, 65145, 65243, 65481] 0 (.node [80, 186, 292, 65031, 65113, 65481] 0 (.node [80, 186, 292, 65031, 65113, 65145, 65481] 0 .leaf .leaf) .leaf) (.node [80, 186, 292, 65031, 65145, 65275, 65481] 0 .leaf .leaf)) (.node [80, 186, 292, 65031, 65145, 65481, 65531] 0 (.node [80, 186, 292, 65031, 65145, 65481, 65499] 0 (.node [80, 186, 292, 65031, 65145, 65481] 0 .leaf .leaf) .leaf) (.node [80, 186, 292, 65031, 65243, 65481] 0 .leaf .leaf))))
def b5p9 : Cache := (.node [80, 146, 292, 448, 65031, 65039, 65531] 0 b5p7 b5p8)
def b5p10 : Cache := (.node [186, 292, 464, 65031, 65047, 65119, 65481] 0 (.node [146, 312, 442, 484, 65031, 65047, 65097] 0 (.node [80, 186, 292, 65031, 65481, 65531] 0 (.node [80, 186, 292, 65031, 65481] 0 (.node [80, 186, 292, 65031, 65319, 65481] 0 .leaf .leaf) .leaf) (.node [120, 316, 466, 484, 65031, 65097, 65175] 0 (.node [120, 186, 466, 484, 65031, 65097, 65319] 0 .leaf .leaf) .leaf)) (.node [186, 292, 464, 484, 65031, 65103, 65113] 0 (.node [186, 272, 466, 484, 65031, 65097, 65145] 0 (.node [186, 210, 292, 65031, 65113, 65481] 0 .leaf .leaf) .leaf) (.node [186, 292, 464, 65031, 65047, 65103, 65481] 0 .leaf .leaf))) (.node [186, 292, 464, 65031, 65113, 65319, 65481] 0 (.node [186, 292, 464, 65031, 65103, 65145, 65481] 0 (.node [186, 292, 464, 65031, 65103, 65119, 65481] 0 (.node [186, 292, 464, 65031, 65103, 65113, 65481] 0 .leaf .leaf) .leaf) (.node [186, 292, 464, 65031, 65113, 65119, 65481] 0 .leaf .leaf)) (.node [186, 292, 466, 65031, 65111, 65145, 65481] 0 (.node [186, 292, 466, 65031, 65103, 65113, 65481] 0 (.node [186, 292, 466, 484, 65031, 65103, 65113] 0 .leaf .leaf) .leaf) (.node [186, 292, 466, 65031, 65113, 65119, 65481] 0 .leaf .leaf))))
def b5p11 : Cache := (.node [186, 316, 466, 65031, 65145, 65319, 65481] 0 (.node [186, 292, 500, 65031, 65113, 65481] 0 (.node [186, 292, 470, 65031, 65145, 65481] 0 (.node [186, 292, 466, 65031, 65145, 65247, 65481] 0 (.node [186, 292, 466, 65031, 65145, 65149, 65481] 0 .leaf .leaf) .leaf) (.node [186, 292, 500, 65031, 65047, 65097, 65481] 0 .leaf .leaf)) (.node [186, 316, 442, 466, 484, 65031, 65097] 0 (.node [186, 308, 484, 65031, 65113, 65481] 0 (.node [186, 308, 484, 65031, 65047, 65097, 65481] 0 .leaf .leaf) .leaf) (.node [186, 316, 466, 484, 65031, 65145, 65481] 0 .leaf .leaf))) (.node [312, 442, 484, 65031, 65047, 65097] 0 (.node [186, 316, 484, 65031, 65103, 65175, 65481] 0 (.node [186, 316, 484, 65031, 65047, 65097, 65481] 0 (.node [186, 316, 466, 65103, 65319, 65481] 0 .leaf .leaf) .leaf) (.node [186, 464, 484, 65031, 65097, 65145, 65319] 0 .leaf .leaf)) (.node [316, 466, 484, 65103, 65145, 65175] 0 (.node [316, 466, 484, 65031, 65103, 65145, 65175] 0 (.node [316, 420, 466, 65031, 65097, 65145, 65531] 0 .leaf .leaf) .leaf) (.node [420, 444, 466, 65031, 65097, 65145, 65531] 0 .leaf .leaf))))
def b5p12 : Cache := (.node [186, 292, 466, 65031, 65113, 65319, 65481] 0 b5p10 b5p11)
def b5p13 : Cache := (.node [80, 186, 292, 65031, 65275, 65481] 0 b5p9 b5p12)
def bank5 : Cache := (.node [56, 146, 292, 468, 65031, 65117, 65481] 0 b5p6 b5p13)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
abbrev a5 := pricedAudit minorT minorPairs 4 bank4 hint4
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb5p0 : b5p0.inspect a5=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb5p1 : b5p1.inspect a5=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb5p2 : b5p2.inspect a5=true := by
  simp only [b5p2, Cache.inspect, checkb5p0, checkb5p1, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb5p3 : b5p3.inspect a5=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb5p4 : b5p4.inspect a5=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb5p5 : b5p5.inspect a5=true := by
  simp only [b5p5, Cache.inspect, checkb5p3, checkb5p4, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb5p6 : b5p6.inspect a5=true := by
  simp only [b5p6, Cache.inspect, checkb5p2, checkb5p5, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb5p7 : b5p7.inspect a5=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb5p8 : b5p8.inspect a5=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb5p9 : b5p9.inspect a5=true := by
  simp only [b5p9, Cache.inspect, checkb5p7, checkb5p8, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb5p10 : b5p10.inspect a5=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb5p11 : b5p11.inspect a5=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb5p12 : b5p12.inspect a5=true := by
  simp only [b5p12, Cache.inspect, checkb5p10, checkb5p11, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb5p13 : b5p13.inspect a5=true := by
  simp only [b5p13, Cache.inspect, checkb5p9, checkb5p12, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkbank5 : bank5.inspect a5=true := by
  simp only [bank5, Cache.inspect, checkb5p6, checkb5p13, Bool.and_true] <;> decide +kernel
theorem audit5 : bank5.inspect (pricedAudit minorT minorPairs 4 bank4 hint4)=true := checkbank5
theorem safe5 : knownSafe minorT 5 bank5 :=
  safe_prices minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 4 _ _ _ safe4 audit5
def t6p0 : Blob := (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 16507626934453925) (.data 6935796716145929)) (.data 18073430012198962)) (.branch 2 (.branch 1 (.data 10169322916007968) (.data 23102938369248017)) (.data 204234409001022))) (.branch 3 (.branch 2 (.branch 1 (.data 8444289632406294) (.data 124141854903424)) (.data 562962134698015)) (.branch 2 (.branch 1 (.data 18119958437304461) (.data 199367281614216)) (.data 34340089981175446)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 181286671024156) (.data 57552644394919)) (.data 763436851096)) (.branch 2 (.branch 1 (.data 7882305213301914) (.data 57540908)) (.data 13682339608384896))) (.branch 3 (.branch 2 (.branch 1 (.data 13045537154746496) (.data 6192701104606592)) (.data 33215155399560582)) (.branch 2 (.branch 1 (.data 18045985578401831) (.data 1835978316584502)) (.data 34460183204350592))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 2878215526322348) (.data 3955435441213088)) (.data 7940550895255552)) (.branch 2 (.branch 1 (.data 30466306223064960) (.data 20267229143384084)) (.data 15402488800960441))) (.branch 3 (.branch 2 (.branch 1 (.data 27586000052831114) (.data 929649219208)) (.data 564977217834409)) (.branch 2 (.branch 1 (.data 1618441673762) (.data 32088604537226556)) (.data 23667949860978714)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 118763447917840) (.data 26108422550716477)) (.data 11879132216972032)) (.branch 2 (.branch 1 (.data 618576022029) (.data 15199648799988877)) (.data 497979442954))) (.branch 3 (.branch 2 (.branch 1 (.data 23703110879154097) (.data 7588571079005824)) (.data 211901607067661)) (.branch 2 (.branch 1 (.data 30658796282283405) (.data 33840441424173727)) (.data 12399895390573100))))))
def t6p1 : Blob := (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 23120535881778959) (.data 2463352802509056)) (.data 15201688074256384)) (.branch 2 (.branch 1 (.data 30673573400216378) (.data 11823636803782553)) (.data 15297199575400501))) (.branch 3 (.branch 2 (.branch 1 (.data 7320044833210387) (.data 7930614544286096)) (.data 27101383077515192)) (.branch 2 (.branch 1 (.data 23879033813680128) (.data 32088531228974642)) (.data 75434516220732)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 30400055842183590) (.data 30802438265472)) (.data 17104397559399949)) (.branch 2 (.branch 1 (.data 1777582285176864) (.data 10696129427537958)) (.data 13765892884142239))) (.branch 3 (.branch 2 (.branch 1 (.data 1614960476187) (.data 251147688985620)) (.data 198364702900657)) (.branch 2 (.branch 1 (.data 153945133547560) (.data 26085951218389546)) (.data 18744921005706368))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 1873578398172305) (.data 16423061673481229)) (.data 33271707524059153)) (.branch 2 (.branch 1 (.data 136344059780480) (.data 7508981272955695)) (.data 17570195839781517))) (.branch 3 (.branch 2 (.branch 1 (.data 61588342594966) (.data 33412304284732959)) (.data 17453544500477998)) (.branch 2 (.branch 1 (.data 238600197444400) (.data 15762598725664827)) (.data 18117144917053696)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 123153981210630) (.data 24220504746311680)) (.data 118747381635470)) (.branch 2 (.branch 1 (.data 11432558455687962) (.data 31676319952342433)) (.data 2935426825076789))) (.branch 3 (.branch 2 (.branch 1 (.data 23199700838891528) (.data 35053716832867988)) (.data 11823532281873699)) (.branch 1 (.data 23100364563943846) (.data 13652307881820160))))))
def t6p2 : Blob := (.branch 48 t6p0 t6p1)
def t6p3 : Blob := (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 18251900001293105) (.data 450173573248)) (.data 15201229339492380)) (.branch 2 (.branch 1 (.data 4553045549860540) (.data 14914237509926912)) (.data 15359044385407012))) (.branch 3 (.branch 2 (.branch 1 (.data 278007191180694) (.data 35001728067698715)) (.data 24379059035904771)) (.branch 2 (.branch 1 (.data 190155651386035) (.data 177092239474747)) (.data 25896912018211769)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 1830045836383029) (.data 14813137401076509)) (.data 2279150274793518)) (.branch 2 (.branch 1 (.data 15201137336532992) (.data 29837447154326203)) (.data 6271895494202027))) (.branch 3 (.branch 2 (.branch 1 (.data 31661536903600676) (.data 604422157636907)) (.data 31020259348120336)) (.branch 2 (.branch 1 (.data 18748875231888409) (.data 9143679357032478)) (.data 1773379422214575))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 27857236292273152) (.data 20266345224732700)) (.data 118763945647285)) (.branch 2 (.branch 1 (.data 2511568149432960) (.data 225403642773564)) (.data 10331939001942016))) (.branch 3 (.branch 2 (.branch 1 (.data 11300720481752450) (.data 4054237186)) (.data 19417391568163341)) (.branch 2 (.branch 1 (.data 13673526899316363) (.data 14699206938136064)) (.data 8084061058762368)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 11840473516361480) (.data 32823526545690662)) (.data 1286016369430540)) (.branch 2 (.branch 1 (.data 18054062352109568) (.data 7464412735148054)) (.data 23737640268842396))) (.branch 3 (.branch 2 (.branch 1 (.data 265135327792559) (.data 19843989347762618)) (.data 98757136486145)) (.branch 2 (.branch 1 (.data 5824147481985056) (.data 277091440394253)) (.data 263883621699611))))))
def t6p4 : Blob := (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 33214817152696326) (.data 11985401317163008)) (.data 24405004156665909)) (.branch 2 (.branch 1 (.data 12450876987889210) (.data 3940649682343552)) (.data 16920075248615424))) (.branch 3 (.branch 2 (.branch 1 (.data 11259252742701109) (.data 1724144022459776)) (.data 1904362257746432)) (.branch 2 (.branch 1 (.data 15419553530268580) (.data 5103258953583232)) (.data 20829148331544622)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 31037259069702144) (.data 58049436046976)) (.data 10358777413648384)) (.branch 2 (.branch 1 (.data 101158560095635) (.data 7534239203591040)) (.data 184734865440786))) (.branch 3 (.branch 2 (.branch 1 (.data 18014676449968163) (.data 15762598723272731)) (.data 15258789125277831)) (.branch 2 (.branch 1 (.data 2815196443803648) (.data 14194366641867526)) (.data 6756499023986720))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 23667891899843341) (.data 32325657694750893)) (.data 9571255967680512)) (.branch 2 (.branch 1 (.data 1768989868056) (.data 238495314919462)) (.data 5344741992433280))) (.branch 3 (.branch 2 (.branch 1 (.data 120167038225792) (.data 264237709230102)) (.data 28711690577122194)) (.branch 2 (.branch 1 (.data 46863418) (.data 2337498957742080)) (.data 25896799885590582)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 23803773971400327) (.data 16505983755508384)) (.data 43822288896)) (.branch 2 (.branch 1 (.data 12962486242590720) (.data 3396576370973711)) (.data 32088324078699407))) (.branch 3 (.branch 2 (.branch 1 (.data 13511940538173720) (.data 238595103343757)) (.data 12522893714751503)) (.branch 1 (.data 26544239907670784) (.data 5308447612475776))))))
def t6p5 : Blob := (.branch 48 t6p3 t6p4)
def t6p6 : Blob := (.branch 95 t6p2 t6p5)
def t6p7 : Blob := (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 8799583600680) (.data 12609490384378018)) (.data 59307055906820)) (.branch 2 (.branch 1 (.data 451363738284) (.data 703692278308224)) (.data 21484803520153246))) (.branch 3 (.branch 2 (.branch 1 (.data 2929102512198784) (.data 17451452346289215)) (.data 259484822554254)) (.branch 2 (.branch 1 (.data 27594446894338952) (.data 34961308667550389)) (.data 10885166457166634)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 35172119620968064) (.data 10955534983238668)) (.data 101157754324130)) (.branch 2 (.branch 1 (.data 127543390770208) (.data 118885798532765)) (.data 7376591567374008))) (.branch 3 (.branch 2 (.branch 1 (.data 1690783797696000) (.data 8128040160763321)) (.data 57972132676782)) (.branch 2 (.branch 1 (.data 22056211870385809) (.data 147197188377216)) (.data 6852912408697235))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 18119964248625792) (.data 250539332608)) (.data 1764275472542)) (.branch 2 (.branch 1 (.data 32722397839182377) (.data 6250764519342080)) (.data 36633118967445))) (.branch 3 (.branch 2 (.branch 1 (.data 32266069741748) (.data 11259936741333680)) (.data 15200109378175017)) (.branch 2 (.branch 1 (.data 834593528127) (.data 5066555486621709)) (.data 15243637292189312)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 31201089495760896) (.data 1244651044475264)) (.data 224832170492676)) (.branch 2 (.branch 1 (.data 66075960016909) (.data 26156018860329600)) (.data 2327566629670332))) (.branch 3 (.branch 2 (.branch 1 (.data 120194761181199) (.data 8445837175620260)) (.data 26665360652501389)) (.branch 2 (.branch 1 (.data 264821004238878) (.data 33777937830381231)) (.data 13691133412873856))))))
def t6p8 : Blob := (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 12642633405) (.data 15241054440509335)) (.data 4059956100650273)) (.branch 2 (.branch 1 (.data 26631008422150174) (.data 164213306281878)) (.data 29982242564472857))) (.branch 3 (.branch 2 (.branch 1 (.data 26099176228002829) (.data 81239845797935)) (.data 17628644412017469)) (.branch 2 (.branch 1 (.data 3941581738691338) (.data 16591424373919616)) (.data 22451767920945)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 274822114315040) (.data 28838746919550995)) (.data 12949479435458343)) (.branch 2 (.branch 1 (.data 233110960816150) (.data 27188723641456294)) (.data 15200507845269902))) (.branch 3 (.branch 2 (.branch 1 (.data 80917184304025) (.data 28171595181181312)) (.data 800927705895465)) (.branch 2 (.branch 1 (.data 39590518589230) (.data 10770815977963562)) (.data 33444263536629039))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 146619211417251) (.data 12503649721090048)) (.data 57183999967232)) (.branch 2 (.branch 1 (.data 19206545900313984) (.data 155134340368026)) (.data 23080948986183687))) (.branch 3 (.branch 2 (.branch 1 (.data 7320318649615284) (.data 246785732214843)) (.data 23081650148170938)) (.branch 2 (.branch 1 (.data 21392098230011831) (.data 21494559060691645)) (.data 32288102852591650)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 14725003379474484) (.data 27722310404496409)) (.data 4059401340983816)) (.branch 2 (.branch 1 (.data 28711306624745488) (.data 2833526066855936)) (.data 2986288620109844))) (.branch 3 (.branch 2 (.branch 1 (.data 5906235392) (.data 6812921498044827)) (.data 23643898849004800)) (.branch 1 (.data 3492737530272643) (.data 33486726135713177))))))
def t6p9 : Blob := (.branch 48 t6p7 t6p8)
def t6p10 : Blob := (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 31649614004360192) (.data 115459819896895)) (.data 1183074518814464)) (.branch 2 (.branch 1 (.data 4090984321260292) (.data 13696513267994020)) (.data 230622563926016))) (.branch 3 (.branch 2 (.branch 1 (.data 57667720970240) (.data 186027113847168)) (.data 84674720)) (.branch 2 (.branch 1 (.data 11942016212716941) (.data 250688651841462)) (.data 13046327546173851)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 34533495697463983) (.data 21489439369254543)) (.data 27163446904969491)) (.branch 2 (.branch 1 (.data 33835516424099341) (.data 29366081657685632)) (.data 7415106418558592))) (.branch 3 (.branch 2 (.branch 1 (.data 25418307957982336) (.data 5630784327172142)) (.data 16889509530571447)) (.branch 2 (.branch 1 (.data 133535164024199) (.data 19822445798309935)) (.data 9570597313584807))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 237499457031476) (.data 220363229581229)) (.data 5369315864)) (.branch 2 (.branch 1 (.data 118747267284997) (.data 31526403787562650)) (.data 57178095143597))) (.branch 3 (.branch 2 (.branch 1 (.data 25963811554984587) (.data 5290859442915456)) (.data 28140682346543)) (.branch 2 (.branch 1 (.data 12464063813290774) (.data 15464438671397934)) (.data 1246205689918)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 25531278602278537) (.data 23856209938219008)) (.data 150231631659008)) (.branch 2 (.branch 1 (.data 22519410432430848) (.data 7434807781277696)) (.data 72396096667661))) (.branch 3 (.branch 2 (.branch 1 (.data 18041236955414578) (.data 133880036739207)) (.data 29961039154790404)) (.branch 1 (.data 18091124195688846) (.data 70381741121197))))))
def t6p11 : Blob := (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 6755401320154761) (.data 19704073066659890)) (.data 30501552066381444)) (.branch 2 (.branch 1 (.data 6269049993300872) (.data 31020081389705472)) (.data 1900345589760))) (.branch 3 (.branch 2 (.branch 1 (.data 765613574308) (.data 9662524050215578)) (.data 15298192566535949)) (.branch 2 (.branch 1 (.data 30510657424070912) (.data 22139766168354845)) (.data 10191216042508318)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 12095019314006912) (.data 33878908287849375)) (.data 34339950437515787)) (.branch 2 (.branch 1 (.data 22558853543599670) (.data 220833528532356)) (.data 16524157187692699))) (.branch 3 (.branch 2 (.branch 1 (.data 30399301258053296) (.data 251522418954888)) (.data 208842313285677)) (.branch 2 (.branch 1 (.data 9110250062152704) (.data 861437462293)) (.data 16529267538527371))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 150847606555040) (.data 146729869951018)) (.data 8493730650800141)) (.branch 2 (.branch 1 (.data 24413559731521464) (.data 80092615917824)) (.data 35708397827920566))) (.branch 3 (.branch 2 (.branch 1 (.data 11879125565132416) (.data 114662857968392)) (.data 21568026031952825)) (.branch 2 (.branch 1 (.data 119992037921464) (.data 235123689865229)) (.data 27585480531136404)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 34904683944676608) (.data 28285386254687136)) (.data 2815508927972097)) (.branch 2 (.branch 1 (.data 23081410672164864) (.data 27263838215077950)) (.data 57174647429773))) (.branch 3 (.branch 2 (.branch 1 (.data 20887569800101901) (.data 5634825426066189)) (.data 18265094442815505)) (.branch 1 (.data 63737409979040) (.data 2027352493469))))))
def t6p12 : Blob := (.branch 47 t6p10 t6p11)
def t6p13 : Blob := (.branch 95 t6p9 t6p12)
def t6p14 : Blob := (.branch 190 t6p6 t6p13)
def t6p15 : Blob := (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 26138208924932373) (.data 259492824488578)) (.data 16439897875284017)) (.branch 2 (.branch 1 (.data 33944947606948109) (.data 33443570331423120)) (.data 10696061214003968))) (.branch 3 (.branch 2 (.branch 1 (.data 28830481236511872) (.data 31085476834247994)) (.data 22440206648718)) (.branch 2 (.branch 1 (.data 5656615137067058) (.data 7530910320721920)) (.data 272678944724619)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 31098869070695059) (.data 11377747398410624)) (.data 4186940381331509)) (.branch 2 (.branch 1 (.data 29894280552613275) (.data 15438222391777580)) (.data 7319964413828667))) (.branch 3 (.branch 2 (.branch 1 (.data 4536525383536026) (.data 18578116792289686)) (.data 7377104641989656)) (.branch 2 (.branch 1 (.data 52776614969404) (.data 34055494996021541)) (.data 15201504190125957))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 18578119977951157) (.data 9723871510550)) (.data 2419784587149344)) (.branch 2 (.branch 1 (.data 19259805167226933) (.data 16326991852604960)) (.data 9007649478104960))) (.branch 3 (.branch 2 (.branch 1 (.data 21067858543658624) (.data 28244254824417947)) (.data 27146889522859548)) (.branch 2 (.branch 1 (.data 30964013743473557) (.data 214669)) (.data 15244539507954717)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 23160112982233901) (.data 33214906245922839)) (.data 7503720275248001)) (.branch 2 (.branch 1 (.data 35523193601086848) (.data 9571867325105933)) (.data 461977780259))) (.branch 3 (.branch 2 (.branch 1 (.data 26691748575526971) (.data 927778887808)) (.data 25364290737618951)) (.branch 2 (.branch 1 (.data 34498723612459062) (.data 27584547799957520)) (.data 3585755211898368))))))
def t6p16 : Blob := (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 33817591454194710) (.data 172833089455656)) (.data 28945621602635163)) (.branch 2 (.branch 1 (.data 15881357590792075) (.data 17596584108213774)) (.data 224747107392278))) (.branch 3 (.branch 2 (.branch 1 (.data 57174609363998) (.data 84321796884118)) (.data 16890457112461841)) (.branch 2 (.branch 1 (.data 7565086732327859) (.data 58583453244032)) (.data 23786601397031726)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 3650450813357353) (.data 28169491456197773)) (.data 8445330559343872)) (.branch 2 (.branch 1 (.data 18208671964512257) (.data 5265916929507328)) (.data 34349258648469793))) (.branch 3 (.branch 2 (.branch 1 (.data 699364375761680) (.data 212205765135125)) (.data 15230440531037568)) (.branch 2 (.branch 1 (.data 15200793110435733) (.data 221314634694670)) (.data 15275652515452675))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 57518202111388) (.data 18727619560211099)) (.data 15306412506956800)) (.branch 2 (.branch 1 (.data 19773657446629392) (.data 32882269618575)) (.data 12952262136038297))) (.branch 3 (.branch 2 (.branch 1 (.data 929659161987) (.data 27203086779109403)) (.data 33962273263357080)) (.branch 2 (.branch 1 (.data 26876066402317) (.data 10265044139084557)) (.data 25983830643277824)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 204410921831979) (.data 9008989988323733)) (.data 2309320995985309)) (.branch 2 (.branch 1 (.data 142781649518631) (.data 12991843913424259)) (.data 2816399035121715))) (.branch 3 (.branch 2 (.branch 1 (.data 24826972622307373) (.data 12008385021116420)) (.data 12948345803473805)) (.branch 1 (.data 12442081421513728) (.data 8127843355693455))))))
def t6p17 : Blob := (.branch 48 t6p15 t6p16)
def t6p18 : Blob := (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 21084414020681781) (.data 15239689917173012)) (.data 15811532600380438)) (.branch 2 (.branch 1 (.data 7975557879401406) (.data 11325691428556957)) (.data 9127844350037389))) (.branch 3 (.branch 2 (.branch 1 (.data 18534988283904) (.data 28148441257345802)) (.data 30043055803533056)) (.branch 2 (.branch 1 (.data 50547535183923) (.data 7569073267278727)) (.data 48532138498944)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 34380149663209345) (.data 21392114393350185)) (.data 18772236926945692)) (.branch 2 (.branch 1 (.data 591457751813) (.data 8483843925494528)) (.data 19234102116876338))) (.branch 3 (.branch 2 (.branch 1 (.data 25333847537221682) (.data 27784040358824607)) (.data 9149860896839994)) (.branch 2 (.branch 1 (.data 31204449298944384) (.data 3434884614528768)) (.data 15763323839512611))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 824607145724685) (.data 35523124749713792)) (.data 18190323436048417)) (.branch 2 (.branch 1 (.data 172966971621421) (.data 19843993198134586)) (.data 18596433150771200))) (.branch 3 (.branch 2 (.branch 1 (.data 23689124445689741) (.data 226091488920832)) (.data 256915011722780)) (.branch 2 (.branch 1 (.data 18099542238961308) (.data 15349288657948188)) (.data 160020056965127)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 9178724251899525) (.data 16383651094989614)) (.data 35761348224)) (.branch 2 (.branch 1 (.data 6194354574594493) (.data 102632628685184)) (.data 21393074530240181))) (.branch 3 (.branch 2 (.branch 1 (.data 27158387477192244) (.data 18111608228151437)) (.data 146889866369920)) (.branch 1 (.data 7003786054944541) (.data 29990913600816416))))))
def t6p19 : Blob := (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 12618006025000076) (.data 184718081396123)) (.data 34503857069366204)) (.branch 2 (.branch 1 (.data 7353980546371506) (.data 12597253535465489)) (.data 216160428071103))) (.branch 3 (.branch 2 (.branch 1 (.data 89584159427344) (.data 451307552805)) (.data 695215703657602)) (.branch 2 (.branch 1 (.data 59172328886329) (.data 23174387289035795)) (.data 1069716259499)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 31406948499456) (.data 21108268269749296)) (.data 2251811961405467)) (.branch 2 (.branch 1 (.data 185237403488315) (.data 9743193032164612)) (.data 198684650247936))) (.branch 3 (.branch 2 (.branch 1 (.data 755914900224) (.data 11821954927460403)) (.data 29383356256915609)) (.branch 2 (.branch 1 (.data 4503608305828267) (.data 11276739982753792)) (.data 23081508315077805))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 57626476332416) (.data 34546655401350656)) (.data 1202590910090)) (.branch 2 (.branch 1 (.data 33214543609988992) (.data 679409065401916)) (.data 29837550390612096))) (.branch 3 (.branch 2 (.branch 1 (.data 41644299000085) (.data 120365133759501)) (.data 20538877586441883)) (.branch 2 (.branch 1 (.data 32277950640423853) (.data 17070548335149973)) (.data 446808719387)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 34050469905367082) (.data 19782419112990756)) (.data 18273931616062084)) (.branch 2 (.branch 1 (.data 9276409175072280) (.data 3422476476358534)) (.data 115429125718037))) (.branch 3 (.branch 2 (.branch 1 (.data 20378176761511990) (.data 5687773707390336)) (.data 6192462192184376)) (.branch 1 (.data 7336502611152640) (.data 35154654405804048))))))
def t6p20 : Blob := (.branch 47 t6p18 t6p19)
def t6p21 : Blob := (.branch 95 t6p17 t6p20)
def t6p22 : Blob := (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 22759893407518363) (.data 14053020042)) (.data 18186781448996608)) (.branch 2 (.branch 1 (.data 1126359578296320) (.data 33407845303599104)) (.data 15350631079232384))) (.branch 3 (.branch 2 (.branch 1 (.data 31793485552557197) (.data 22096200147442944)) (.data 18099794302650385)) (.branch 2 (.branch 1 (.data 30504856507514880) (.data 7939919477677095)) (.data 22567682319204364)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 5067005728833536) (.data 1803645858037782)) (.data 10213543899873292)) (.branch 2 (.branch 1 (.data 32090016801554455) (.data 13202755621005)) (.data 1804689991900703))) (.branch 3 (.branch 2 (.branch 1 (.data 140808139312048) (.data 3377715559241763)) (.data 15257924855139072)) (.branch 2 (.branch 1 (.data 7319829280113932) (.data 32120906770404864)) (.data 58634128758051))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 18604675473349424) (.data 31583608947020710)) (.data 7517361020935986)) (.branch 2 (.branch 1 (.data 19413011784401049) (.data 13066612879923761)) (.data 6306948243275776))) (.branch 3 (.branch 2 (.branch 1 (.data 150301576158605) (.data 7319448906942138)) (.data 422338057600)) (.branch 2 (.branch 1 (.data 52776558615958) (.data 25390797111624712)) (.data 30964107541153979)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 110818060403996) (.data 18578623300931456)) (.data 34342055558610986)) (.branch 2 (.branch 1 (.data 18243376939800576) (.data 238937652068397)) (.data 14091357735885083))) (.branch 3 (.branch 2 (.branch 1 (.data 2492006426) (.data 6193549026854541)) (.data 11879883140466708)) (.branch 2 (.branch 1 (.data 25981290993942565) (.data 28368846641649553)) (.data 26817037811712))))))
def t6p23 : Blob := (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 7455971991930891) (.data 1081094799397)) (.data 7318349422494781)) (.branch 2 (.branch 1 (.data 21423606230587136) (.data 8070705384888233)) (.data 28325517451625910))) (.branch 3 (.branch 2 (.branch 1 (.data 10231828455735296) (.data 33324448581864095)) (.data 4503614750610357)) (.branch 2 (.branch 1 (.data 105897818901901) (.data 18257528024732452)) (.data 27246825946402688)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 586890253080) (.data 7318350055294995)) (.data 4087032359945472)) (.branch 2 (.branch 1 (.data 33399727391244292) (.data 24480019728898432)) (.data 159704675244544))) (.branch 3 (.branch 2 (.branch 1 (.data 2348562206605334) (.data 3976934677548416)) (.data 15438071053686797)) (.branch 2 (.branch 1 (.data 5845289161149824) (.data 28799241778364458)) (.data 33474459794931995))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 198358801924512) (.data 32651543975250688)) (.data 238814946246656)) (.branch 2 (.branch 1 (.data 6790595130315392) (.data 22140353473675264)) (.data 119004484835109))) (.branch 3 (.branch 2 (.branch 1 (.data 107477268594710) (.data 5629509290887936)) (.data 24264029931836160)) (.branch 2 (.branch 1 (.data 26016548429317311) (.data 24950289656891025)) (.data 28402771794222976)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 22553190293835931) (.data 3940661766409088)) (.data 21955781818269748)) (.branch 2 (.branch 1 (.data 18108147177344653) (.data 115208295023367)) (.data 194973119463465))) (.branch 3 (.branch 2 (.branch 1 (.data 26732769875329029) (.data 33469133992368424)) (.data 32748370370972059)) (.branch 1 (.data 3013142957981696) (.data 7496269289377165))))))
def t6p24 : Blob := (.branch 48 t6p22 t6p23)
def t6p25 : Blob := (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 25345945802525568) (.data 2062444141184)) (.data 30492277352792064)) (.branch 2 (.branch 1 (.data 13675424441697975) (.data 33310811529398043)) (.data 28408613429870621))) (.branch 3 (.branch 2 (.branch 1 (.data 20323525695725330) (.data 18174461843260080)) (.data 14078150372286080)) (.branch 2 (.branch 1 (.data 30456473996105216) (.data 230075071135900)) (.data 80517272616960)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 23139946714841135) (.data 11311925413544205)) (.data 12442904119790363)) (.branch 2 (.branch 1 (.data 1855965020601) (.data 14734383637268237)) (.data 7881302864944810))) (.branch 3 (.branch 2 (.branch 1 (.data 15883407610249238) (.data 27145947027014784)) (.data 175937967441571)) (.branch 2 (.branch 1 (.data 228703520948352) (.data 89073691869212)) (.data 18113151713591328))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 23146933386562944) (.data 3593824463523514)) (.data 190146792805152)) (.branch 2 (.branch 1 (.data 40862420369447) (.data 26458763537947680)) (.data 22154609608916992))) (.branch 3 (.branch 2 (.branch 1 (.data 11417715864797246) (.data 171534283636736)) (.data 58252968678144)) (.branch 2 (.branch 1 (.data 34340059721957376) (.data 9008546532507648)) (.data 7319071051743245)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 30408657829413760) (.data 30480249108594945)) (.data 199335398883328)) (.branch 2 (.branch 1 (.data 26169579386440205) (.data 24445279707500064)) (.data 1652062945335))) (.branch 3 (.branch 2 (.branch 1 (.data 260246343781165) (.data 35000206393085972)) (.data 33853378950153005)) (.branch 1 (.data 102563819146624) (.data 3490536960))))))
def t6p26 : Blob := (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 175926551774464) (.data 27079562691084674)) (.data 239556129964416)) (.branch 2 (.branch 1 (.data 24206863887451904) (.data 27584560407756800)) (.data 32112006280515737))) (.branch 3 (.branch 2 (.branch 1 (.data 6761927915291071) (.data 15934138205800088)) (.data 6944515441917958)) (.branch 2 (.branch 1 (.data 30535642563745550) (.data 28807204736729088)) (.data 29497701171201687)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 27615337608633856) (.data 5068067908354087)) (.data 24207681315249467)) (.branch 2 (.branch 1 (.data 21490716363066267) (.data 18577355738614445)) (.data 31525200881995776))) (.branch 3 (.branch 2 (.branch 1 (.data 10192060472628777) (.data 7441612345409547)) (.data 28716055353294848)) (.branch 2 (.branch 1 (.data 25333060652531739) (.data 241892683939847)) (.data 15258445502485768))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 3408967150405268) (.data 1457900929048)) (.data 12491963973189934)) (.branch 2 (.branch 1 (.data 15341795112861735) (.data 18014398629987999)) (.data 26460174200558774))) (.branch 3 (.branch 2 (.branch 1 (.data 21393439602478484) (.data 28179052072967936)) (.data 27788797372745472)) (.branch 2 (.branch 1 (.data 69524903076) (.data 1555942933014)) (.data 10081689147546)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 171531160535053) (.data 32088160528454402)) (.data 9615206099738039)) (.branch 2 (.branch 1 (.data 26388321377206) (.data 20544069119983659)) (.data 22571154638998187))) (.branch 3 (.branch 2 (.branch 1 (.data 14113820978978485) (.data 4405831139356)) (.data 28147507871612979)) (.branch 1 (.data 23267597441814821) (.data 50101118603291))))))
def t6p27 : Blob := (.branch 47 t6p25 t6p26)
def t6p28 : Blob := (.branch 95 t6p24 t6p27)
def t6p29 : Blob := (.branch 189 t6p21 t6p28)
def t6p30 : Blob := (.branch 379 t6p14 t6p29)
def t6p31 : Blob := (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 268728697538701) (.data 20988173736070811)) (.data 96757023642658)) (.branch 2 (.branch 1 (.data 13182495132647424) (.data 25431257314672678)) (.data 23319003096072192))) (.branch 3 (.branch 2 (.branch 1 (.data 18014413598491944) (.data 26670269484072960)) (.data 12386548247887872)) (.branch 2 (.branch 1 (.data 32128190676041782) (.data 120199044995886)) (.data 33936082793922571)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 5864491690492045) (.data 27643688880902454)) (.data 15319510374633347)) (.branch 2 (.branch 1 (.data 7412643791590528) (.data 12416726294437411)) (.data 1811995162755085))) (.branch 3 (.branch 2 (.branch 1 (.data 120132210791702) (.data 8692718608506786)) (.data 97513743073328)) (.branch 2 (.branch 1 (.data 8092862726014619) (.data 274137025282048)) (.data 9702434210123154))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 18028694393016960) (.data 7517609664710938)) (.data 7318846373466765)) (.branch 2 (.branch 1 (.data 27023701311356986) (.data 1830446348376064)) (.data 8071215629468949))) (.branch 3 (.branch 2 (.branch 1 (.data 33835788374378160) (.data 3410032234338317)) (.data 246290606722176)) (.branch 2 (.branch 1 (.data 15368027936558081) (.data 1386082910346631)) (.data 241898254947584)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 137415355089536) (.data 17605340119042)) (.data 13524245743589003)) (.branch 2 (.branch 1 (.data 769454392489) (.data 74772216536704)) (.data 15199656091274624))) (.branch 3 (.branch 2 (.branch 1 (.data 57630953707402) (.data 15201813405892653)) (.data 246924649174715)) (.branch 2 (.branch 1 (.data 29885663015175078) (.data 16156676608)) (.data 620576985090823))))))
def t6p32 : Blob := (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 20974291397804051) (.data 26164426535082011)) (.data 43980494473992)) (.branch 2 (.branch 1 (.data 4563402773) (.data 27269261)) (.data 15314005281210368))) (.branch 3 (.branch 2 (.branch 1 (.data 347117145404) (.data 118080128)) (.data 235024980902180)) (.branch 2 (.branch 1 (.data 22602014733110671) (.data 7579324760719365)) (.data 10469064731)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 32304139430240155) (.data 25008710634277892)) (.data 40510131896354)) (.branch 2 (.branch 1 (.data 18200904042398592) (.data 12565948079132078)) (.data 11352465626991380))) (.branch 3 (.branch 2 (.branch 1 (.data 31195799188671284) (.data 2042794033174)) (.data 3417291024879771)) (.branch 2 (.branch 1 (.data 22118231454830512) (.data 4078242545797891)) (.data 7318349415455010))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 20280357788898944) (.data 35588994264416422)) (.data 28710459436027140)) (.branch 2 (.branch 1 (.data 17130631798456320) (.data 23232001892941826)) (.data 30668035820422784))) (.branch 3 (.branch 2 (.branch 1 (.data 5832290712603136) (.data 240547649564)) (.data 123601132979898)) (.branch 2 (.branch 1 (.data 153931678865152) (.data 118747302101014)) (.data 4043787012)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 3940660411368198) (.data 33273397259537177)) (.data 12505543380308096)) (.branch 2 (.branch 1 (.data 190056090306176) (.data 23139121308434435)) (.data 9266691313784245))) (.branch 3 (.branch 2 (.branch 1 (.data 23644416931743414) (.data 1448478475520)) (.data 14321007686846360)) (.branch 1 (.data 19822933298610235) (.data 19283166271491200))))))
def t6p33 : Blob := (.branch 48 t6p31 t6p32)
def t6p34 : Blob := (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 29955100424592539) (.data 27097164623614464)) (.data 8446353413768832)) (.branch 2 (.branch 1 (.data 16384343080244096) (.data 19229298785633943)) (.data 30401165346734093))) (.branch 3 (.branch 2 (.branch 1 (.data 4398047036032) (.data 28356067188786580)) (.data 10289102660835348)) (.branch 2 (.branch 1 (.data 30800553346816) (.data 34902897113142051)) (.data 17002858408838408)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 19140298463239573) (.data 229626195283588)) (.data 25409370120912896)) (.branch 2 (.branch 1 (.data 57556159125383) (.data 54056577926784)) (.data 1936010195992589))) (.branch 3 (.branch 2 (.branch 1 (.data 823673554474631) (.data 22699088477017494)) (.data 74771107512348)) (.branch 2 (.branch 1 (.data 21394130354487456) (.data 2388593025585152)) (.data 4156163080568859))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 1454943243293) (.data 9064820630716477)) (.data 4126295473374892)) (.branch 2 (.branch 1 (.data 25332759245520912) (.data 5125588229406720)) (.data 93462006022172))) (.branch 3 (.branch 2 (.branch 1 (.data 118934966505623) (.data 69664)) (.data 7560242076534403)) (.branch 2 (.branch 1 (.data 6783378200199190) (.data 20969885792683649)) (.data 15423983552484480)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 30518056820146235) (.data 33312149674383277)) (.data 30400917493055501)) (.branch 2 (.branch 1 (.data 15300818390058496) (.data 13068623499984949)) (.data 30509248748192257))) (.branch 3 (.branch 2 (.branch 1 (.data 7322756046029824) (.data 7376726655092369)) (.data 184721476685472)) (.branch 1 (.data 4039207994230445) (.data 29304943618756386))))))
def t6p35 : Blob := (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 27641724765470730) (.data 7015683326167830)) (.data 84499187024269)) (.branch 2 (.branch 1 (.data 33334718764373632) (.data 23749458426595600)) (.data 10229864812747577))) (.branch 3 (.branch 2 (.branch 1 (.data 3496450541489210) (.data 5783710603858959)) (.data 18825190645436728)) (.branch 2 (.branch 1 (.data 32140925283080383) (.data 11260854508981561)) (.data 2814852846327936)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 53301350226688) (.data 259484745128847)) (.data 12385629120155057)) (.branch 2 (.branch 1 (.data 26516935178979597) (.data 33448908002857856)) (.data 28147566411513885))) (.branch 3 (.branch 2 (.branch 1 (.data 8444250914035853) (.data 23081089079712384)) (.data 24325595292767930)) (.branch 2 (.branch 1 (.data 252620864504320) (.data 30585983070459776)) (.data 57658350504113))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 20901614038551168) (.data 6192455718801536)) (.data 7320289472682651)) (.branch 2 (.branch 1 (.data 8493492721008662) (.data 124074124754971)) (.data 24264713674899456))) (.branch 3 (.branch 2 (.branch 1 (.data 34948767710970624) (.data 11383669967259149)) (.data 25372337571175693)) (.branch 2 (.branch 1 (.data 20279879150945972) (.data 20830077981902511)) (.data 57174711603339)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 18578791683137293) (.data 31652740859959833)) (.data 20974287588629632)) (.branch 2 (.branch 1 (.data 21533935251707952) (.data 27630529723711765)) (.data 19149094524027140))) (.branch 3 (.branch 2 (.branch 1 (.data 12451247630290707) (.data 22708019928338838)) (.data 17706535253835800)) (.branch 1 (.data 32652130041399434) (.data 23643898044667193))))))
def t6p36 : Blob := (.branch 47 t6p34 t6p35)
def t6p37 : Blob := (.branch 95 t6p33 t6p36)
def t6p38 : Blob := (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 28728047450460166) (.data 27021603685273012)) (.data 27584550966134928)) (.branch 2 (.branch 1 (.data 33953537597636924) (.data 7438093120962879)) (.data 5867681240975038))) (.branch 3 (.branch 2 (.branch 1 (.data 2145094995981) (.data 109996084218112)) (.data 7485826854504100)) (.branch 2 (.branch 1 (.data 123288766383510) (.data 6904938209726781)) (.data 23643898043700608)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 28926885298487326) (.data 11918711951121171)) (.data 11835155836787340)) (.branch 2 (.branch 1 (.data 57179281654070) (.data 6386044121831579)) (.data 27804458189488156))) (.branch 3 (.branch 2 (.branch 1 (.data 1652849737739) (.data 1791068995597)) (.data 40991216113307)) (.branch 2 (.branch 1 (.data 10697698430800640) (.data 24396963775006240)) (.data 32089495964753287))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 7358619007960714) (.data 34433659878509312)) (.data 8550558332387328)) (.branch 2 (.branch 1 (.data 1447480839) (.data 1689949374029728)) (.data 16448705226033945))) (.branch 3 (.branch 2 (.branch 1 (.data 15468870777636538) (.data 22082802033984147)) (.data 66314323265280)) (.branch 2 (.branch 1 (.data 242036296908833) (.data 30971043531872929)) (.data 7587626788667424)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 149533602421267) (.data 34394408480917898)) (.data 15341520102899712)) (.branch 2 (.branch 1 (.data 33777725583985536) (.data 32102063047445940)) (.data 34049676895280512))) (.branch 3 (.branch 2 (.branch 1 (.data 2934358489550875) (.data 79920787096353)) (.data 34579063941107746)) (.branch 2 (.branch 1 (.data 7549226781249957) (.data 12003204022127148)) (.data 27173069190578176))))))
def t6p39 : Blob := (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 33482341630856345) (.data 6297216)) (.data 34339994728400561)) (.branch 2 (.branch 1 (.data 20829942405975456) (.data 18015959247756288)) (.data 31613168790803734))) (.branch 3 (.branch 2 (.branch 1 (.data 11509928265711616) (.data 32088559662466710)) (.data 30053652857144506)) (.branch 2 (.branch 1 (.data 897683824574) (.data 97212327529485)) (.data 30049003527739049)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 216604713997056) (.data 250702197084808)) (.data 28403758564379392)) (.branch 2 (.branch 1 (.data 9266698350067739) (.data 142562088189969)) (.data 251839237260599))) (.branch 3 (.branch 2 (.branch 1 (.data 7881865747073837) (.data 15199831547857293)) (.data 30487926410870818)) (.branch 2 (.branch 1 (.data 11452513238653615) (.data 27862827349838245)) (.data 9268382229364778))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 12482755511025714) (.data 15199648784963728)) (.data 212205744275482)) (.branch 2 (.branch 1 (.data 251043569945246) (.data 24771723438211072)) (.data 2251808142215693))) (.branch 3 (.branch 2 (.branch 1 (.data 115792344386838) (.data 6373044331219993)) (.data 23768315795082773)) (.branch 2 (.branch 1 (.data 50069244708493) (.data 34401521508834454)) (.data 33873766633331769)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 1284237164589) (.data 168716528901762)) (.data 1752453791744)) (.branch 2 (.branch 1 (.data 25334478776208050) (.data 6333781861089280)) (.data 15257591372323328))) (.branch 3 (.branch 2 (.branch 1 (.data 28201829034985135) (.data 18248437479070646)) (.data 18015446247101218)) (.branch 1 (.data 9251410238005) (.data 8032732146221599))))))
def t6p40 : Blob := (.branch 48 t6p38 t6p39)
def t6p41 : Blob := (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 931739475840) (.data 27160031382016)) (.data 12443802855801101)) (.branch 2 (.branch 1 (.data 5631057265167781) (.data 140744782249991)) (.data 16330702714945966))) (.branch 3 (.branch 2 (.branch 1 (.data 35465847070104755) (.data 35266849115196)) (.data 3615686706)) (.branch 2 (.branch 1 (.data 18785335268431879) (.data 23349228927451152)) (.data 523002861849)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 26459763485445504) (.data 23095668016944896)) (.data 13214700601)) (.branch 2 (.branch 1 (.data 19400710874371135) (.data 11276601457115154)) (.data 6764205467130148))) (.branch 3 (.branch 2 (.branch 1 (.data 203834377847424) (.data 12429810444486318)) (.data 255808309724559)) (.branch 2 (.branch 1 (.data 24334879120869910) (.data 35467443518457483)) (.data 6125008175117))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 1244775062194) (.data 5805435353307168)) (.data 21460144518856704)) (.branch 2 (.branch 1 (.data 1689193468844592) (.data 11537087841124352)) (.data 43997502849165))) (.branch 3 (.branch 2 (.branch 1 (.data 30629108960466069) (.data 12384900898357248)) (.data 3378677195555767)) (.branch 2 (.branch 1 (.data 18200322132410385) (.data 9706496208819456)) (.data 6343575821046925)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 199195573309968) (.data 4157063157042076)) (.data 29274131035855232)) (.branch 2 (.branch 1 (.data 30964346871873556) (.data 6870931481824013)) (.data 25333854664015872))) (.branch 3 (.branch 2 (.branch 1 (.data 29477706814980109) (.data 118761214448936)) (.data 3940664566743040)) (.branch 1 (.data 2451704888950786) (.data 25332751463792768))))))
def t6p42 : Blob := (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 25895701347041280) (.data 28179898931609621)) (.data 24215685444078987)) (.branch 2 (.branch 1 (.data 1008784952452) (.data 31527168880156033)) (.data 7438402425618451))) (.branch 3 (.branch 2 (.branch 1 (.data 241896048066560) (.data 2947905833615360)) (.data 8881724555264)) (.branch 2 (.branch 1 (.data 127854486491650) (.data 59138231025664)) (.data 1374492940581)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 15199752205616000) (.data 27040638811769741)) (.data 7460774908362765)) (.branch 2 (.branch 1 (.data 5188425569536) (.data 18266394173234957)) (.data 132567754047488))) (.branch 3 (.branch 2 (.branch 1 (.data 12461468042182698) (.data 32651168165625883)) (.data 796241035314)) (.branch 2 (.branch 1 (.data 5079847336415776) (.data 11901122449442946)) (.data 33448346402865152))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 15033146391) (.data 7319112680211213)) (.data 4570914159067187)) (.branch 2 (.branch 1 (.data 5748250292600856) (.data 141188319419648)) (.data 5220697299271680))) (.branch 3 (.branch 2 (.branch 1 (.data 10310136713707533) (.data 259558090349455)) (.data 6447786367407232)) (.branch 2 (.branch 1 (.data 10134339899785235) (.data 10872330410967084)) (.data 15306820092428288)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 1187472558031104) (.data 4134438709788676)) (.data 3997839848381467)) (.branch 2 (.branch 1 (.data 264707488226058) (.data 101435155878939)) (.data 2253049387582720))) (.branch 3 (.branch 2 (.branch 1 (.data 13158961192632354) (.data 101263788330637)) (.data 25593163123214854)) (.branch 1 (.data 7319176445083648) (.data 5631335660525696))))))
def t6p43 : Blob := (.branch 47 t6p41 t6p42)
def t6p44 : Blob := (.branch 95 t6p40 t6p43)
def t6p45 : Blob := (.branch 189 t6p37 t6p44)
def t6p46 : Blob := (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 34028145149690783) (.data 15265625077765673)) (.data 824961516032)) (.branch 2 (.branch 1 (.data 13686731505752075) (.data 65355823)) (.data 24771588147136408))) (.branch 3 (.branch 2 (.branch 1 (.data 27026036455637046) (.data 2960400716923838)) (.data 1315019396488333)) (.branch 2 (.branch 1 (.data 7597041265937688) (.data 15437149000171914)) (.data 5881197238419488)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 12082327120076203) (.data 20267265960525869)) (.data 268535850862848)) (.branch 2 (.branch 1 (.data 15297539636985883) (.data 40029095611928)) (.data 23649229529093006))) (.branch 3 (.branch 2 (.branch 1 (.data 24290421887702154) (.data 16348331093745152)) (.data 26732954488012809)) (.branch 2 (.branch 1 (.data 33452991355241344) (.data 235123704905909)) (.data 15201203521241147))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 3531645340700987) (.data 24770253779668480)) (.data 3989028208744093)) (.branch 2 (.branch 1 (.data 7318349503529005) (.data 103116260165504)) (.data 58730993423768))) (.branch 3 (.branch 2 (.branch 1 (.data 11822395719468717) (.data 259491187015712)) (.data 27835236368780301)) (.branch 2 (.branch 1 (.data 18820341942177152) (.data 12610378920333995)) (.data 13512972253006248)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 59032206201404) (.data 18142869625767424)) (.data 10200843264)) (.branch 2 (.branch 1 (.data 67351630536497) (.data 24375382619017472)) (.data 4677341272478))) (.branch 3 (.branch 2 (.branch 1 (.data 203412906170378) (.data 13159882910554498)) (.data 98518287076525)) (.branch 2 (.branch 1 (.data 30671985080915086) (.data 237735097176192)) (.data 193527787211554))))))
def t6p47 : Blob := (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 33215493708323712) (.data 27252097400258608)) (.data 23301783229040702)) (.branch 2 (.branch 1 (.data 141321639561143) (.data 22520101388091410)) (.data 96761415326093))) (.branch 3 (.branch 2 (.branch 1 (.data 25549360285173515) (.data 96760548556800)) (.data 87960930222115)) (.branch 2 (.branch 1 (.data 30399373451987093) (.data 1560980131487)) (.data 61620246)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 6018960061) (.data 9725936882685952)) (.data 153933553336323)) (.branch 2 (.branch 1 (.data 181880349528246) (.data 31636465550068277)) (.data 25333483780431104))) (.branch 3 (.branch 2 (.branch 1 (.data 23285010593251328) (.data 27586234853559680)) (.data 15222604537321740)) (.branch 2 (.branch 1 (.data 13731800778638592) (.data 23103187507036167)) (.data 20525693064448800))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 1244647232015408) (.data 14131960137932095)) (.data 273138473109142)) (.branch 2 (.branch 1 (.data 8620187112701965) (.data 27255862678815)) (.data 31582487700522637))) (.branch 3 (.branch 2 (.branch 1 (.data 15296422476172690) (.data 140851610109568)) (.data 23643898134732451)) (.branch 2 (.branch 1 (.data 6924559949451414) (.data 198118916873149)) (.data 9862614975384)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 15762598799343656) (.data 39589769478144)) (.data 20439549109010445)) (.branch 2 (.branch 1 (.data 57180510966560) (.data 10133099246181043)) (.data 277915818791067))) (.branch 3 (.branch 2 (.branch 1 (.data 18740423271074688) (.data 22541847411169281)) (.data 19269697254146103)) (.branch 1 (.data 21432472317546112) (.data 15459554750600704))))))
def t6p48 : Blob := (.branch 48 t6p46 t6p47)
def t6p49 : Blob := (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 28321646282043) (.data 2874101651818173)) (.data 3940658819632640)) (.branch 2 (.branch 1 (.data 15762599501108102) (.data 7503834805848867)) (.data 4082563737984768))) (.branch 3 (.branch 2 (.branch 1 (.data 19852798920048667) (.data 16424094820110727)) (.data 2838183114967813)) (.branch 2 (.branch 1 (.data 15819780280671263) (.data 171977497381046)) (.data 5097718208941)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 28729430843507609) (.data 23218249657549320)) (.data 15445939384868224)) (.branch 2 (.branch 1 (.data 24321207139440640) (.data 1867506177691)) (.data 1399162906755098))) (.branch 3 (.branch 2 (.branch 1 (.data 279207317867409) (.data 7597281874280631)) (.data 53239630269197)) (.branch 2 (.branch 1 (.data 15199650353348608) (.data 22013769541320706)) (.data 2464569821977472))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 2511290587301695) (.data 6219710450892822)) (.data 23697705393985581)) (.branch 2 (.branch 1 (.data 35022091134771114) (.data 79214791737394)) (.data 1349498437642))) (.branch 3 (.branch 2 (.branch 1 (.data 9680143151759360) (.data 5858201509563520)) (.data 13225386550761501)) (.branch 2 (.branch 1 (.data 9007213824347553) (.data 24415377295412656)) (.data 89373169156127)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 1008894266115) (.data 5338913048192)) (.data 14495598988)) (.branch 2 (.branch 1 (.data 562949981276955) (.data 12504303697189032)) (.data 11888366409342617))) (.branch 3 (.branch 2 (.branch 1 (.data 7401912399826318) (.data 16409563339510701)) (.data 195239352683296)) (.branch 1 (.data 8052872560787506) (.data 2344158824546357))))))
def t6p50 : Blob := (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 7375901956407323) (.data 246290728361129)) (.data 24875354868945024)) (.branch 2 (.branch 1 (.data 259484778041904) (.data 32090259156522385)) (.data 11514092745757864))) (.branch 3 (.branch 2 (.branch 1 (.data 25377361094512797) (.data 7476693863093261)) (.data 28710461851566098)) (.branch 2 (.branch 1 (.data 12384904979418368) (.data 15860605396080000)) (.data 15379984562706100)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 25451598288182272) (.data 33407809138297098)) (.data 15842697193816064)) (.branch 2 (.branch 1 (.data 15200408952033307) (.data 6192900190765069)) (.data 26491410780063))) (.branch 3 (.branch 2 (.branch 1 (.data 31654303846367245) (.data 92746371373490)) (.data 12957751271572096)) (.branch 2 (.branch 1 (.data 33777003111464999) (.data 14074888726484630)) (.data 21393865184141098))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 15199656577337088) (.data 28147508677280899)) (.data 5266263982999168)) (.branch 2 (.branch 1 (.data 198877951989024) (.data 7411055459273229)) (.data 15200960050042893))) (.branch 3 (.branch 2 (.branch 1 (.data 146829668777988) (.data 10213679287373184)) (.data 220761319014426)) (.branch 2 (.branch 1 (.data 24266030230536704) (.data 83779310325514)) (.data 124872460107818)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 27624131747823616) (.data 106490818679843)) (.data 2078227745069)) (.branch 2 (.branch 1 (.data 15398637262112651) (.data 2934371049491072)) (.data 22012237395102464))) (.branch 3 (.branch 2 (.branch 1 (.data 34397137679156521) (.data 7883227029045284)) (.data 15208447920309504)) (.branch 1 (.data 25346491806322229) (.data 151081111789450))))))
def t6p51 : Blob := (.branch 47 t6p49 t6p50)
def t6p52 : Blob := (.branch 95 t6p48 t6p51)
def t6p53 : Blob := (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 15368152722902400) (.data 167125873314560)) (.data 621333054488628)) (.branch 2 (.branch 1 (.data 5666104466821787) (.data 13662509213059072)) (.data 18225504811946251))) (.branch 3 (.branch 2 (.branch 1 (.data 58732153429817) (.data 5066550117748152)) (.data 57418075603719)) (.branch 2 (.branch 1 (.data 28962390165343616) (.data 28223741947350712)) (.data 25962874725745558)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 10134954638049325) (.data 3431754610248347)) (.data 15329235766183596)) (.branch 2 (.branch 1 (.data 13000969085093520) (.data 16993287)) (.data 282162))) (.branch 3 (.branch 2 (.branch 1 (.data 237538897821735) (.data 9572227223655176)) (.data 1514351824029)) (.branch 2 (.branch 1 (.data 25563301775673216) (.data 9127527080399616)) (.data 11318139769847808))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 31609213732621581) (.data 35506846395533568)) (.data 29893939847694848)) (.branch 2 (.branch 1 (.data 23830162309857309) (.data 7318906434149762)) (.data 13510937982999070))) (.branch 3 (.branch 2 (.branch 1 (.data 19400719467544577) (.data 20848149321942528)) (.data 7517113141)) (.branch 2 (.branch 1 (.data 33271531421959071) (.data 31610822933381133)) (.data 4011032142122266)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 13677993472513664) (.data 16497828381821952)) (.data 18015979173761024)) (.branch 2 (.branch 1 (.data 25961670738953486) (.data 34045909731904512)) (.data 1125901253214384))) (.branch 3 (.branch 2 (.branch 1 (.data 141768280771341) (.data 34340603523550592)) (.data 33334581214790573)) (.branch 2 (.branch 1 (.data 17627610962871220) (.data 33777938180612000)) (.data 30400568869208064))))))
def t6p54 : Blob := (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 21629599720934973) (.data 14676596396970245)) (.data 20376596175128218)) (.branch 2 (.branch 1 (.data 5771302249958688) (.data 6193518150162560)) (.data 11316189842767872))) (.branch 3 (.branch 2 (.branch 1 (.data 27022905044897301) (.data 89094802032286)) (.data 31231181163167758)) (.branch 2 (.branch 1 (.data 7319861223262976) (.data 15199765243366960)) (.data 7398281151994752)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 8053428362) (.data 79181211764224)) (.data 25954042144358415)) (.branch 2 (.branch 1 (.data 1236747458052152) (.data 18121547604775087)) (.data 46149423597056))) (.branch 3 (.branch 2 (.branch 1 (.data 7349727085462313) (.data 19374571971399867)) (.data 7579380327161613)) (.branch 2 (.branch 1 (.data 261515459349567) (.data 1341490155783)) (.data 15275730951127552))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 1879561856) (.data 216813534019626)) (.data 7401924654366747)) (.branch 2 (.branch 1 (.data 2867529842988288) (.data 164285775497896)) (.data 30443807652926080))) (.branch 3 (.branch 2 (.branch 1 (.data 35004274211686068) (.data 29837291162304568)) (.data 32318704411216768)) (.branch 2 (.branch 1 (.data 167897081533243) (.data 5828893726475904)) (.data 5853807540539164)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 33333825321225641) (.data 3650894001033014)) (.data 23081129284211355)) (.branch 2 (.branch 1 (.data 13569879190115585) (.data 25896467015581741)) (.data 1321174984986509))) (.branch 3 (.branch 2 (.branch 1 (.data 28415839453195) (.data 17451800749670401)) (.data 668503182934038)) (.branch 1 (.data 114433623916606) (.data 2253586549637120))))))
def t6p55 : Blob := (.branch 48 t6p53 t6p54)
def t6p56 : Blob := (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 5784980921783318) (.data 4399233817379)) (.data 1855501370397)) (.branch 2 (.branch 1 (.data 5070982849912250) (.data 3378261287945472)) (.data 33777204705889280))) (.branch 3 (.branch 2 (.branch 1 (.data 28223230075081984) (.data 7432704578863125)) (.data 9571288179972864)) (.branch 2 (.branch 1 (.data 15201334338784128) (.data 247260241724680)) (.data 13723666871271433)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 10793187635707904) (.data 7319486783324176)) (.data 15201641670200728)) (.branch 2 (.branch 1 (.data 20267916370906624) (.data 893353705472)) (.data 22994181750784))) (.branch 3 (.branch 2 (.branch 1 (.data 19823301365022769) (.data 80367495567360)) (.data 15256838472075166)) (.branch 2 (.branch 1 (.data 12385517572736768) (.data 11937817167773707)) (.data 7331612254060545))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 5631080101220362) (.data 9750073378)) (.data 33214185552740352)) (.branch 2 (.branch 1 (.data 6756945629861526) (.data 197917488979072)) (.data 20970484158578746))) (.branch 3 (.branch 2 (.branch 1 (.data 158644818084736) (.data 14897867225683353)) (.data 17127264527958059)) (.branch 2 (.branch 1 (.data 1319930693905) (.data 27021710268727351)) (.data 33231742643308941)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 124698283562805) (.data 15412576136189973)) (.data 11259515076870161)) (.branch 2 (.branch 1 (.data 79180732170245) (.data 26732254429380671)) (.data 33962955330551818))) (.branch 3 (.branch 2 (.branch 1 (.data 31643953304436748) (.data 33804210227429382)) (.data 15226483706430750)) (.branch 1 (.data 13666524195962887) (.data 16986016371968829))))))
def t6p57 : Blob := (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 27241506073533875) (.data 7441567182753799)) (.data 118893128138752)) (.branch 2 (.branch 1 (.data 190009381339163) (.data 59138478802349)) (.data 193661713730197))) (.branch 3 (.branch 2 (.branch 1 (.data 6232047243041408) (.data 25452044965911682)) (.data 260393129805440)) (.branch 2 (.branch 1 (.data 94225146432520) (.data 697126880918)) (.data 14362421909248)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 7340994400060333) (.data 56991360)) (.data 15199662701118644)) (.branch 2 (.branch 1 (.data 25510215999294848) (.data 29538280125874176)) (.data 145582211816192))) (.branch 3 (.branch 2 (.branch 1 (.data 5828339340920334) (.data 193964213193216)) (.data 12085839176568963)) (.branch 2 (.branch 1 (.data 9570152819674683) (.data 25952882136186937)) (.data 3940649723074979))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 3502569853636666) (.data 3378223211921460)) (.data 29502096087307264)) (.branch 2 (.branch 1 (.data 5631431048953856) (.data 32770294844431154)) (.data 23341892587376946))) (.branch 3 (.branch 2 (.branch 1 (.data 281331848362) (.data 119193932400276)) (.data 7544035698807168)) (.branch 2 (.branch 1 (.data 27062107896252949) (.data 3980232092553856)) (.data 57213572697110)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 32317292836585527) (.data 6979699813335091)) (.data 8136386045855510)) (.branch 2 (.branch 1 (.data 28204679530725376) (.data 53704271527936)) (.data 36833639534270))) (.branch 3 (.branch 2 (.branch 1 (.data 76568342921227) (.data 57636313695416)) (.data 18077352529498893)) (.branch 1 (.data 197912120624256) (.data 19264482343980928))))))
def t6p58 : Blob := (.branch 47 t6p56 t6p57)
def t6p59 : Blob := (.branch 95 t6p55 t6p58)
def t6p60 : Blob := (.branch 189 t6p52 t6p59)
def t6p61 : Blob := (.branch 378 t6p45 t6p60)
def t6p62 : Blob := (.branch 757 t6p30 t6p61)
def t6p63 : Blob := (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 30114356264402960) (.data 1962083696663)) (.data 9704843511821)) (.branch 2 (.branch 1 (.data 18802615253713664) (.data 17453241483609622)) (.data 16035277613776903))) (.branch 3 (.branch 2 (.branch 1 (.data 21009855851121792) (.data 2498856550875196)) (.data 120471685434793)) (.branch 2 (.branch 1 (.data 1866264285952) (.data 12487230983506455)) (.data 9222853052620288)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 27269060989681680) (.data 11259445749220744)) (.data 2873850939703296)) (.branch 2 (.branch 1 (.data 75041754793376) (.data 23081398351026093)) (.data 15234836604654012))) (.branch 3 (.branch 2 (.branch 1 (.data 33381173044450432) (.data 220933118496128)) (.data 3013118515925000)) (.branch 2 (.branch 1 (.data 18252723095028154) (.data 34045625397937796)) (.data 61572772796059))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 132876440439552) (.data 9064373882818494)) (.data 7591581918267447)) (.branch 2 (.branch 1 (.data 132397530152977) (.data 15859458798263309)) (.data 119468877938694))) (.branch 3 (.branch 2 (.branch 1 (.data 7965145968385152) (.data 123261054763776)) (.data 76317811146752)) (.branch 2 (.branch 1 (.data 1689854614177434) (.data 1126633809739780)) (.data 5827416459271462)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 7416071711988518) (.data 221036197658654)) (.data 1785606900288384)) (.branch 2 (.branch 1 (.data 446676779036) (.data 8523420044103040)) (.data 22518011022233728))) (.branch 3 (.branch 2 (.branch 1 (.data 26648018113527835) (.data 255102620024832)) (.data 215991221181208)) (.branch 2 (.branch 1 (.data 98749891186957) (.data 167815449415725)) (.data 21559987288033059))))))
def t6p64 : Blob := (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 6963181731872906) (.data 10133408416979607)) (.data 3620760516040960)) (.branch 2 (.branch 1 (.data 7438818663732360) (.data 15362391550778169)) (.data 75694579746464))) (.branch 3 (.branch 2 (.branch 1 (.data 14871009388301714) (.data 18833366426505236)) (.data 21393483625398285)) (.branch 2 (.branch 1 (.data 13774689489633294) (.data 25927996909061938)) (.data 7535853786455836)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 76629558707328) (.data 4016497231921179)) (.data 19760432168371885)) (.branch 2 (.branch 1 (.data 11824127228775168) (.data 6396558682538006)) (.data 26471848240170648))) (.branch 3 (.branch 2 (.branch 1 (.data 5827420245300133) (.data 9380263706630)) (.data 14503836336416)) (.branch 2 (.branch 1 (.data 16422307283931264) (.data 1380928454715)) (.data 155109091466914))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 26151516847441680) (.data 12442073873728287)) (.data 21957212846951936)) (.branch 2 (.branch 1 (.data 22623565748753319) (.data 5630786414788630)) (.data 15345236434206782))) (.branch 3 (.branch 2 (.branch 1 (.data 30616153940365056) (.data 15403505070119816)) (.data 19375230979934735)) (.branch 2 (.branch 1 (.data 10792806184470702) (.data 20464390663229979)) (.data 14636905043986715)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 4736766718268466) (.data 31117141195473929)) (.data 97690642208256)) (.branch 2 (.branch 1 (.data 16458944965181485) (.data 208744560462634)) (.data 145182337581568))) (.branch 3 (.branch 2 (.branch 1 (.data 4083380046037915) (.data 12997052611597091)) (.data 15322794153739776)) (.branch 1 (.data 19140298685110400) (.data 22012669465566336))))))
def t6p65 : Blob := (.branch 48 t6p63 t6p64)
def t6p66 : Blob := (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 2130669014462) (.data 7477133036110208)) (.data 3941584366747705)) (.branch 2 (.branch 1 (.data 7247978275) (.data 28243705386112)) (.data 14075411904744992))) (.branch 3 (.branch 2 (.branch 1 (.data 211567258779909) (.data 17453592344657933)) (.data 7482185274613261)) (.branch 2 (.branch 1 (.data 12949877294745224) (.data 7319630636908587)) (.data 25897553317073408)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 517101060132) (.data 15199664582432128)) (.data 28149560933207296)) (.branch 2 (.branch 1 (.data 24771425207190401) (.data 8083918798970006)) (.data 1688849860400397))) (.branch 3 (.branch 2 (.branch 1 (.data 23657332768672781) (.data 3942383498559493)) (.data 259484744155179)) (.branch 2 (.branch 1 (.data 2986967598696871) (.data 2385303890001927)) (.data 12947860740063232))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 3940663725739405) (.data 237508324229120)) (.data 19216542676664320)) (.branch 2 (.branch 1 (.data 21532844636487694) (.data 102339138551809)) (.data 120430903958953))) (.branch 3 (.branch 2 (.branch 1 (.data 20856464325591040) (.data 28218809240733312)) (.data 32677492034640558)) (.branch 2 (.branch 1 (.data 7349278085518899) (.data 35071584989352333)) (.data 18217159702347776)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 13088899239575611) (.data 7424737114327869)) (.data 12386665874228352)) (.branch 2 (.branch 1 (.data 14694665584381592) (.data 15424395862839963)) (.data 12398860035784704))) (.branch 3 (.branch 2 (.branch 1 (.data 20913749294892718) (.data 15328089238)) (.data 251135371841325)) (.branch 1 (.data 277080440946688) (.data 32651100912699316))))))
def t6p67 : Blob := (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 26618561078233633) (.data 234693712842804)) (.data 83750371950606)) (.branch 2 (.branch 1 (.data 22575172813537317) (.data 15201641665937468)) (.data 7543868205596707))) (.branch 3 (.branch 2 (.branch 1 (.data 9007657265188244) (.data 17057411144371629)) (.data 19786819895905664)) (.branch 2 (.branch 1 (.data 8129067526127616) (.data 1786735762304)) (.data 54910379363770)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 30457470763915423) (.data 1688861135327514)) (.data 16524117161525254)) (.branch 2 (.branch 1 (.data 5067236857352725) (.data 15199665163639317)) (.data 24343634167989909))) (.branch 3 (.branch 2 (.branch 1 (.data 2253827090677782) (.data 13145764511350784)) (.data 15372342973190176)) (.branch 2 (.branch 1 (.data 17497284489336960) (.data 17522232430034944)) (.data 15397572378546215))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 89337763093888) (.data 29836347617677354)) (.data 106661513770)) (.branch 2 (.branch 1 (.data 175938853670318) (.data 18578585470140800)) (.data 4162526460239158))) (.branch 3 (.branch 2 (.branch 1 (.data 33214803174890624) (.data 30586185594898056)) (.data 22144164211476750)) (.branch 2 (.branch 1 (.data 2490237171275432) (.data 237511170301451)) (.data 29475723018321933)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 13774683369773331) (.data 33214051862429702)) (.data 13155484939574922)) (.branch 2 (.branch 1 (.data 10723683471990165) (.data 20927871589548053)) (.data 18072025508483968))) (.branch 3 (.branch 2 (.branch 1 (.data 238607289812736) (.data 7577841118254362)) (.data 18684292156872320)) (.branch 1 (.data 7438551306864768) (.data 11533747858391040))))))
def t6p68 : Blob := (.branch 47 t6p66 t6p67)
def t6p69 : Blob := (.branch 95 t6p65 t6p68)
def t6p70 : Blob := (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 28808063641656327) (.data 10191561747402285)) (.data 7412232574992384)) (.branch 2 (.branch 1 (.data 9007343942485421) (.data 5643702228061581)) (.data 114910239754240))) (.branch 3 (.branch 2 (.branch 1 (.data 6467162583633322) (.data 212218385940488)) (.data 15434705323442176)) (.branch 2 (.branch 1 (.data 7323034399527870) (.data 30975448825464861)) (.data 3391718494191625)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 31758610342448566) (.data 109952783876113)) (.data 53336542775936)) (.branch 2 (.branch 1 (.data 6984097939572367) (.data 19197487248769057)) (.data 27586334499536939))) (.branch 3 (.branch 2 (.branch 1 (.data 1201125292546176) (.data 7430438109237301)) (.data 32184904414842254)) (.branch 2 (.branch 1 (.data 25486690330745879) (.data 116663)) (.data 7882433219264537))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 19175483593998376) (.data 13511569291875211)) (.data 25895704929337394)) (.branch 2 (.branch 1 (.data 35743691184375439) (.data 58627724155021)) (.data 17452479349165114))) (.branch 3 (.branch 2 (.branch 1 (.data 19069757771019) (.data 9645260797903232)) (.data 18260867114076475)) (.branch 2 (.branch 1 (.data 19140298416330384) (.data 12663702322937856)) (.data 25404807615873440)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 33491572847218432) (.data 8695590787629089)) (.data 256645003558967)) (.branch 2 (.branch 1 (.data 1238561197440) (.data 1965926790464799)) (.data 132403387432960))) (.branch 3 (.branch 2 (.branch 1 (.data 22778171955724350) (.data 202452947386416)) (.data 7489875406225408)) (.branch 2 (.branch 1 (.data 25953185726251069) (.data 7320376620031768)) (.data 114355496550445))))))
def t6p71 : Blob := (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 14275252846592) (.data 13656385456095281)) (.data 12569628295693325)) (.branch 2 (.branch 1 (.data 7569150283530245) (.data 3377704821673112)) (.data 10855478312550462))) (.branch 3 (.branch 2 (.branch 1 (.data 17604312514560) (.data 15271682883553558)) (.data 162830905071245)) (.branch 2 (.branch 1 (.data 15261228654249728) (.data 7525236359289987)) (.data 17719729440260128)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 755914442368) (.data 216628222720)) (.data 8564412554723383)) (.branch 2 (.branch 1 (.data 589216433792) (.data 1718033321357)) (.data 5631290623659960))) (.branch 3 (.branch 2 (.branch 1 (.data 162981929633676) (.data 20830119235567616)) (.data 21956020579090452)) (.branch 2 (.branch 1 (.data 15232124600713472) (.data 31793928395658038)) (.data 168362718527488))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 116069343698742) (.data 17007933053290129)) (.data 33883306316242176)) (.branch 2 (.branch 1 (.data 2814757847433248) (.data 19387344981790626)) (.data 84025741990912))) (.branch 3 (.branch 2 (.branch 1 (.data 32114542874022314) (.data 158329750589705)) (.data 12613602225897525)) (.branch 2 (.branch 1 (.data 146063346374299) (.data 7582237606287134)) (.data 149543781925787)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 71672269728) (.data 8492631386488841)) (.data 33368846203624750)) (.branch 2 (.branch 1 (.data 14123810975336584) (.data 118750745677056)) (.data 24225751508090917))) (.branch 3 (.branch 2 (.branch 1 (.data 219902382456884) (.data 9572113944415649)) (.data 589752893440)) (.branch 1 (.data 140741280453933) (.data 109954921809076))))))
def t6p72 : Blob := (.branch 48 t6p70 t6p71)
def t6p73 : Blob := (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 22518066980175876) (.data 18726888057045014)) (.data 1848419438331520)) (.branch 2 (.branch 1 (.data 33275620030940800) (.data 19310188199944)) (.data 175934208756140))) (.branch 3 (.branch 2 (.branch 1 (.data 1798027198503) (.data 25333072744874112)) (.data 18248082659922693)) (.branch 2 (.branch 1 (.data 15763045490262069) (.data 52791372633867)) (.data 20481702629477386)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 2073788104761) (.data 22734268927578160)) (.data 26674163685031936)) (.branch 2 (.branch 1 (.data 3940649674050826) (.data 106531139879424)) (.data 17148464450797580))) (.branch 3 (.branch 2 (.branch 1 (.data 10230478150321294) (.data 7350862343487501)) (.data 2370552975065109)) (.branch 2 (.branch 1 (.data 28851496804895295) (.data 31621956563180090)) (.data 15762844952215574))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 20456656587293489) (.data 7555846945554489)) (.data 25518918179227925)) (.branch 2 (.branch 1 (.data 18016568004844059) (.data 1944869111075366)) (.data 17451464251366167))) (.branch 3 (.branch 2 (.branch 1 (.data 15199660822267291) (.data 142903494956800)) (.data 125074011081499)) (.branch 2 (.branch 1 (.data 2309936593912251) (.data 1836904272047)) (.data 1364116350437567)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 27845584354284928) (.data 33281921740883637)) (.data 806048128)) (.branch 2 (.branch 1 (.data 24788459161911960) (.data 252208264871978)) (.data 14721156108521261))) (.branch 3 (.branch 2 (.branch 1 (.data 30963078515235135) (.data 1294779999518740)) (.data 1799115456800)) (.branch 1 (.data 19888350310187008) (.data 15833001800228224))))))
def t6p74 : Blob := (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 65970764897664) (.data 385247580544)) (.data 23082940965587757)) (.branch 2 (.branch 1 (.data 7318361474079744) (.data 16330505702703158)) (.data 31670887304763030))) (.branch 3 (.branch 2 (.branch 1 (.data 264475796622111) (.data 13762429473479228)) (.data 7530148470079540)) (.branch 2 (.branch 1 (.data 7531558846414848) (.data 894185768628)) (.data 14777449546630834)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 61576807715757) (.data 75453985787415)) (.data 2523332758)) (.branch 2 (.branch 1 (.data 197916230975549) (.data 18128756309295165)) (.data 138196312657046))) (.branch 3 (.branch 2 (.branch 1 (.data 34552614390353173) (.data 10820102605982848)) (.data 19142269595320352)) (.branch 2 (.branch 1 (.data 11514097846278272) (.data 119506743839515)) (.data 83740588461344))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 15201692929691153) (.data 23271953876260481)) (.data 110998330022656)) (.branch 2 (.branch 1 (.data 23701897309324964) (.data 32739064199255821)) (.data 16890161844142125))) (.branch 3 (.branch 2 (.branch 1 (.data 9525163884544) (.data 2253873490494765)) (.data 163483757546118)) (.branch 2 (.branch 1 (.data 7588741218844672) (.data 3963132754067456)) (.data 31239547915136)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 7503665248541749) (.data 7319829080558592)) (.data 93870805225144)) (.branch 2 (.branch 1 (.data 28785225152596015) (.data 241908128104467)) (.data 5705990217408258))) (.branch 3 (.branch 2 (.branch 1 (.data 14896197066358784) (.data 27642650062492344)) (.data 28148048289521174)) (.branch 1 (.data 4003742863612191) (.data 237507432890429))))))
def t6p75 : Blob := (.branch 47 t6p73 t6p74)
def t6p76 : Blob := (.branch 95 t6p72 t6p75)
def t6p77 : Blob := (.branch 189 t6p69 t6p76)
def t6p78 : Blob := (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 9253499047959040) (.data 33403168083679872)) (.data 27140898303250597)) (.branch 2 (.branch 1 (.data 30399299127203894) (.data 10340150945502128)) (.data 8445351852539949))) (.branch 3 (.branch 2 (.branch 1 (.data 149993694875199) (.data 22075272936215061)) (.data 13137377245530779)) (.branch 2 (.branch 1 (.data 26710211031949056) (.data 12384899061514246)) (.data 3584415461084035)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 13757573027218733) (.data 76360024526226)) (.data 202737615443616)) (.branch 2 (.branch 1 (.data 936850228891) (.data 16444304314603318)) (.data 14874949345493038))) (.branch 3 (.branch 2 (.branch 1 (.data 13014747913995187) (.data 7438829132712576)) (.data 62778732400063)) (.branch 2 (.branch 1 (.data 10401832369292852) (.data 6368822684914747)) (.data 58244052501385))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 10230959991881728) (.data 28389768993701901)) (.data 12016665716539811)) (.branch 2 (.branch 1 (.data 8445356610437120) (.data 30614801785539901)) (.data 28808584731040397))) (.branch 3 (.branch 2 (.branch 1 (.data 20829835492333454) (.data 30484991813206056)) (.data 11536151966269709)) (.branch 2 (.branch 1 (.data 7553274761579309) (.data 171523822474175)) (.data 727258222772276)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 29330577675214624) (.data 145144762652831)) (.data 11357615840772113)) (.branch 2 (.branch 1 (.data 33387297643151400) (.data 19977784826855439)) (.data 29999867942141985))) (.branch 3 (.branch 2 (.branch 1 (.data 1747709239232303) (.data 2982990957254789)) (.data 116519338264359)) (.branch 2 (.branch 1 (.data 25452537763585563) (.data 15340388915531281)) (.data 7566808217649837))))))
def t6p79 : Blob := (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 243439652913184) (.data 35465849768889020)) (.data 238319145538605)) (.branch 2 (.branch 1 (.data 29982242239418919) (.data 41272879158934)) (.data 27766451931077888))) (.branch 3 (.branch 2 (.branch 1 (.data 8116423104874368) (.data 2816272970764928)) (.data 11505296384399638)) (.branch 2 (.branch 1 (.data 16889288948532914) (.data 8704182140273852)) (.data 7578555781218365)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 35663759257212550) (.data 7319213756796433)) (.data 30458096520267453)) (.branch 2 (.branch 1 (.data 193960738571965) (.data 18168652333531136)) (.data 31582387143973133))) (.branch 3 (.branch 2 (.branch 1 (.data 23701072648622911) (.data 34903256575148544)) (.data 9632183683645489)) (.branch 2 (.branch 1 (.data 26645156346512688) (.data 1228607152196278)) (.data 216706905538568))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 15200201183399552) (.data 105972502627981)) (.data 22760277336539180)) (.branch 2 (.branch 1 (.data 207199422906404) (.data 1868076602273)) (.data 3518449557672763))) (.branch 3 (.branch 2 (.branch 1 (.data 18749215943721744) (.data 5336042970284672)) (.data 140737503526912)) (.branch 2 (.branch 1 (.data 16563190800849408) (.data 6219432083112851)) (.data 21436559859391360)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 7331546315849775) (.data 7320382061727360)) (.data 33486730453801869)) (.branch 2 (.branch 1 (.data 237958100647936) (.data 58317171769909)) (.data 268842998579739))) (.branch 3 (.branch 2 (.branch 1 (.data 33984198619054727) (.data 128487819)) (.data 31015029707152034)) (.branch 1 (.data 8444255207459968) (.data 31525953369594254))))))
def t6p80 : Blob := (.branch 48 t6p78 t6p79)
def t6p81 : Blob := (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 217197693994635) (.data 10160286399470733)) (.data 4623826499403827)) (.branch 2 (.branch 1 (.data 13511289125310467) (.data 33989100464214784)) (.data 5101750867006137))) (.branch 3 (.branch 2 (.branch 1 (.data 3379876528652288) (.data 93301747990585)) (.data 67352110960662)) (.branch 2 (.branch 1 (.data 27585509853266858) (.data 23855005396143520)) (.data 34569813858713600)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 5656209156538389) (.data 23701832657144204)) (.data 20948348477380123)) (.branch 2 (.branch 1 (.data 15425442468003868) (.data 7411155125616640)) (.data 19897703282728375))) (.branch 3 (.branch 2 (.branch 1 (.data 18137543844005138) (.data 62706644598786)) (.data 52776623771648)) (.branch 2 (.branch 1 (.data 29273681099080204) (.data 18155730679584943)) (.data 7320459909745664))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 216535096841144) (.data 34002368225869843)) (.data 1312917820064)) (.branch 2 (.branch 1 (.data 27854553798859940) (.data 12002619780961724)) (.data 765974289691))) (.branch 3 (.branch 2 (.branch 1 (.data 5630874056512699) (.data 26020114597937937)) (.data 32230466214546688)) (.branch 2 (.branch 1 (.data 12664050911545915) (.data 1512633801897)) (.data 31045817062590123)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 97856535316120) (.data 17703855251724416)) (.data 288136202029)) (.branch 2 (.branch 1 (.data 24387935657312293) (.data 35668157299427344)) (.data 19744756544309888))) (.branch 3 (.branch 2 (.branch 1 (.data 101155115892764) (.data 31234942159765545)) (.data 7925279922061312)) (.branch 1 (.data 113366683) (.data 11823744319143990))))))
def t6p82 : Blob := (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 9232599138435111) (.data 94464852885645)) (.data 6755401414918159)) (.branch 2 (.branch 1 (.data 149533648838016) (.data 13150330894157188)) (.data 43991471017367))) (.branch 3 (.branch 2 (.branch 1 (.data 25332794658291762) (.data 1690815739399577)) (.data 62583070360359)) (.branch 2 (.branch 1 (.data 1549715851654) (.data 252337975778570)) (.data 159566682593571)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 22672732387053494) (.data 50414330319759)) (.data 61575363563573)) (.branch 2 (.branch 1 (.data 3940649708503042) (.data 29952324094918669)) (.data 5630059314413579))) (.branch 3 (.branch 2 (.branch 1 (.data 3379280862068746) (.data 27584564388118528)) (.data 15200549370593312)) (.branch 2 (.branch 1 (.data 14074058148937753) (.data 7520663875112251)) (.data 18715749556371497))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 29837698835416704) (.data 207302515113991)) (.data 28714845747232768)) (.branch 2 (.branch 1 (.data 17453386778172558) (.data 24818178962932665)) (.data 23177745769168918))) (.branch 3 (.branch 2 (.branch 1 (.data 4059408336605184) (.data 481036730378)) (.data 8580593038347416)) (.branch 2 (.branch 1 (.data 185557404483584) (.data 6192449487636531)) (.data 9007439832358063)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 24829010785606272) (.data 14755763922996653)) (.data 5629671333715072)) (.branch 2 (.branch 1 (.data 12446475693018125) (.data 15297337773981724)) (.data 4112185666047292))) (.branch 3 (.branch 2 (.branch 1 (.data 23541252624653) (.data 553300443136)) (.data 16985270243036566)) (.branch 1 (.data 11533121061276982) (.data 12604808412708920))))))
def t6p83 : Blob := (.branch 47 t6p81 t6p82)
def t6p84 : Blob := (.branch 95 t6p80 t6p83)
def t6p85 : Blob := (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 212556590088192) (.data 30096794472914048)) (.data 31221732991981861)) (.branch 2 (.branch 1 (.data 6363989735621920) (.data 11822780366700603)) (.data 141671220333618))) (.branch 3 (.branch 2 (.branch 1 (.data 2504275467916438) (.data 6250277045665819)) (.data 3946353474981383)) (.branch 2 (.branch 1 (.data 23806634449354810) (.data 206158649391)) (.data 3436454874039484)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 109951165221936) (.data 26671103468378496)) (.data 21964777895886848)) (.branch 2 (.branch 1 (.data 27801160166300160) (.data 220349114276736)) (.data 215997126754306))) (.branch 3 (.branch 2 (.branch 1 (.data 31525454284570645) (.data 13256605750)) (.data 14695144732150542)) (.branch 2 (.branch 1 (.data 12072981350667392) (.data 7318665075443996)) (.data 24770250533526400))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 7509027514744832) (.data 30399297533599029)) (.data 19914361959088896)) (.branch 2 (.branch 1 (.data 6193037137286708) (.data 450812517505)) (.data 1715835945096704))) (.branch 3 (.branch 2 (.branch 1 (.data 23138122783005712) (.data 43993356374926)) (.data 1126083852239872)) (.branch 2 (.branch 1 (.data 27835889254613046) (.data 193526153350957)) (.data 116239051522086)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 25332755477305371) (.data 274945410701)) (.data 94051731609511)) (.branch 2 (.branch 1 (.data 1864771853304480) (.data 12385654889957008)) (.data 115142973374492))) (.branch 3 (.branch 2 (.branch 1 (.data 29273510321494535) (.data 24977853194813440)) (.data 18119951747678651)) (.branch 2 (.branch 1 (.data 31582482619434528) (.data 5629515105566779)) (.data 7318455695673472))))))
def t6p86 : Blob := (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 7573436092334208) (.data 7319655150567437)) (.data 321855051264)) (.branch 2 (.branch 1 (.data 123866857263000) (.data 12970190092733824)) (.data 22624489500134446))) (.branch 3 (.branch 2 (.branch 1 (.data 6756063838131758) (.data 20918655412098715)) (.data 7375670565076995)) (.branch 2 (.branch 1 (.data 18097967874278784) (.data 28336613671244288)) (.data 33891904251157120)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 259943790314765) (.data 20267313673422610)) (.data 1995280744484)) (.branch 2 (.branch 1 (.data 11259013405130773) (.data 17571443888048567)) (.data 23846209630914216))) (.branch 3 (.branch 2 (.branch 1 (.data 2252383929243030) (.data 23223163047772204)) (.data 21445188428399876)) (.branch 2 (.branch 1 (.data 5686674139108502) (.data 30994140596536960)) (.data 25403632100903700))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 2520129238533787) (.data 1126655821299744)) (.data 7547047824213689)) (.branch 2 (.branch 1 (.data 27175647298903299) (.data 800446371369140)) (.data 154726465278720))) (.branch 3 (.branch 2 (.branch 1 (.data 22518444813453968) (.data 9008269553631246)) (.data 8444262992415488)) (.branch 2 (.branch 1 (.data 1884028928) (.data 59043183975740)) (.data 250700748440858)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 13744738304) (.data 27080912909697037)) (.data 565118219983744)) (.branch 2 (.branch 1 (.data 66898411339776) (.data 71303809925167)) (.data 14149446654756493))) (.branch 3 (.branch 2 (.branch 1 (.data 59046405197590) (.data 32818233076417191)) (.data 115935663644054)) (.branch 1 (.data 35681935461094833) (.data 2873510825298466))))))
def t6p87 : Blob := (.branch 48 t6p85 t6p86)
def t6p88 : Blob := (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 33452382250210835) (.data 7362577982310025)) (.data 9007202302476342)) (.branch 2 (.branch 1 (.data 17451465297844145) (.data 32088228186311961)) (.data 3536040256133248))) (.branch 3 (.branch 2 (.branch 1 (.data 4505283281978383) (.data 13722299774063104)) (.data 27277142201402112)) (.branch 2 (.branch 1 (.data 7881644922897932) (.data 207742589916863)) (.data 32897402399016576)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 3568090267353088) (.data 21090014396340621)) (.data 23654137351329421)) (.branch 2 (.branch 1 (.data 33215876908318720) (.data 10230798998077499)) (.data 2469128175080621))) (.branch 3 (.branch 2 (.branch 1 (.data 25334677713849216) (.data 30962247465950856)) (.data 10133765702342171)) (.branch 2 (.branch 1 (.data 14073751912054829) (.data 200008037041536)) (.data 23764096499697664))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 17453241214177069) (.data 40650815147520)) (.data 24470801399103626)) (.branch 2 (.branch 1 (.data 18654257743928341) (.data 33218491737823382)) (.data 35131844725230998))) (.branch 3 (.branch 2 (.branch 1 (.data 7511863506173964) (.data 163071402661377)) (.data 11821962981457927)) (.branch 2 (.branch 1 (.data 15201680010904064) (.data 97513032745346)) (.data 23081773825285120)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 17452380879067008) (.data 11263397218336790)) (.data 19189676934845878)) (.branch 2 (.branch 1 (.data 24208026781089799) (.data 29837495629987854)) (.data 140742377197447))) (.branch 3 (.branch 2 (.branch 1 (.data 11260408445567744) (.data 15764419837648561)) (.data 12421573757632514)) (.branch 1 (.data 446677043389) (.data 185165972324396))))))
def t6p89 : Blob := (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 5783444315883692) (.data 16327141912854543)) (.data 2252737505386368)) (.branch 2 (.branch 1 (.data 27232705703837734) (.data 13511386487324676)) (.data 651886388793661))) (.branch 3 (.branch 2 (.branch 1 (.data 11259720622938427) (.data 1374490198024)) (.data 120611271607053)) (.branch 2 (.branch 1 (.data 27022766392448679) (.data 14676281302352800)) (.data 6196847665058944)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 53339523911046) (.data 7913401812517127)) (.data 15200748254003200)) (.branch 2 (.branch 1 (.data 11445679029665819) (.data 28711080086214400)) (.data 26698135833237661))) (.branch 3 (.branch 2 (.branch 1 (.data 15421001001175323) (.data 27078784466124852)) (.data 5736153037406220)) (.branch 2 (.branch 1 (.data 23082013290896024) (.data 767459069952)) (.data 7446339960964021))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 32088607298798344) (.data 1871800437685)) (.data 29274325291588736)) (.branch 2 (.branch 1 (.data 25926485257145105) (.data 118760140706189)) (.data 15199665117253507))) (.branch 3 (.branch 2 (.branch 1 (.data 928564432904) (.data 7320204867469339)) (.data 71468256301216)) (.branch 2 (.branch 1 (.data 29836351290064950) (.data 185658283458586)) (.data 9719690888740864)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 26458785344129565) (.data 23758247349452859)) (.data 11884456489205760)) (.branch 2 (.branch 1 (.data 15265619497418753) (.data 193595425243136)) (.data 140752365766285))) (.branch 3 (.branch 2 (.branch 1 (.data 32095016178573) (.data 29475791266496512)) (.data 6259260724780544)) (.branch 1 (.data 962072674308) (.data 28149054893375499))))))
def t6p90 : Blob := (.branch 47 t6p88 t6p89)
def t6p91 : Blob := (.branch 95 t6p87 t6p90)
def t6p92 : Blob := (.branch 189 t6p84 t6p91)
def t6p93 : Blob := (.branch 378 t6p77 t6p92)
def t6p94 : Blob := (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 35467950385266740) (.data 22224504059284129)) (.data 23762648308915590)) (.branch 2 (.branch 1 (.data 13541898843246848) (.data 35542641080802432)) (.data 32651101671003522))) (.branch 3 (.branch 2 (.branch 1 (.data 123148792184881) (.data 26542932343390247)) (.data 50169023235633)) (.branch 2 (.branch 1 (.data 8057229844529213) (.data 24828555814767360)) (.data 35466989795442688)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 22526801746067456) (.data 23903842350142905)) (.data 7377553184522381)) (.branch 2 (.branch 1 (.data 80716775817216) (.data 248117329657869)) (.data 6977160707316531))) (.branch 3 (.branch 2 (.branch 1 (.data 114349232803876) (.data 103079222704)) (.data 228698687324214)) (.branch 2 (.branch 1 (.data 10819196564804750) (.data 23094149304156928)) (.data 32208450453749800))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 454462018307) (.data 30963106544879238)) (.data 33777004480826806)) (.branch 2 (.branch 1 (.data 11822397370569476) (.data 24259873733349439)) (.data 54906861981079))) (.branch 3 (.branch 2 (.branch 1 (.data 27023531036380808) (.data 1614907704973)) (.data 141355976556544)) (.branch 2 (.branch 1 (.data 1311718229675520) (.data 9729658696239518)) (.data 4504946904926629)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 15200887370732438) (.data 7355220986380316)) (.data 75247873230604)) (.branch 2 (.branch 1 (.data 19705279889934267) (.data 31239300372352)) (.data 30400982722891136))) (.branch 3 (.branch 2 (.branch 1 (.data 251856888988160) (.data 1689779479780608)) (.data 119063254982016)) (.branch 2 (.branch 1 (.data 27585028878156195) (.data 384190332974)) (.data 6193666414775040))))))
def t6p95 : Blob := (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 92359029522442) (.data 6192827470318522)) (.data 12482426264329856)) (.branch 2 (.branch 1 (.data 15381900579308832) (.data 163277588684214)) (.data 119173800394812))) (.branch 3 (.branch 2 (.branch 1 (.data 16528962675019392) (.data 2816848664117251)) (.data 12495880930476036)) (.branch 2 (.branch 1 (.data 25583440959475082) (.data 9812354560688128)) (.data 22518005711772723)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 31601584787949630) (.data 1649366010247)) (.data 35558207950831649)) (.branch 2 (.branch 1 (.data 1787780143913) (.data 25966100961296384)) (.data 24770313346793856))) (.branch 3 (.branch 2 (.branch 1 (.data 392184594585) (.data 58804088111770)) (.data 28798415830471680)) (.branch 2 (.branch 1 (.data 23080959411175461) (.data 26489434258542336)) (.data 1691029406109056))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 76806426198016) (.data 9737274975689217)) (.data 128474092145666)) (.branch 2 (.branch 1 (.data 1900585409200147) (.data 5344970093811460)) (.data 57837468255662))) (.branch 3 (.branch 2 (.branch 1 (.data 11259015443218441) (.data 30430083833397253)) (.data 18292105558558848)) (.branch 2 (.branch 1 (.data 12386926279525888) (.data 25438301137666048)) (.data 24814613833849530)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 18150993501887885) (.data 7415106778431528)) (.data 11524023246980021)) (.branch 2 (.branch 1 (.data 26460441888687360) (.data 27585486973554048)) (.data 564186904004244))) (.branch 3 (.branch 2 (.branch 1 (.data 1126702029738780) (.data 16493261229131573)) (.data 48379617860352)) (.branch 1 (.data 26713852418719788) (.data 132481024))))))
def t6p96 : Blob := (.branch 48 t6p94 t6p95)
def t6p97 : Blob := (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 12570726232231315) (.data 19482070288313)) (.data 4579606858301477)) (.branch 2 (.branch 1 (.data 17154005723873342) (.data 15398705257922573)) (.data 309319503104))) (.branch 3 (.branch 2 (.branch 1 (.data 25897009555099050) (.data 18068137140489625)) (.data 12654215466145933)) (.branch 2 (.branch 1 (.data 12588725775106055) (.data 15333205046205488)) (.data 101161789441727)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 29838379884415647) (.data 15221643123920039)) (.data 19141550936589568)) (.branch 2 (.branch 1 (.data 29274746306693549) (.data 33777254494379520)) (.data 57182220422528))) (.branch 3 (.branch 2 (.branch 1 (.data 30104628369365915) (.data 24789039450163456)) (.data 2424084431209391)) (.branch 2 (.branch 1 (.data 28768244240224420) (.data 28147978730834564)) (.data 33997930446718089))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 25394326228539575) (.data 18579513166581805)) (.data 243919800012806)) (.branch 2 (.branch 1 (.data 20266201350127666) (.data 6918127212977664)) (.data 29458122903273519))) (.branch 3 (.branch 2 (.branch 1 (.data 24889411716208653) (.data 19902397474146176)) (.data 33216193219608596)) (.branch 2 (.branch 1 (.data 12659113987) (.data 22633446857769354)) (.data 145650977363634)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 1215476678656) (.data 25332751420891071)) (.data 11822824389870080)) (.branch 2 (.branch 1 (.data 16488284486321920) (.data 199461903915547)) (.data 34995268464433792))) (.branch 3 (.branch 2 (.branch 1 (.data 33214427088027680) (.data 34434141999432092)) (.data 33214493929196929)) (.branch 1 (.data 15257584217620517) (.data 18015443054792704))))))
def t6p98 : Blob := (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 8533241147429248) (.data 31526606254627604)) (.data 18014879667454592)) (.branch 2 (.branch 1 (.data 62030684725134) (.data 12385359718142871)) (.data 927834786054))) (.branch 3 (.branch 2 (.branch 1 (.data 15204047325759360) (.data 6390546329239552)) (.data 4411257372672)) (.branch 2 (.branch 1 (.data 8141885304471989) (.data 14227804810)) (.data 57770061601082)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 33253634062534023) (.data 35032342995148330)) (.data 9011597301698304)) (.branch 2 (.branch 1 (.data 824633728781) (.data 1244652800311552)) (.data 20342833693514397))) (.branch 3 (.branch 2 (.branch 1 (.data 10794634183707904) (.data 1546308737408)) (.data 181497114705920)) (.branch 2 (.branch 1 (.data 21532841097568039) (.data 25332753815832320)) (.data 12385663775366528))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 25332759271211931) (.data 278466545314)) (.data 19761868767780742)) (.branch 2 (.branch 1 (.data 31784682136030612) (.data 24828245830534793)) (.data 758599376183))) (.branch 3 (.branch 2 (.branch 1 (.data 457414017071) (.data 19874772184268818)) (.data 15234842241269760)) (.branch 2 (.branch 1 (.data 6756745991871280) (.data 2251803034910738)) (.data 29273470324101376)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 31234931422137874) (.data 21990238220697609)) (.data 33448277645592200)) (.branch 2 (.branch 1 (.data 39966013527040) (.data 24832509091627050)) (.data 246290605654016))) (.branch 3 (.branch 2 (.branch 1 (.data 12386965167129353) (.data 15384885173276928)) (.data 8804792898230)) (.branch 1 (.data 33892583411288859) (.data 28829654218312449))))))
def t6p99 : Blob := (.branch 47 t6p97 t6p98)
def t6p100 : Blob := (.branch 95 t6p96 t6p99)
def t6p101 : Blob := (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 9009226603042740) (.data 277843409901568)) (.data 5905800456)) (.branch 2 (.branch 1 (.data 70368768049155) (.data 6856554511155514)) (.data 22051820315000845))) (.branch 3 (.branch 2 (.branch 1 (.data 28728039886585856) (.data 70821057927216)) (.data 140806228921761)) (.branch 2 (.branch 1 (.data 97073554790400) (.data 89687266631565)) (.data 33777753119528072)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 1556137115931) (.data 2287541189347981)) (.data 251459597766717)) (.branch 2 (.branch 1 (.data 25897844805124096) (.data 17051604281638968)) (.data 1150814620827))) (.branch 3 (.branch 2 (.branch 1 (.data 9242020954722304) (.data 62791912575367)) (.data 24325595360436001)) (.branch 2 (.branch 1 (.data 15837377297647488) (.data 146200785847437)) (.data 16549859759152800))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 8564233507952694) (.data 10698076434513944)) (.data 9009299293437971)) (.branch 2 (.branch 1 (.data 5797346906555290) (.data 19853264097247286)) (.data 13616351998384040))) (.branch 3 (.branch 2 (.branch 1 (.data 31525546894557184) (.data 20536344034624909)) (.data 15780198172169894)) (.branch 2 (.branch 1 (.data 27585791966320512) (.data 202313360743552)) (.data 70372242232576)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 7368524813817613) (.data 16985260843599237)) (.data 128474629377444)) (.branch 2 (.branch 1 (.data 3998624573032448) (.data 28270784202251648)) (.data 32229138633527839))) (.branch 3 (.branch 2 (.branch 1 (.data 14240875455335190) (.data 120782265633184)) (.data 580545652197675)) (.branch 2 (.branch 1 (.data 71473174642746) (.data 19141926601184172)) (.data 28711379364790400))))))
def t6p102 : Blob := (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 265061490753595) (.data 30487258512411426)) (.data 34511470993604608)) (.branch 2 (.branch 1 (.data 33333828789912845) (.data 19705418970303236)) (.data 13239533601))) (.branch 3 (.branch 2 (.branch 1 (.data 6216468060948021) (.data 8445220559523200)) (.data 217084919284911)) (.branch 2 (.branch 1 (.data 120309114683442) (.data 26460026053451018)) (.data 237498002152205)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 202699953936562) (.data 32189302450868252)) (.data 7423908708867597)) (.branch 2 (.branch 1 (.data 19223863808671795) (.data 22183748580426148)) (.data 7368171015115008))) (.branch 3 (.branch 2 (.branch 1 (.data 21106983833537024) (.data 26049629609951259)) (.data 7376047578994816)) (.branch 2 (.branch 1 (.data 15201676019423744) (.data 232448)) (.data 20266653859174290))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 18093975683252247) (.data 1839315986857984)) (.data 9258987417749152)) (.branch 2 (.branch 1 (.data 89197882900503) (.data 21993756234636)) (.data 15377155028419882))) (.branch 3 (.branch 2 (.branch 1 (.data 30963484470762939) (.data 3410179652060800)) (.data 2130423349277)) (.branch 2 (.branch 1 (.data 35974646071308) (.data 14856601196300455)) (.data 9570298576162742)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 79233677000757) (.data 11258999146417566)) (.data 5068041035453965)) (.branch 2 (.branch 1 (.data 172451571056640) (.data 18578895538716683)) (.data 2459278677903926))) (.branch 3 (.branch 2 (.branch 1 (.data 6773004636527250) (.data 618743726104)) (.data 10696816116896700)) (.branch 1 (.data 10105038838804) (.data 136339509237760))))))
def t6p103 : Blob := (.branch 48 t6p101 t6p102)
def t6p104 : Blob := (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 19140298491842574) (.data 12384899031897097)) (.data 14284866917342644)) (.branch 2 (.branch 1 (.data 23644358507827456) (.data 1125899963467447)) (.data 565686452278))) (.branch 3 (.branch 2 (.branch 1 (.data 19703503115550745) (.data 24770313401581578)) (.data 1244659246649984)) (.branch 2 (.branch 1 (.data 12460464475365136) (.data 15199764785020954)) (.data 14247315836015616)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 833120689915533) (.data 97314038027922)) (.data 35734128171302960)) (.branch 2 (.branch 1 (.data 2371131805794304) (.data 30436111051131520)) (.data 10331492364327425))) (.branch 3 (.branch 2 (.branch 1 (.data 13545023445672) (.data 12526083140443392)) (.data 255550330619446)) (.branch 2 (.branch 1 (.data 7376941338329138) (.data 19703664740401933)) (.data 25897007891731225))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 15201058401851054) (.data 25350344137673523)) (.data 168087872291712)) (.branch 2 (.branch 1 (.data 120602704742715) (.data 11879890815180160)) (.data 15200244938284982))) (.branch 3 (.branch 2 (.branch 1 (.data 7355357083731721) (.data 18015601140287163)) (.data 9008885357462272)) (.branch 2 (.branch 1 (.data 15322123661) (.data 33342112744296077)) (.data 1821250823609600)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 34918059446239244) (.data 5629509197889595)) (.data 7456788286800775)) (.branch 2 (.branch 1 (.data 198603090591785) (.data 25990128887404940)) (.data 19703252184467200))) (.branch 3 (.branch 2 (.branch 1 (.data 725959278627) (.data 10946840946016256)) (.data 8446184992243715)) (.branch 1 (.data 1756935228800) (.data 202596851646464))))))
def t6p105 : Blob := (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 23305935759936544) (.data 1126621543137307)) (.data 1127153777410063)) (.branch 2 (.branch 1 (.data 12627719286620160) (.data 145653993476642)) (.data 20473467540047872))) (.branch 3 (.branch 2 (.branch 1 (.data 11387543168) (.data 273586034053146)) (.data 2436517809979410)) (.branch 2 (.branch 1 (.data 20947911953186844) (.data 1786823835689)) (.data 272678883838225)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 796179599396) (.data 34481440609538054)) (.data 244065811562532)) (.branch 2 (.branch 1 (.data 1126351235109891) (.data 17632498608193536)) (.data 20266796228138429))) (.branch 3 (.branch 2 (.branch 1 (.data 5066689759395840) (.data 4780749943210404)) (.data 184734172844167)) (.branch 2 (.branch 1 (.data 15243635113875367) (.data 7397523694699944)) (.data 33901379552591925))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 2107853979648) (.data 10133545888956434)) (.data 12121574314)) (.branch 2 (.branch 1 (.data 33214054323455616) (.data 5164248634900532)) (.data 7318356711443975))) (.branch 3 (.branch 2 (.branch 1 (.data 755940171579) (.data 13585981513388448)) (.data 18116309506934157)) (.branch 2 (.branch 1 (.data 10890904802705463) (.data 6250386032464569)) (.data 10195436709170605)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 1807597168623662) (.data 154378420408369)) (.data 15258369636487808)) (.branch 2 (.branch 1 (.data 20844070341659446) (.data 158336117741952)) (.data 3408486965249715))) (.branch 3 (.branch 2 (.branch 1 (.data 21066883363867904) (.data 11467064195678368)) (.data 31021322872030862)) (.branch 1 (.data 171973711760256) (.data 17452173716294435))))))
def t6p106 : Blob := (.branch 47 t6p104 t6p105)
def t6p107 : Blob := (.branch 95 t6p103 t6p106)
def t6p108 : Blob := (.branch 189 t6p100 t6p107)
def t6p109 : Blob := (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 199114683848503) (.data 29837343963742208)) (.data 25042476928600451)) (.branch 2 (.branch 1 (.data 61572651160240) (.data 15986912294601472)) (.data 5066552287092352))) (.branch 3 (.branch 2 (.branch 1 (.data 20848080625178416) (.data 13709647305949829)) (.data 978514968599)) (.branch 2 (.branch 1 (.data 142467362935577) (.data 14018859450404)) (.data 16325892247575684)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 118747260813369) (.data 5187335947863456)) (.data 567454667374646)) (.branch 2 (.branch 1 (.data 146200687099941) (.data 241892558831616)) (.data 30634391483175054))) (.branch 3 (.branch 2 (.branch 1 (.data 211591564185217) (.data 25333682596216857)) (.data 17685553932557837)) (.branch 2 (.branch 1 (.data 19356184202971151) (.data 24344294521477505)) (.data 17044361671872000))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 12386307724544655) (.data 10929701293916160)) (.data 32824694088434048)) (.branch 2 (.branch 1 (.data 7318352951689267) (.data 19172263572013115)) (.data 15305205644836864))) (.branch 3 (.branch 2 (.branch 1 (.data 140738294334506) (.data 1992867545088)) (.data 34436709614026763)) (.branch 2 (.branch 1 (.data 12385833935962880) (.data 199921623895690)) (.data 5783437336183333)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 14167806499100544) (.data 24206864399369147)) (.data 30399306074687151)) (.branch 2 (.branch 1 (.data 57174704000795) (.data 26098011513849487)) (.data 274129274754176))) (.branch 3 (.branch 2 (.branch 1 (.data 58695384734390) (.data 57182926692103)) (.data 2814856460146432)) (.branch 2 (.branch 1 (.data 11945101699843200) (.data 18015016985300402)) (.data 34926433560166428))))))
def t6p110 : Blob := (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 18015669879033500) (.data 29274497184206608)) (.data 28831227241664950)) (.branch 2 (.branch 1 (.data 57177584764593) (.data 18634909671671040)) (.data 7320445338703360))) (.branch 3 (.branch 2 (.branch 1 (.data 185164686692382) (.data 26503555989769630)) (.data 28147944444805181)) (.branch 2 (.branch 1 (.data 28232202748415872) (.data 1939226844416)) (.data 155758868255015)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 26113061052170272) (.data 698028654615)) (.data 181435332739106)) (.branch 2 (.branch 1 (.data 15319331040658445) (.data 7032492303324288)) (.data 28288619290558491))) (.branch 3 (.branch 2 (.branch 1 (.data 9126882035376000) (.data 101160707424256)) (.data 12534441240953271)) (.branch 2 (.branch 1 (.data 98547254951936) (.data 3940654265062701)) (.data 24941321764558883))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 40342923548316) (.data 30457716556370981)) (.data 11355756102156562)) (.branch 2 (.branch 1 (.data 18579139001058874) (.data 15350866064542394)) (.data 31007877197993728))) (.branch 3 (.branch 2 (.branch 1 (.data 18697367056908928) (.data 927788438173)) (.data 23890916404156288)) (.branch 2 (.branch 1 (.data 15296411183517056) (.data 15375879880311303)) (.data 22518796321474176)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 33777589162085773) (.data 215511796157837)) (.data 7881299361235872)) (.branch 2 (.branch 1 (.data 15341834285220096) (.data 18771687254464550)) (.data 9005871138097))) (.branch 3 (.branch 2 (.branch 1 (.data 25992495200687405) (.data 2171422855214)) (.data 18049592640487808)) (.branch 1 (.data 15204439324172203) (.data 9104884039157376))))))
def t6p111 : Blob := (.branch 48 t6p109 t6p110)
def t6p112 : Blob := (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 12384899000650938) (.data 24897352320188416)) (.data 20956691682335493)) (.branch 2 (.branch 1 (.data 3531607556) (.data 215607385899830)) (.data 220933123999360))) (.branch 3 (.branch 2 (.branch 1 (.data 15978721561724064) (.data 17046831569652398)) (.data 20425940595429248)) (.branch 2 (.branch 1 (.data 1901329223067) (.data 4504699172914701)) (.data 27646130414410240)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 58998699737088) (.data 15200481257966119)) (.data 8590295066)) (.branch 2 (.branch 1 (.data 34446375661862912) (.data 15357983074551424)) (.data 28856900909731206))) (.branch 3 (.branch 2 (.branch 1 (.data 140749874929312) (.data 35467909243341483)) (.data 96764625829940)) (.branch 2 (.branch 1 (.data 5776215617404928) (.data 15763356222757677)) (.data 260458359559069))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 8624952014454832) (.data 7525245852663819)) (.data 15882285868515328)) (.branch 2 (.branch 1 (.data 23643898044063378) (.data 10866399385642)) (.data 13757318797))) (.branch 3 (.branch 2 (.branch 1 (.data 57494086878259) (.data 31643960810375079)) (.data 34391196956)) (.branch 2 (.branch 1 (.data 238473496447751) (.data 12384899003072527)) (.data 31526065243637376)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 21981749739274295) (.data 8699351367417910)) (.data 13652364498242722)) (.branch 2 (.branch 1 (.data 9571874500100155) (.data 11276601992856850)) (.data 26007721130071040))) (.branch 3 (.branch 2 (.branch 1 (.data 562952694469408) (.data 26116028966649907)) (.data 7560242020646923)) (.branch 1 (.data 58102435676221) (.data 12055222923296773))))))
def t6p113 : Blob := (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 21392102525803182) (.data 681703156747648)) (.data 31692323184401920)) (.branch 2 (.branch 1 (.data 31565022754768539) (.data 7592131298541601)) (.data 110192864183821))) (.branch 3 (.branch 2 (.branch 1 (.data 147094040531341) (.data 31621967050178560)) (.data 13748293736027419)) (.branch 2 (.branch 1 (.data 11821965455933466) (.data 15252562740139816)) (.data 70854881230848)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 260381445344000) (.data 10288511840606644)) (.data 6999219634184064)) (.branch 2 (.branch 1 (.data 27149157506485767) (.data 5067998864820129)) (.data 32818226555526784))) (.branch 3 (.branch 2 (.branch 1 (.data 5669563102759936) (.data 18015463662243236)) (.data 4503599677709216)) (.branch 2 (.branch 1 (.data 13542344722957995) (.data 18234301418609427)) (.data 25333675617189888))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 199116064722459) (.data 7991266080181939)) (.data 18106757754850560)) (.branch 2 (.branch 1 (.data 20478000905420827) (.data 106068645256987)) (.data 12534436583774997))) (.branch 3 (.branch 2 (.branch 1 (.data 8080694462) (.data 198981338715323)) (.data 30667819433939205)) (.branch 2 (.branch 1 (.data 92370006068608) (.data 101341363979520)) (.data 5679183738965538)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 9831674871288763) (.data 10776912883242509)) (.data 9051503990554651)) (.branch 2 (.branch 1 (.data 202863425769088) (.data 30625041018900480)) (.data 589343937183785))) (.branch 3 (.branch 2 (.branch 1 (.data 168753560078882) (.data 11821949021847605)) (.data 21406598085836808)) (.branch 1 (.data 7883464890712064) (.data 1688857154165507))))))
def t6p114 : Blob := (.branch 47 t6p112 t6p113)
def t6p115 : Blob := (.branch 95 t6p111 t6p114)
def t6p116 : Blob := (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 28712175278101133) (.data 58114934492598)) (.data 30619203031828271)) (.branch 2 (.branch 1 (.data 26515833822207136) (.data 16435502284539662)) (.data 11927502205830155))) (.branch 3 (.branch 2 (.branch 1 (.data 6245996517170560) (.data 233105082569245)) (.data 797522583481)) (.branch 2 (.branch 1 (.data 1171790432512) (.data 19704210449530895)) (.data 11291814328025140)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 17561406988602130) (.data 12386629155749915)) (.data 29273743140573083)) (.branch 2 (.branch 1 (.data 7406310325256205) (.data 273297473126452)) (.data 7574746862452749))) (.branch 3 (.branch 2 (.branch 1 (.data 2039056699136) (.data 5190504077056)) (.data 13510811287510543)) (.branch 2 (.branch 1 (.data 15315200582357280) (.data 6813639198624000)) (.data 2251812967546925))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 18015994945687941) (.data 9600948957617554)) (.data 32204317740556173)) (.branch 2 (.branch 1 (.data 233099957046675) (.data 7327901530540160)) (.data 8444249301847560))) (.branch 3 (.branch 2 (.branch 1 (.data 12024275536795148) (.data 142043204993056)) (.data 2145467157276)) (.branch 2 (.branch 1 (.data 35127242606513180) (.data 118751116657435)) (.data 14075229808627075)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 84026562960768) (.data 25372330402924032)) (.data 14075302030546095)) (.branch 2 (.branch 1 (.data 96757040319420) (.data 4083351648918331)) (.data 16568545301823488))) (.branch 3 (.branch 2 (.branch 1 (.data 19967799565729792) (.data 2406080995231360)) (.data 13642743295330697)) (.branch 2 (.branch 1 (.data 35188667962925) (.data 1825515486842520)) (.data 30421287738490902))))))
def t6p117 : Blob := (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 269727704498201) (.data 11519621532258304)) (.data 263993172819972)) (.branch 2 (.branch 1 (.data 153931751626646) (.data 18134261391556663)) (.data 21955227288653952))) (.branch 3 (.branch 2 (.branch 1 (.data 20830179069435393) (.data 8501527059418518)) (.data 237502411575312)) (.branch 2 (.branch 1 (.data 3506768856749568) (.data 18823644014714387)) (.data 1193253315548985)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 18058378974597530) (.data 7248396335)) (.data 43994820811533)) (.branch 2 (.branch 1 (.data 34454299387887619) (.data 23768698611303680)) (.data 171729972756498))) (.branch 3 (.branch 2 (.branch 1 (.data 28214361778952832) (.data 22549477563205504)) (.data 103153855007232)) (.branch 2 (.branch 1 (.data 5629499534822144) (.data 12386461001569930)) (.data 33776997205302144))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 34339952260011776) (.data 2815574401515520)) (.data 31527169050017793)) (.branch 2 (.branch 1 (.data 35630511379369373) (.data 11476049594571416)) (.data 15905137413327264))) (.branch 3 (.branch 2 (.branch 1 (.data 34917779711332023) (.data 199252123011091)) (.data 1655511189178)) (.branch 2 (.branch 1 (.data 141359552502931) (.data 24347695351939130)) (.data 30400946753181568)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 24325605026171808) (.data 12583910579897216)) (.data 20829748276054272)) (.branch 2 (.branch 1 (.data 211759068316416) (.data 10398639654441356)) (.data 57188036902912))) (.branch 3 (.branch 2 (.branch 1 (.data 140743398572045) (.data 24206847997396647)) (.data 24769801451623318)) (.branch 1 (.data 26649389751814811) (.data 33452160260243467))))))
def t6p118 : Blob := (.branch 48 t6p116 t6p117)
def t6p119 : Blob := (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 18248422687721347) (.data 97764764205099)) (.data 8444260844536461)) (.branch 2 (.branch 1 (.data 19140307309051948) (.data 840472204544)) (.data 2873005092904214))) (.branch 3 (.branch 2 (.branch 1 (.data 15060290819) (.data 9021498654332544)) (.data 30988717344800789)) (.branch 2 (.branch 1 (.data 19826408989917209) (.data 176025065493760)) (.data 10753567363170304)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 7406499034825472) (.data 19770015784355211)) (.data 15200542095657984)) (.branch 2 (.branch 1 (.data 20534857117467136) (.data 6207583073665061)) (.data 7389096096370331))) (.branch 3 (.branch 2 (.branch 1 (.data 32828132360929282) (.data 15199661394657293)) (.data 17592232759347)) (.branch 2 (.branch 1 (.data 233105690532414) (.data 12637698954035242)) (.data 11316179041992704))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 26727388520398848) (.data 7320483219691650)) (.data 57178750718861)) (.branch 2 (.branch 1 (.data 15762609165565969) (.data 28851186834604561)) (.data 1617992617377))) (.branch 3 (.branch 2 (.branch 1 (.data 13146207699013129) (.data 33909454047026343)) (.data 2102174684984)) (.branch 2 (.branch 1 (.data 171523881847478) (.data 12385654904637056)) (.data 61581603897654)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 26459035194694956) (.data 14075607541877135)) (.data 44988239137024)) (.branch 2 (.branch 1 (.data 32709860604773685) (.data 12662460488105984)) (.data 25420717000658560))) (.branch 3 (.branch 2 (.branch 1 (.data 79170849734669) (.data 11320651784897166)) (.data 659842076721)) (.branch 1 (.data 184717982834592) (.data 15201061048946212))))))
def t6p120 : Blob := (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 1409959552) (.data 12132390784)) (.data 34904031107221650)) (.branch 2 (.branch 1 (.data 16384276742688128) (.data 14711929228492858)) (.data 12385843420217351))) (.branch 3 (.branch 2 (.branch 1 (.data 12384908159409427) (.data 27585009021914496)) (.data 9628938748238505)) (.branch 2 (.branch 1 (.data 44434121147904) (.data 246571933614208)) (.data 24769803912740877)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 25583898562350511) (.data 7584305681711149)) (.data 25378075646837558)) (.branch 2 (.branch 1 (.data 23139162173476637) (.data 450248933395)) (.data 24206851487402756))) (.branch 3 (.branch 2 (.branch 1 (.data 9601382290376832) (.data 14074779654946835)) (.data 30025638039932449)) (.branch 2 (.branch 1 (.data 120546605929600) (.data 33901242113673372)) (.data 3949823730602028))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 18199116463099554) (.data 158345608911634)) (.data 25333850905250573)) (.branch 2 (.branch 1 (.data 142455476128000) (.data 263891480166912)) (.data 2331730562848384))) (.branch 3 (.branch 2 (.branch 1 (.data 1065152332846) (.data 107408543061546)) (.data 33354784740214400)) (.branch 2 (.branch 1 (.data 730268833053) (.data 3571229873592205)) (.data 6403568888661641)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 17452307555913728) (.data 10781300215435520)) (.data 158344778812815)) (.branch 2 (.branch 1 (.data 1515391948813) (.data 7318352911861632)) (.data 25535308781060282))) (.branch 3 (.branch 2 (.branch 1 (.data 10781754655528749) (.data 2319591626231936)) (.data 7456475543291648)) (.branch 1 (.data 8796218855808) (.data 870659))))))
def t6p121 : Blob := (.branch 47 t6p119 t6p120)
def t6p122 : Blob := (.branch 95 t6p118 t6p121)
def t6p123 : Blob := (.branch 189 t6p115 t6p122)
def t6p124 : Blob := (.branch 378 t6p108 t6p123)
def t6p125 : Blob := (.branch 756 t6p93 t6p124)
def tab6 : Blob := (.branch 1513 t6p62 t6p125)
def hint6 (ws : List W) :=
  let h := bankHash ws
  tagTable.getD ((grab tab6 (0 + ((h*2691511210+916865011)%4294967291)%8065)) ^^^ (grab tab6 (8065 + ((h*2746800266+1619609469)%4294967291)%8065)) ^^^ (grab tab6 (16130 + ((h*1789543985+1058864136)%4294967291)%8065))) 0
def b6p0 : Cache := (.node [4, 16, 68, 186, 292, 448, 65031, 65097] 0 (.node [4, 12, 146, 448, 65145, 65319] 0 (.node [4, 12, 56, 146, 448, 65097, 65327] 0 (.node [4, 12, 56, 146, 448, 65097, 65145, 65319] 0 (.node [4, 12, 56, 146, 448, 466, 65097, 65319] 0 .leaf .leaf) .leaf) (.node [4, 12, 146, 292, 448, 466, 65031, 65145] 0 (.node [4, 12, 56, 146, 448, 65145, 65319] 0 .leaf .leaf) .leaf)) (.node [4, 16, 56, 64, 146, 65031, 65319, 65481] 0 (.node [4, 16, 56, 64, 146, 292, 65031, 65481] 0 (.node [4, 16, 20, 186, 448, 65097, 65319] 0 .leaf .leaf) .leaf) (.node [4, 16, 64, 186, 292, 65031, 65481] 0 (.node [4, 16, 56, 68, 146, 292, 65031, 65481] 0 .leaf .leaf) .leaf))) (.node [4, 16, 186, 292, 466, 65031, 65097, 65481] 0 (.node [4, 16, 186, 292, 448, 65031, 65097, 65481] 0 (.node [4, 16, 186, 190, 448, 65097, 65319] 0 (.node [4, 16, 80, 186, 292, 448, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [4, 16, 186, 292, 464, 65031, 65097, 65481] 0 (.node [4, 16, 186, 292, 452, 65031, 65097, 65481] 0 .leaf .leaf) .leaf)) (.node [4, 16, 186, 448, 65047, 65097, 65319] 0 (.node [4, 16, 186, 448, 65031, 65097, 65319, 65481] 0 (.node [4, 16, 186, 292, 484, 65031, 65097, 65481] 0 .leaf .leaf) .leaf) (.node [4, 16, 186, 448, 65097, 65101, 65319] 0 (.node [4, 16, 186, 448, 65087, 65097, 65319] 0 .leaf .leaf) .leaf))))
def b6p1 : Cache := (.node [4, 56, 60, 146, 448, 65097, 65447] 0 (.node [4, 20, 56, 146, 448, 65097, 65319, 65481] 0 (.node [4, 16, 186, 448, 65097, 65319] 0 (.node [4, 16, 186, 448, 65097, 65215, 65319] 0 (.node [4, 16, 186, 448, 65097, 65175, 65319] 0 .leaf .leaf) .leaf) (.node [4, 16, 186, 448, 65097, 65319, 65481] 0 (.node [4, 16, 186, 448, 65097, 65319, 65471] 0 .leaf .leaf) .leaf)) (.node [4, 20, 186, 448, 65097, 65319] 0 (.node [4, 20, 186, 292, 448, 65031, 65097, 65481] 0 (.node [4, 20, 56, 186, 448, 65097, 65319] 0 .leaf .leaf) .leaf) (.node [4, 56, 60, 146, 448, 65097, 65327] 0 (.node [4, 56, 60, 146, 448, 65039, 65097, 65327] 0 .leaf .leaf) .leaf))) (.node [4, 56, 80, 146, 292, 448, 65031, 65097] 0 (.node [4, 56, 60, 146, 466, 65097, 65319, 65481] 0 (.node [4, 56, 60, 146, 448, 65149, 65319, 65481] 0 (.node [4, 56, 60, 146, 448, 65145, 65319, 65481] 0 .leaf .leaf) .leaf) (.node [4, 56, 60, 420, 466, 65031, 65097] 0 (.node [4, 56, 60, 186, 448, 466, 65097, 65319] 0 .leaf .leaf) .leaf)) (.node [4, 56, 80, 146, 292, 65031, 65481] 0 (.node [4, 56, 80, 146, 292, 65031, 65145, 65481] 0 (.node [4, 56, 80, 146, 292, 65031, 65097, 65481] 0 .leaf .leaf) .leaf) (.node [4, 56, 80, 146, 448, 65031, 65097, 65319] 0 .leaf .leaf))))
def b6p2 : Cache := (.node [4, 16, 186, 448, 65097, 65103, 65319] 0 b6p0 b6p1)
def b6p3 : Cache := (.node [4, 56, 146, 186, 448, 65097, 65319, 65481] 0 (.node [4, 56, 120, 146, 210, 292, 65031, 65481] 0 (.node [4, 56, 84, 146, 292, 448, 65031, 65097] 0 (.node [4, 56, 80, 146, 448, 65097, 65319] 0 .leaf .leaf) .leaf) (.node [4, 56, 146, 150, 448, 65039, 65097, 65327] 0 (.node [4, 56, 120, 146, 292, 466, 65031, 65481] 0 .leaf .leaf) .leaf)) (.node [4, 56, 146, 186, 484, 65097, 65319, 65481] 0 (.node [4, 56, 146, 186, 466, 65097, 65319, 65481] 0 (.node [4, 56, 146, 186, 452, 65097, 65319, 65481] 0 .leaf .leaf) .leaf) (.node [4, 56, 146, 292, 464, 65031, 65113, 65481] 0 (.node [4, 56, 146, 210, 65097, 65319, 65481] 0 .leaf .leaf) .leaf)))
def b6p4 : Cache := (.node [4, 56, 146, 448, 452, 65039, 65097, 65327] 0 (.node [4, 56, 146, 300, 448, 65039, 65097, 65327] 0 (.node [4, 56, 146, 292, 470, 65031, 65145, 65481] 0 (.node [4, 56, 146, 292, 466, 65031, 65145, 65481] 0 .leaf .leaf) .leaf) (.node [4, 56, 146, 420, 466, 65031, 65097, 65447] 0 (.node [4, 56, 146, 316, 448, 65039, 65097, 65327] 0 .leaf .leaf) .leaf)) (.node [4, 56, 146, 448, 466, 65039, 65097, 65327] 0 (.node [4, 56, 146, 448, 466, 65039, 65097, 65319] 0 (.node [4, 56, 146, 448, 464, 65097, 65113, 65319] 0 .leaf .leaf) .leaf) (.node [4, 56, 146, 448, 466, 65097, 65145, 65319] 0 (.node [4, 56, 146, 448, 466, 65097, 65113, 65319] 0 .leaf .leaf) .leaf)))
def b6p5 : Cache := (.node [4, 56, 146, 292, 466, 65031, 65113, 65481] 0 b6p3 b6p4)
def b6p6 : Cache := (.node [4, 56, 146, 448, 65039, 65145, 65327] 0 (.node [4, 56, 146, 448, 65039, 65097, 65145, 65319] 0 (.node [4, 56, 146, 448, 65031, 65097, 65145, 65447] 0 (.node [4, 56, 146, 448, 65031, 65097, 65145, 65327] 0 (.node [4, 56, 146, 448, 484, 65039, 65097, 65327] 0 .leaf .leaf) .leaf) (.node [4, 56, 146, 448, 65039, 65097, 65103, 65327] 0 (.node [4, 56, 146, 448, 65039, 65097, 65101, 65327] 0 .leaf .leaf) .leaf)) (.node [4, 56, 146, 448, 65039, 65097, 65183, 65327] 0 (.node [4, 56, 146, 448, 65039, 65097, 65175, 65327] 0 (.node [4, 56, 146, 448, 65039, 65097, 65145, 65327] 0 .leaf .leaf) .leaf) (.node [4, 56, 146, 448, 65039, 65145, 65319] 0 (.node [4, 56, 146, 448, 65039, 65097, 65327] 0 .leaf .leaf) .leaf))) (.node [4, 56, 146, 448, 65097, 65145, 65319, 65447] 0 (.node [4, 56, 146, 448, 65097, 65103, 65447] 0 (.node [4, 56, 146, 448, 65097, 65103, 65327] 0 (.node [4, 56, 146, 448, 65071, 65097, 65327] 0 .leaf .leaf) .leaf) (.node [4, 56, 146, 448, 65097, 65145, 65319, 65327] 0 (.node [4, 56, 146, 448, 65097, 65113, 65319, 65481] 0 .leaf .leaf) .leaf)) (.node [4, 56, 146, 448, 65097, 65183, 65327] 0 (.node [4, 56, 146, 448, 65097, 65145, 65447] 0 (.node [4, 56, 146, 448, 65097, 65145, 65327] 0 .leaf .leaf) .leaf) (.node [4, 56, 146, 448, 65097, 65327] 0 .leaf .leaf))))
def b6p7 : Cache := (.node [4, 56, 146, 448, 470, 65097, 65145, 65319] 0 b6p5 b6p6)
def b6p8 : Cache := (.node [4, 56, 80, 146, 448, 65097, 65145, 65319] 0 b6p2 b6p7)
def b6p9 : Cache := (.node [4, 56, 146, 466, 470, 65097, 65319, 65481] 0 (.node [4, 56, 146, 452, 65097, 65145, 65319, 65481] 0 (.node [4, 56, 146, 452, 470, 65097, 65319, 65481] 0 (.node [4, 56, 146, 452, 466, 65097, 65319, 65481] 0 .leaf .leaf) .leaf) (.node [4, 56, 146, 464, 65097, 65319, 65481] 0 (.node [4, 56, 146, 456, 466, 65097, 65319] 0 .leaf .leaf) .leaf)) (.node [4, 56, 146, 466, 65031, 65097, 65447] 0 (.node [4, 56, 146, 466, 484, 65097, 65319, 65481] 0 (.node [4, 56, 146, 466, 484, 65097, 65145, 65319] 0 .leaf .leaf) .leaf) (.node [4, 56, 146, 466, 65097, 65103, 65319, 65481] 0 (.node [4, 56, 146, 466, 65031, 65145, 65319, 65481] 0 .leaf .leaf) .leaf)))
def b6p10 : Cache := (.node [4, 56, 146, 466, 65097, 65319, 65481] 0 (.node [4, 56, 146, 466, 65097, 65319, 65391, 65481] 0 (.node [4, 56, 146, 466, 65097, 65225, 65319] 0 (.node [4, 56, 146, 466, 65097, 65175, 65319, 65481] 0 .leaf .leaf) .leaf) (.node [4, 56, 146, 466, 65097, 65319, 65479, 65481] 0 (.node [4, 56, 146, 466, 65097, 65319, 65447] 0 .leaf .leaf) .leaf)) (.node [4, 56, 146, 466, 65097, 65319, 65481, 65495] 0 (.node [4, 56, 146, 466, 65097, 65319, 65481, 65487] 0 (.node [4, 56, 146, 466, 65097, 65319, 65481, 65485] 0 .leaf .leaf) .leaf) (.node [4, 56, 146, 466, 65097, 65319, 65481, 65517] 0 (.node [4, 56, 146, 466, 65097, 65319, 65481, 65511] 0 .leaf .leaf) .leaf)))
def b6p11 : Cache := (.node [4, 56, 146, 466, 65097, 65145, 65319, 65481] 0 b6p9 b6p10)
def b6p12 : Cache := (.node [4, 56, 186, 292, 466, 65031, 65101, 65481] 0 (.node [4, 56, 146, 484, 65097, 65145, 65319, 65481] 0 (.node [4, 56, 146, 466, 65103, 65319, 65481] 0 (.node [4, 56, 146, 466, 65101, 65319, 65481] 0 (.node [4, 56, 146, 466, 65097, 65447] 0 .leaf .leaf) .leaf) (.node [4, 56, 146, 470, 65097, 65319, 65481] 0 (.node [4, 56, 146, 466, 65145, 65319, 65481] 0 .leaf .leaf) .leaf)) (.node [4, 56, 150, 466, 65097, 65319, 65481] 0 (.node [4, 56, 150, 420, 466, 65031, 65097] 0 (.node [4, 56, 150, 292, 466, 65031, 65145, 65481] 0 .leaf .leaf) .leaf) (.node [4, 56, 186, 292, 466, 65031, 65097, 65481] 0 (.node [4, 56, 186, 210, 292, 65031, 65097, 65481] 0 .leaf .leaf) .leaf))) (.node [4, 56, 186, 466, 65031, 65097, 65319, 65481] 0 (.node [4, 56, 186, 448, 466, 65087, 65097, 65319] 0 (.node [4, 56, 186, 292, 470, 65031, 65097, 65481] 0 (.node [4, 56, 186, 292, 466, 65031, 65145, 65481] 0 .leaf .leaf) .leaf) (.node [4, 56, 186, 448, 65047, 65097, 65319] 0 (.node [4, 56, 186, 448, 466, 65097, 65103, 65319] 0 .leaf .leaf) .leaf)) (.node [4, 56, 316, 420, 466, 65031, 65097] 0 (.node [4, 56, 292, 466, 65031, 65145, 65175, 65481] 0 (.node [4, 56, 186, 466, 65097, 65319, 65481] 0 .leaf .leaf) .leaf) (.node [4, 56, 420, 444, 466, 65031, 65097] 0 .leaf .leaf))))
def b6p13 : Cache := (.node [4, 56, 146, 466, 65097, 65319, 65481, 65519] 0 b6p11 b6p12)
def b6p14 : Cache := (.node [4, 56, 448, 466, 65031, 65097, 65447] 0 (.node [4, 56, 420, 466, 65031, 65097, 65103] 0 (.node [4, 56, 420, 466, 484, 65031, 65097] 0 (.node [4, 56, 420, 466, 470, 65031, 65097] 0 (.node [4, 56, 420, 452, 466, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [4, 56, 420, 466, 65031, 65097, 65101] 0 (.node [4, 56, 420, 466, 65031, 65097] 0 .leaf .leaf) .leaf)) (.node [4, 56, 420, 466, 65031, 65097, 65447] 0 (.node [4, 56, 420, 466, 65031, 65097, 65175] 0 (.node [4, 56, 420, 466, 65031, 65097, 65145] 0 .leaf .leaf) .leaf) (.node [4, 56, 422, 466, 65031, 65097] 0 (.node [4, 56, 422, 448, 466, 65031, 65097] 0 .leaf .leaf) .leaf))) (.node [4, 146, 186, 316, 484, 65031, 65097, 65481] 0 (.node [4, 56, 466, 65097, 65319, 65447] 0 (.node [4, 56, 466, 65097, 65175, 65319, 65481] 0 (.node [4, 56, 466, 65031, 65097, 65447] 0 .leaf .leaf) .leaf) (.node [4, 56, 466, 65097, 65463, 65511] 0 (.node [4, 56, 466, 65097, 65447] 0 .leaf .leaf) .leaf)) (.node [4, 146, 316, 466, 484, 65031, 65097, 65145] 0 (.node [4, 146, 300, 448, 65039, 65145] 0 (.node [4, 146, 292, 448, 466, 65031, 65039, 65145] 0 .leaf .leaf) .leaf) (.node [4, 146, 448, 65039, 65097, 65145, 65319] 0 .leaf .leaf))))
def b6p15 : Cache := (.node [12, 56, 146, 448, 65031, 65097, 65103, 65327] 0 (.node [12, 56, 66, 146, 292, 448, 65031, 65097] 0 (.node [4, 186, 292, 466, 65031, 65145, 65481] 0 (.node [4, 146, 448, 65039, 65145, 65327] 0 (.node [4, 146, 448, 65039, 65145, 65319] 0 .leaf .leaf) .leaf) (.node [10, 146, 292, 448, 484, 65031, 65103, 65145] 0 (.node [10, 56, 68, 146, 292, 448, 65031, 65097] 0 .leaf .leaf) .leaf)) (.node [12, 56, 146, 316, 448, 65031, 65145, 65319] 0 (.node [12, 56, 146, 316, 448, 65031, 65097, 65327] 0 (.node [12, 56, 146, 300, 448, 65031, 65097, 65327] 0 .leaf .leaf) .leaf) (.node [12, 56, 146, 448, 466, 65031, 65097, 65319] 0 (.node [12, 56, 146, 316, 484, 65031, 65103, 65481] 0 .leaf .leaf) .leaf))) (.node [12, 60, 146, 292, 448, 65031, 65103, 65145] 0 (.node [12, 56, 146, 448, 65031, 65103, 65145, 65319] 0 (.node [12, 56, 146, 448, 65031, 65097, 65327] 0 (.node [12, 56, 146, 448, 65031, 65097, 65145, 65319] 0 .leaf .leaf) .leaf) (.node [12, 60, 146, 292, 448, 65031, 65101, 65145] 0 (.node [12, 60, 146, 292, 316, 448, 65031, 65145] 0 .leaf .leaf) .leaf)) (.node [12, 146, 158, 292, 448, 65031, 65103, 65145] 0 (.node [12, 146, 150, 292, 448, 65031, 65145] 0 (.node [12, 60, 146, 292, 448, 65031, 65145] 0 .leaf .leaf) .leaf) (.node [12, 146, 292, 316, 448, 65031, 65103, 65145] 0 .leaf .leaf))))
def b6p16 : Cache := (.node [4, 146, 448, 65039, 65097, 65145, 65327] 0 b6p14 b6p15)
def b6p17 : Cache := (.node [4, 56, 420, 448, 466, 65031, 65097, 65447] 0 b6p13 b6p16)
def b6p18 : Cache := (.node [4, 56, 146, 452, 466, 65097, 65145, 65319] 0 b6p8 b6p17)
def b6p19 : Cache := (.node [12, 146, 292, 448, 65031, 65145] 0 (.node [12, 146, 292, 448, 65031, 65103, 65145] 0 (.node [12, 146, 292, 448, 484, 65031, 65103, 65145] 0 (.node [12, 146, 292, 448, 466, 65031, 65145] 0 .leaf .leaf) .leaf) (.node [12, 146, 292, 448, 65031, 65103, 65145, 65175] 0 (.node [12, 146, 292, 448, 65031, 65103, 65145, 65149] 0 .leaf .leaf) .leaf)) (.node [12, 146, 300, 316, 448, 65031, 65103, 65145] 0 (.node [12, 146, 292, 448, 65031, 65145, 65175] 0 (.node [12, 146, 292, 448, 65031, 65145, 65149] 0 .leaf .leaf) .leaf) (.node [12, 146, 300, 448, 65031, 65103, 65145] 0 (.node [12, 146, 300, 316, 448, 65031, 65145] 0 .leaf .leaf) .leaf)))
def b6p20 : Cache := (.node [12, 146, 316, 448, 65031, 65145, 65319] 0 (.node [12, 146, 316, 448, 484, 65031, 65145] 0 (.node [12, 146, 316, 448, 484, 65031, 65103, 65145] 0 (.node [12, 146, 316, 448, 480, 65031, 65097, 65103] 0 .leaf .leaf) .leaf) (.node [12, 146, 316, 448, 65031, 65103, 65145, 65319] 0 (.node [12, 146, 316, 448, 65031, 65097, 65145, 65319] 0 .leaf .leaf) .leaf)) (.node [12, 146, 448, 65031, 65097, 65103, 65145, 65319] 0 (.node [12, 146, 316, 480, 65031, 65097, 65103] 0 (.node [12, 146, 316, 480, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [12, 146, 448, 65031, 65103, 65145, 65319] 0 (.node [12, 146, 448, 65031, 65097, 65145, 65319] 0 .leaf .leaf) .leaf)))
def b6p21 : Cache := (.node [12, 146, 316, 448, 480, 65031, 65097] 0 b6p19 b6p20)
def b6p22 : Cache := (.node [16, 186, 292, 448, 65027, 65103] 0 (.node [16, 186, 292, 448, 65025, 65047, 65103] 0 (.node [16, 56, 186, 292, 448, 484, 65025, 65103] 0 (.node [16, 56, 68, 146, 292, 448, 65025, 65103] 0 (.node [14, 146, 292, 316, 448, 65031, 65145] 0 .leaf .leaf) .leaf) (.node [16, 186, 292, 448, 484, 65025, 65103] 0 (.node [16, 186, 292, 308, 448, 65025, 65103] 0 .leaf .leaf) .leaf)) (.node [16, 186, 292, 448, 65025, 65103, 65145] 0 (.node [16, 186, 292, 448, 65025, 65103, 65119] 0 (.node [16, 186, 292, 448, 65025, 65103] 0 .leaf .leaf) .leaf) (.node [16, 186, 292, 448, 65027, 65097, 65103] 0 (.node [16, 186, 292, 448, 65025, 65103, 65211] 0 .leaf .leaf) .leaf))) (.node [20, 56, 146, 292, 452, 65031, 65097, 65481] 0 (.node [20, 56, 84, 146, 292, 448, 65031, 65097] 0 (.node [20, 56, 68, 146, 292, 448, 65031, 65097] 0 (.node [16, 292, 448, 65025, 65103, 65211] 0 .leaf .leaf) .leaf) (.node [20, 56, 146, 292, 448, 65031, 65097, 65481] 0 (.node [20, 56, 146, 292, 448, 65031, 65097, 65471] 0 .leaf .leaf) .leaf)) (.node [20, 56, 146, 316, 484, 65031, 65097, 65481] 0 (.node [20, 56, 146, 292, 468, 65031, 65097, 65481] 0 (.node [20, 56, 146, 292, 466, 65031, 65097, 65481] 0 .leaf .leaf) .leaf) (.node [20, 56, 146, 446, 448, 65031, 65097, 65319] 0 .leaf .leaf))))
def b6p23 : Cache := (.node [14, 146, 292, 316, 448, 65031, 65103, 65145] 0 b6p21 b6p22)
def b6p24 : Cache := (.node [20, 56, 186, 448, 65031, 65097, 65175, 65319] 0 (.node [20, 56, 146, 448, 65031, 65097, 65215, 65319] 0 (.node [20, 56, 146, 448, 484, 65031, 65097, 65471] 0 (.node [20, 56, 146, 448, 484, 65031, 65097, 65463] 0 .leaf .leaf) .leaf) (.node [20, 56, 146, 448, 65031, 65097, 65319, 65481] 0 (.node [20, 56, 146, 448, 65031, 65097, 65319, 65471] 0 .leaf .leaf) .leaf)) (.node [20, 60, 150, 186, 292, 448, 65031, 65097] 0 (.node [20, 56, 316, 466, 484, 65031, 65097, 65175] 0 (.node [20, 56, 186, 448, 65031, 65097, 65319] 0 .leaf .leaf) .leaf) (.node [20, 60, 186, 292, 448, 65031, 65097] 0 (.node [20, 60, 186, 292, 316, 448, 65031, 65097] 0 .leaf .leaf) .leaf)))
def b6p25 : Cache := (.node [20, 146, 316, 480, 65031, 65097, 65175] 0 (.node [20, 146, 186, 448, 65031, 65097, 65319] 0 (.node [20, 146, 186, 448, 65031, 65097, 65175, 65319] 0 (.node [20, 146, 186, 316, 448, 65031, 65097, 65319] 0 .leaf .leaf) .leaf) (.node [20, 146, 316, 480, 65031, 65097] 0 (.node [20, 146, 316, 448, 484, 65031, 65097, 65145] 0 .leaf .leaf) .leaf)) (.node [20, 186, 292, 308, 448, 65031, 65047, 65097] 0 (.node [20, 186, 190, 292, 448, 65031, 65097, 65175] 0 (.node [20, 186, 190, 292, 448, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [20, 186, 292, 316, 448, 65031, 65087, 65097] 0 (.node [20, 186, 292, 316, 448, 65031, 65047, 65097] 0 .leaf .leaf) .leaf)))
def b6p26 : Cache := (.node [20, 60, 186, 292, 448, 65031, 65097, 65175] 0 b6p24 b6p25)
def b6p27 : Cache := (.node [20, 186, 292, 448, 65031, 65097, 65103, 65175] 0 (.node [20, 186, 292, 448, 65031, 65047, 65097, 65175] 0 (.node [20, 186, 292, 316, 448, 65031, 65097, 65175] 0 (.node [20, 186, 292, 316, 448, 65031, 65097, 65145] 0 (.node [20, 186, 292, 316, 448, 65031, 65097, 65117] 0 .leaf .leaf) .leaf) (.node [20, 186, 292, 448, 65031, 65047, 65097] 0 (.node [20, 186, 292, 446, 448, 65031, 65097, 65175] 0 .leaf .leaf) .leaf)) (.node [20, 186, 292, 448, 65031, 65097] 0 (.node [20, 186, 292, 448, 65031, 65087, 65097, 65175] 0 (.node [20, 186, 292, 448, 65031, 65087, 65097] 0 .leaf .leaf) .leaf) (.node [20, 186, 292, 448, 65031, 65097, 65103] 0 (.node [20, 186, 292, 448, 65031, 65097, 65101] 0 .leaf .leaf) .leaf))) (.node [20, 186, 292, 448, 65031, 65097, 65175] 0 (.node [20, 186, 292, 448, 65031, 65097, 65117, 65175] 0 (.node [20, 186, 292, 448, 65031, 65097, 65117] 0 (.node [20, 186, 292, 448, 65031, 65097, 65113] 0 .leaf .leaf) .leaf) (.node [20, 186, 292, 448, 65031, 65097, 65145, 65175] 0 (.node [20, 186, 292, 448, 65031, 65097, 65145] 0 .leaf .leaf) .leaf)) (.node [20, 186, 292, 448, 65031, 65097, 65175, 65463] 0 (.node [20, 186, 292, 448, 65031, 65097, 65175, 65343] 0 (.node [20, 186, 292, 448, 65031, 65097, 65175, 65215] 0 .leaf .leaf) .leaf) (.node [20, 186, 292, 448, 65031, 65097, 65175, 65471] 0 .leaf .leaf))))
def b6p28 : Cache := (.node [20, 186, 292, 316, 448, 65031, 65097, 65103] 0 b6p26 b6p27)
def b6p29 : Cache := (.node [20, 56, 146, 448, 484, 65031, 65097, 65343] 0 b6p23 b6p28)
def b6p30 : Cache := (.node [44, 146, 316, 448, 65031, 65129, 65135] 0 (.node [20, 186, 316, 448, 484, 65031, 65097, 65175] 0 (.node [20, 186, 292, 448, 65031, 65097, 65471] 0 (.node [20, 186, 292, 448, 65031, 65097, 65343] 0 (.node [20, 186, 292, 448, 65031, 65097, 65215] 0 .leaf .leaf) .leaf) (.node [20, 186, 316, 448, 484, 65031, 65097] 0 (.node [20, 186, 292, 448, 65031, 65097, 65481] 0 .leaf .leaf) .leaf)) (.node [20, 186, 448, 65031, 65097, 65175, 65319] 0 (.node [20, 186, 316, 448, 65031, 65097, 65319] 0 (.node [20, 186, 316, 448, 65031, 65097, 65175, 65319] 0 .leaf .leaf) .leaf) (.node [44, 146, 316, 448, 65031, 65129] 0 (.node [20, 186, 448, 65031, 65097, 65319] 0 .leaf .leaf) .leaf))) (.node [56, 80, 146, 292, 448, 65027, 65031, 65097] 0 (.node [56, 68, 146, 292, 448, 484, 65025, 65519] 0 (.node [56, 68, 146, 186, 292, 448, 65025, 65103] 0 (.node [56, 60, 146, 448, 65031, 65039, 65097, 65327] 0 .leaf .leaf) .leaf) (.node [56, 68, 146, 292, 448, 65025, 65519] 0 (.node [56, 68, 146, 292, 448, 65025, 65103, 65519] 0 .leaf .leaf) .leaf)) (.node [56, 122, 146, 292, 466, 65031, 65103, 65481] 0 (.node [56, 84, 146, 292, 448, 65031, 65097, 65103] 0 (.node [56, 84, 146, 292, 448, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [56, 146, 186, 292, 452, 65031, 65101, 65481] 0 (.node [56, 124, 146, 292, 484, 65031, 65103, 65481] 0 .leaf .leaf) .leaf))))
def b6p31 : Cache := (.node [56, 146, 292, 316, 466, 65031, 65101, 65481] 0 (.node [56, 146, 186, 442, 484, 65031, 65097, 65103] 0 (.node [56, 146, 186, 356, 65031, 65097, 65319, 65481] 0 (.node [56, 146, 186, 316, 484, 65031, 65103, 65481] 0 .leaf .leaf) .leaf) (.node [56, 146, 214, 292, 65031, 65103, 65481] 0 (.node [56, 146, 186, 484, 65031, 65103, 65319, 65481] 0 .leaf .leaf) .leaf)) (.node [56, 146, 292, 448, 500, 65031, 65097, 65119] 0 (.node [56, 146, 292, 372, 448, 65031, 65097, 65111] 0 (.node [56, 146, 292, 358, 65031, 65103, 65481] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65111, 65531] 0 (.node [56, 146, 292, 448, 65031, 65097, 65111, 65319] 0 .leaf .leaf) .leaf)))
def b6p32 : Cache := (.node [56, 146, 292, 464, 484, 65031, 65097, 65119] 0 (.node [56, 146, 292, 452, 65031, 65101, 65145, 65481] 0 (.node [56, 146, 292, 452, 468, 65031, 65097, 65481] 0 (.node [56, 146, 292, 452, 466, 65031, 65101, 65145] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 460, 466, 65031, 65097, 65103] 0 (.node [56, 146, 292, 452, 65031, 65101, 65149, 65481] 0 .leaf .leaf) .leaf)) (.node [56, 146, 292, 464, 65031, 65101, 65481] 0 (.node [56, 146, 292, 464, 65031, 65047, 65119, 65481] 0 (.node [56, 146, 292, 464, 65031, 65047, 65103, 65481] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 466, 470, 65031, 65101, 65481] 0 .leaf .leaf)))
def b6p33 : Cache := (.node [56, 146, 292, 452, 464, 65031, 65097, 65481] 0 b6p31 b6p32)
def b6p34 : Cache := (.node [56, 146, 186, 292, 484, 65031, 65101, 65481] 0 b6p30 b6p33)
def b6p35 : Cache := (.node [56, 146, 292, 466, 484, 65031, 65099, 65481] 0 (.node [56, 146, 292, 466, 484, 65031, 65097, 65211] 0 (.node [56, 146, 292, 466, 484, 65031, 65097, 65119] 0 (.node [56, 146, 292, 466, 484, 65031, 65097, 65111] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 466, 484, 65031, 65097, 65483] 0 (.node [56, 146, 292, 466, 484, 65031, 65097, 65447] 0 .leaf .leaf) .leaf)) (.node [56, 146, 292, 466, 484, 65031, 65101, 65481] 0 (.node [56, 146, 292, 466, 484, 65031, 65101, 65145] 0 (.node [56, 146, 292, 466, 484, 65031, 65099, 65483] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 466, 65027, 65103, 65481] 0 (.node [56, 146, 292, 466, 486, 65031, 65097, 65483] 0 .leaf .leaf) .leaf)))
def b6p36 : Cache := (.node [56, 146, 292, 466, 65031, 65099, 65103, 65481] 0 (.node [56, 146, 292, 466, 65031, 65097, 65103, 65483] 0 (.node [56, 146, 292, 466, 65031, 65097, 65103, 65447] 0 (.node [56, 146, 292, 466, 65031, 65047, 65119, 65481] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 466, 65031, 65097, 65135, 65513] 0 (.node [56, 146, 292, 466, 65031, 65097, 65103, 65513] 0 .leaf .leaf) .leaf)) (.node [56, 146, 292, 466, 65031, 65101, 65149, 65481] 0 (.node [56, 146, 292, 466, 65031, 65101, 65145, 65481] 0 (.node [56, 146, 292, 466, 65031, 65101, 65103, 65481] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 466, 65031, 65101, 65175, 65481] 0 .leaf .leaf)))
def b6p37 : Cache := (.node [56, 146, 292, 466, 65031, 65047, 65103, 65481] 0 b6p35 b6p36)
def b6p38 : Cache := (.node [56, 146, 292, 470, 65031, 65101, 65481] 0 (.node [56, 146, 292, 466, 65031, 65103, 65481, 65513] 0 (.node [56, 146, 292, 466, 65031, 65103, 65481, 65483] 0 (.node [56, 146, 292, 466, 65031, 65103, 65175, 65481] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 468, 65031, 65097, 65481] 0 (.node [56, 146, 292, 466, 65031, 65103, 65513] 0 .leaf .leaf) .leaf)) (.node [56, 146, 292, 484, 65031, 65047, 65103, 65481] 0 (.node [56, 146, 292, 484, 502, 65031, 65099, 65483] 0 (.node [56, 146, 292, 470, 65031, 65103, 65481] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 484, 65031, 65047, 65119, 65481] 0 (.node [56, 146, 292, 484, 65031, 65047, 65113, 65481] 0 .leaf .leaf) .leaf)))
def b6p39 : Cache := (.node [56, 146, 292, 484, 65031, 65101, 65145, 65481] 0 (.node [56, 146, 292, 484, 65031, 65099, 65145, 65483] 0 (.node [56, 146, 292, 484, 65031, 65099, 65145, 65481] 0 (.node [56, 146, 292, 484, 65031, 65097, 65211, 65491] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 484, 65031, 65099, 65147, 65483] 0 (.node [56, 146, 292, 484, 65031, 65099, 65147, 65481] 0 .leaf .leaf) .leaf)) (.node [56, 146, 292, 484, 65031, 65103, 65405, 65481] 0 (.node [56, 146, 292, 484, 65031, 65103, 65119, 65481] 0 (.node [56, 146, 292, 484, 65031, 65101, 65149, 65481] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 498, 65031, 65097, 65103, 65513] 0 .leaf .leaf)))
def b6p40 : Cache := (.node [56, 146, 292, 484, 65031, 65047, 65145, 65481] 0 b6p38 b6p39)
def b6p41 : Cache := (.node [56, 146, 292, 466, 65031, 65101, 65481] 0 b6p37 b6p40)
def b6p42 : Cache := (.node [56, 146, 292, 466, 484, 65025, 65103, 65519] 0 b6p34 b6p41)
def b6p43 : Cache := (.node [20, 186, 292, 448, 65031, 65097, 65175, 65481] 0 b6p29 b6p42)
def b6p44 : Cache := (.node [12, 146, 292, 448, 466, 65031, 65103, 65145] 0 b6p18 b6p43)
def b6p45 : Cache := (.node [56, 146, 300, 466, 492, 65031, 65097, 65319] 0 (.node [56, 146, 292, 500, 65031, 65103, 65481] 0 (.node [56, 146, 292, 500, 65031, 65047, 65097, 65481] 0 (.node [56, 146, 292, 498, 65031, 65103, 65513] 0 .leaf .leaf) .leaf) (.node [56, 146, 300, 466, 484, 65031, 65097, 65327] 0 (.node [56, 146, 300, 466, 484, 65031, 65097, 65319] 0 .leaf .leaf) .leaf)) (.node [56, 146, 308, 464, 65031, 65097, 65319, 65481] 0 (.node [56, 146, 308, 464, 484, 65031, 65097, 65103] 0 (.node [56, 146, 300, 466, 492, 65031, 65097, 65327] 0 .leaf .leaf) .leaf) (.node [56, 146, 308, 466, 65031, 65097, 65319, 65481] 0 (.node [56, 146, 308, 466, 484, 65031, 65097, 65103] 0 .leaf .leaf) .leaf)))
def b6p46 : Cache := (.node [56, 146, 316, 356, 65031, 65103, 65481] 0 (.node [56, 146, 308, 500, 65031, 65097, 65319, 65481] 0 (.node [56, 146, 308, 484, 65031, 65103, 65481] 0 (.node [56, 146, 308, 484, 65031, 65097, 65319, 65481] 0 .leaf .leaf) .leaf) (.node [56, 146, 316, 356, 65031, 65097, 65319, 65481] 0 (.node [56, 146, 314, 466, 484, 65031, 65097] 0 .leaf .leaf) .leaf)) (.node [56, 146, 316, 448, 484, 65031, 65097, 65127] 0 (.node [56, 146, 316, 442, 484, 65031, 65097] 0 (.node [56, 146, 316, 356, 65031, 65243, 65481] 0 .leaf .leaf) .leaf) (.node [56, 146, 316, 466, 484, 65031, 65097, 65303] 0 (.node [56, 146, 316, 448, 65031, 65097, 65135, 65513] 0 .leaf .leaf) .leaf)))
def b6p47 : Cache := (.node [56, 146, 308, 484, 65031, 65047, 65097, 65481] 0 b6p45 b6p46)
def b6p48 : Cache := (.node [56, 146, 316, 480, 65031, 65097, 65343, 65513] 0 (.node [56, 146, 316, 466, 65031, 65103, 65319, 65481] 0 (.node [56, 146, 316, 466, 484, 65031, 65103, 65481] 0 (.node [56, 146, 316, 466, 484, 65031, 65103, 65145] 0 .leaf .leaf) .leaf) (.node [56, 146, 316, 480, 65031, 65097, 65103, 65513] 0 (.node [56, 146, 316, 480, 484, 65031, 65097, 65513] 0 .leaf .leaf) .leaf)) (.node [56, 146, 316, 484, 65031, 65047, 65097, 65481] 0 (.node [56, 146, 316, 480, 65031, 65103, 65513] 0 (.node [56, 146, 316, 480, 65031, 65103, 65481] 0 .leaf .leaf) .leaf) (.node [56, 146, 316, 484, 65031, 65097, 65491] 0 (.node [56, 146, 316, 484, 65031, 65097, 65401] 0 .leaf .leaf) .leaf)))
def b6p49 : Cache := (.node [56, 146, 316, 484, 65031, 65103, 65389, 65481] 0 (.node [56, 146, 316, 484, 65031, 65101, 65481] 0 (.node [56, 146, 316, 484, 65031, 65099, 65483] 0 (.node [56, 146, 316, 484, 65031, 65099, 65481] 0 .leaf .leaf) .leaf) (.node [56, 146, 316, 484, 65031, 65103, 65175, 65481] 0 (.node [56, 146, 316, 484, 65031, 65103, 65145, 65481] 0 .leaf .leaf) .leaf)) (.node [56, 146, 316, 484, 65031, 65103, 65479, 65481] 0 (.node [56, 146, 316, 484, 65031, 65103, 65405, 65481] 0 (.node [56, 146, 316, 484, 65031, 65103, 65391, 65481] 0 .leaf .leaf) .leaf) (.node [56, 146, 316, 484, 65031, 65103, 65481, 65487] 0 .leaf .leaf)))
def b6p50 : Cache := (.node [56, 146, 316, 484, 65031, 65097, 65513] 0 b6p48 b6p49)
def b6p51 : Cache := (.node [56, 146, 316, 466, 484, 65031, 65097, 65341] 0 b6p47 b6p50)
def b6p52 : Cache := (.node [56, 146, 420, 466, 484, 65031, 65097, 65319] 0 (.node [56, 146, 356, 380, 65031, 65097, 65319, 65481] 0 (.node [56, 146, 316, 484, 65031, 65103, 65481, 65519] 0 (.node [56, 146, 316, 484, 65031, 65103, 65481, 65517] 0 .leaf .leaf) .leaf) (.node [56, 146, 356, 65031, 65103, 65319, 65481] 0 (.node [56, 146, 356, 448, 65031, 65047, 65097, 65319] 0 .leaf .leaf) .leaf)) (.node [56, 146, 442, 484, 65031, 65097] 0 (.node [56, 146, 438, 484, 65031, 65099, 65483] 0 (.node [56, 146, 420, 466, 65031, 65097, 65103, 65319] 0 .leaf .leaf) .leaf) (.node [56, 146, 442, 484, 65031, 65097, 65401] 0 (.node [56, 146, 442, 484, 65031, 65097, 65103] 0 .leaf .leaf) .leaf)))
def b6p53 : Cache := (.node [56, 146, 466, 484, 65031, 65097, 65303] 0 (.node [56, 146, 466, 484, 492, 65031, 65097, 65319] 0 (.node [56, 146, 448, 484, 65031, 65039, 65145, 65327] 0 (.node [56, 146, 448, 484, 65031, 65039, 65145, 65319] 0 .leaf .leaf) .leaf) (.node [56, 146, 466, 484, 65031, 65039, 65097, 65327] 0 (.node [56, 146, 466, 484, 65031, 65039, 65097, 65319] 0 .leaf .leaf) .leaf)) (.node [56, 146, 466, 484, 65031, 65097, 65327] 0 (.node [56, 146, 466, 484, 65031, 65097, 65319, 65447] 0 (.node [56, 146, 466, 484, 65031, 65097, 65319, 65327] 0 .leaf .leaf) .leaf) (.node [56, 146, 466, 484, 65031, 65103, 65319, 65481] 0 (.node [56, 146, 466, 484, 65031, 65103, 65145, 65319] 0 .leaf .leaf) .leaf)))
def b6p54 : Cache := (.node [56, 146, 448, 452, 65031, 65039, 65097, 65327] 0 b6p52 b6p53)
def b6p55 : Cache := (.node [56, 178, 292, 466, 65031, 65103, 65481] 0 (.node [56, 146, 500, 65031, 65097, 65319, 65481] 0 (.node [56, 146, 484, 65031, 65047, 65097, 65319, 65481] 0 (.node [56, 146, 484, 500, 65031, 65097, 65319, 65481] 0 (.node [56, 146, 466, 492, 65031, 65097, 65327] 0 .leaf .leaf) .leaf) (.node [56, 146, 484, 65031, 65103, 65145, 65319, 65481] 0 (.node [56, 146, 484, 65031, 65097, 65319, 65405, 65481] 0 .leaf .leaf) .leaf)) (.node [56, 150, 316, 448, 466, 484, 65031, 65097] 0 (.node [56, 150, 292, 466, 65031, 65103, 65481] 0 (.node [56, 150, 292, 466, 65031, 65101, 65481] 0 .leaf .leaf) .leaf) (.node [56, 154, 466, 484, 65031, 65097, 65319] 0 (.node [56, 150, 316, 466, 484, 65031, 65097] 0 .leaf .leaf) .leaf))) (.node [56, 186, 292, 448, 464, 65025, 65103] 0 (.node [56, 186, 210, 448, 484, 65031, 65097, 65319] 0 (.node [56, 186, 210, 356, 448, 65031, 65097, 65319] 0 (.node [56, 186, 210, 292, 65031, 65103, 65481] 0 .leaf .leaf) .leaf) (.node [56, 186, 292, 316, 466, 65031, 65103, 65481] 0 (.node [56, 186, 214, 292, 448, 65031, 65097, 65103] 0 .leaf .leaf) .leaf)) (.node [56, 186, 292, 448, 65025, 65047, 65103] 0 (.node [56, 186, 292, 448, 470, 65031, 65097, 65103] 0 (.node [56, 186, 292, 448, 466, 65027, 65103] 0 .leaf .leaf) .leaf) (.node [56, 186, 292, 448, 65025, 65103, 65145, 65175] 0 .leaf .leaf))))
def b6p56 : Cache := (.node [56, 146, 466, 492, 65031, 65097, 65319] 0 b6p54 b6p55)
def b6p57 : Cache := (.node [56, 146, 316, 484, 65031, 65103, 65481, 65511] 0 b6p51 b6p56)
def b6p58 : Cache := (.node [56, 186, 292, 466, 484, 65031, 65103, 65481] 0 (.node [56, 186, 292, 464, 484, 65031, 65097, 65103] 0 (.node [56, 186, 292, 452, 466, 65031, 65097, 65103] 0 (.node [56, 186, 292, 448, 65031, 65047, 65119, 65481] 0 .leaf .leaf) .leaf) (.node [56, 186, 292, 464, 65031, 65103, 65481] 0 (.node [56, 186, 292, 464, 65031, 65097, 65103, 65481] 0 .leaf .leaf) .leaf)) (.node [56, 186, 292, 466, 65031, 65103, 65175, 65481] 0 (.node [56, 186, 292, 466, 65031, 65101, 65481] 0 (.node [56, 186, 292, 466, 504, 65031, 65103, 65481] 0 .leaf .leaf) .leaf) (.node [56, 186, 292, 466, 65031, 65103, 65473] 0 (.node [56, 186, 292, 466, 65031, 65103, 65319, 65481] 0 .leaf .leaf) .leaf)))
def b6p59 : Cache := (.node [56, 186, 356, 448, 65031, 65097, 65175, 65319] 0 (.node [56, 186, 316, 448, 484, 65031, 65097, 65171] 0 (.node [56, 186, 292, 484, 65031, 65103, 65175, 65481] 0 (.node [56, 186, 292, 484, 65031, 65047, 65097, 65481] 0 .leaf .leaf) .leaf) (.node [56, 186, 316, 484, 65031, 65097, 65175, 65481] 0 (.node [56, 186, 316, 466, 484, 65031, 65097, 65103] 0 .leaf .leaf) .leaf)) (.node [56, 186, 402, 466, 484, 65031, 65097] 0 (.node [56, 186, 402, 448, 484, 65031, 65097, 65175] 0 (.node [56, 186, 402, 442, 484, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [56, 186, 438, 466, 484, 65031, 65097, 65319] 0 (.node [56, 186, 402, 484, 65031, 65097, 65175] 0 .leaf .leaf) .leaf)))
def b6p60 : Cache := (.node [56, 186, 292, 466, 65031, 65103, 65481, 65529] 0 b6p58 b6p59)
def b6p61 : Cache := (.node [56, 186, 466, 484, 502, 65031, 65097, 65319] 0 (.node [56, 186, 448, 466, 484, 65031, 65097, 65319] 0 (.node [56, 186, 442, 484, 65031, 65097, 65175] 0 (.node [56, 186, 442, 466, 484, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [56, 186, 452, 466, 65031, 65097, 65319] 0 (.node [56, 186, 448, 484, 65031, 65047, 65097, 65319] 0 .leaf .leaf) .leaf)) (.node [56, 186, 466, 484, 65031, 65097, 65175, 65319] 0 (.node [56, 186, 466, 484, 65031, 65097, 65103, 65319] 0 (.node [56, 186, 466, 484, 65031, 65087, 65097, 65319] 0 .leaf .leaf) .leaf) (.node [56, 186, 466, 484, 65031, 65097, 65319, 65463] 0 (.node [56, 186, 466, 484, 65031, 65097, 65215, 65319] 0 .leaf .leaf) .leaf)))
def b6p62 : Cache := (.node [56, 292, 316, 466, 65031, 65103, 65175, 65481] 0 (.node [56, 210, 292, 65031, 65103, 65175, 65481] 0 (.node [56, 186, 484, 65031, 65097, 65175, 65319, 65481] 0 (.node [56, 186, 466, 484, 65031, 65097, 65319, 65481] 0 .leaf .leaf) .leaf) (.node [56, 210, 316, 448, 484, 65031, 65097, 65175] 0 (.node [56, 210, 316, 356, 448, 65031, 65097, 65175] 0 .leaf .leaf) .leaf)) (.node [56, 292, 448, 466, 65027, 65097, 65145, 65175] 0 (.node [56, 292, 442, 448, 65031, 65047, 65097] 0 (.node [56, 292, 402, 442, 448, 65031, 65047, 65097] 0 .leaf .leaf) .leaf) (.node [56, 292, 448, 65031, 65047, 65097, 65171, 65211] 0 .leaf .leaf)))
def b6p63 : Cache := (.node [56, 186, 466, 484, 65031, 65097, 65319, 65471] 0 b6p61 b6p62)
def b6p64 : Cache := (.node [56, 186, 442, 448, 484, 65031, 65097, 65175] 0 b6p60 b6p63)
def b6p65 : Cache := (.node [56, 292, 466, 65031, 65099, 65175, 65481] 0 (.node [56, 292, 466, 484, 65031, 65103, 65175, 65481] 0 (.node [56, 292, 466, 484, 65031, 65039, 65097, 65183] 0 (.node [56, 292, 466, 484, 65031, 65039, 65097, 65175] 0 .leaf .leaf) .leaf) (.node [56, 292, 466, 65031, 65097, 65103, 65447] 0 (.node [56, 292, 466, 65027, 65097, 65175, 65481] 0 .leaf .leaf) .leaf)) (.node [56, 292, 466, 65031, 65103, 65175, 65389, 65481] 0 (.node [56, 292, 466, 65031, 65103, 65175, 65225] 0 (.node [56, 292, 466, 65031, 65101, 65175, 65481] 0 .leaf .leaf) .leaf) (.node [56, 292, 466, 65031, 65103, 65175, 65481, 65517] 0 (.node [56, 292, 466, 65031, 65103, 65175, 65481] 0 .leaf .leaf) .leaf)))
def b6p66 : Cache := (.node [56, 316, 466, 484, 65031, 65087, 65097, 65175] 0 (.node [56, 316, 448, 466, 484, 65031, 65097, 65175] 0 (.node [56, 316, 438, 466, 484, 65031, 65097, 65175] 0 (.node [56, 316, 420, 466, 65031, 65097, 65103] 0 .leaf .leaf) .leaf) (.node [56, 316, 466, 484, 502, 65031, 65097, 65175] 0 (.node [56, 316, 448, 484, 65031, 65097, 65171, 65211] 0 .leaf .leaf) .leaf)) (.node [56, 316, 466, 484, 65031, 65097, 65175, 65215] 0 (.node [56, 316, 466, 484, 65031, 65097, 65171] 0 (.node [56, 316, 466, 484, 65031, 65097, 65103, 65175] 0 .leaf .leaf) .leaf) (.node [56, 316, 466, 484, 65031, 65097, 65175, 65463] 0 .leaf .leaf)))
def b6p67 : Cache := (.node [56, 300, 448, 65027, 65097, 65175] 0 b6p65 b6p66)
def b6p68 : Cache := (.node [56, 402, 442, 484, 65031, 65097, 65511] 0 (.node [56, 402, 442, 466, 484, 65031, 65097] 0 (.node [56, 402, 442, 448, 484, 65031, 65097, 65175] 0 (.node [56, 316, 484, 65031, 65097, 65171, 65491] 0 (.node [56, 316, 466, 484, 65031, 65097, 65175, 65481] 0 .leaf .leaf) .leaf) (.node [56, 402, 442, 448, 484, 65031, 65097, 65511] 0 (.node [56, 402, 442, 448, 484, 65031, 65097, 65431] 0 .leaf .leaf) .leaf)) (.node [56, 402, 442, 484, 65031, 65097, 65175] 0 (.node [56, 402, 442, 484, 65031, 65097, 65103] 0 (.node [56, 402, 442, 484, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [56, 402, 442, 484, 65031, 65097, 65479] 0 (.node [56, 402, 442, 484, 65031, 65097, 65431] 0 .leaf .leaf) .leaf))) (.node [56, 402, 466, 484, 65031, 65097, 65511] 0 (.node [56, 402, 466, 484, 65031, 65097, 65175] 0 (.node [56, 402, 464, 484, 65031, 65097] 0 (.node [56, 402, 442, 484, 65031, 65097, 65517] 0 .leaf .leaf) .leaf) (.node [56, 402, 466, 484, 65031, 65097, 65495] 0 (.node [56, 402, 466, 484, 65031, 65097, 65431] 0 .leaf .leaf) .leaf)) (.node [56, 402, 484, 65031, 65097, 65103, 65519] 0 (.node [56, 402, 484, 65031, 65047, 65097] 0 (.node [56, 402, 484, 500, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [56, 402, 484, 65031, 65097, 65175, 65517] 0 .leaf .leaf))))
def b6p69 : Cache := (.node [56, 316, 466, 484, 65031, 65097, 65175, 65471] 0 b6p67 b6p68)
def b6p70 : Cache := (.node [56, 292, 448, 65031, 65047, 65097, 65211] 0 b6p64 b6p69)
def b6p71 : Cache := (.node [56, 186, 292, 448, 65031, 65047, 65103, 65481] 0 b6p57 b6p70)
def b6p72 : Cache := (.node [56, 420, 466, 65031, 65097, 65103, 65319] 0 (.node [56, 420, 448, 466, 65031, 65097, 65175, 65319] 0 (.node [56, 402, 484, 65031, 65103, 65145] 0 (.node [56, 402, 484, 65031, 65097, 65519] 0 (.node [56, 402, 484, 65031, 65097, 65495] 0 .leaf .leaf) .leaf) (.node [56, 420, 444, 466, 65031, 65097, 65103] 0 (.node [56, 406, 466, 484, 65031, 65097] 0 .leaf .leaf) .leaf)) (.node [56, 420, 466, 506, 65031, 65097, 65103] 0 (.node [56, 420, 466, 484, 65031, 65097, 65175] 0 (.node [56, 420, 448, 466, 65031, 65097, 65175, 65447] 0 .leaf .leaf) .leaf) (.node [56, 420, 466, 65031, 65097, 65103, 65175] 0 (.node [56, 420, 466, 65027, 65031, 65097] 0 .leaf .leaf) .leaf))) (.node [56, 422, 466, 484, 65031, 65097] 0 (.node [56, 420, 466, 65031, 65097, 65175, 65447] 0 (.node [56, 420, 466, 65031, 65097, 65175, 65319] 0 (.node [56, 420, 466, 65031, 65097, 65103, 65447] 0 .leaf .leaf) .leaf) (.node [56, 420, 466, 65031, 65097, 65243, 65447] 0 (.node [56, 420, 466, 65031, 65097, 65175, 65499] 0 .leaf .leaf) .leaf)) (.node [56, 442, 448, 484, 65031, 65097, 65431] 0 (.node [56, 442, 448, 484, 65031, 65097, 65175] 0 (.node [56, 438, 466, 484, 65031, 65099] 0 .leaf .leaf) .leaf) (.node [56, 442, 484, 65031, 65097, 65431] 0 (.node [56, 442, 484, 65031, 65097, 65175] 0 .leaf .leaf) .leaf))))
def b6p73 : Cache := (.node [120, 186, 292, 448, 65031, 65047, 65097] 0 (.node [60, 186, 292, 448, 65031, 65047, 65097] 0 (.node [56, 466, 484, 65031, 65097, 65431] 0 (.node [56, 466, 484, 65031, 65097, 65175, 65463, 65511] 0 (.node [56, 466, 484, 65031, 65097, 65175, 65319, 65517] 0 .leaf .leaf) .leaf) (.node [60, 146, 292, 448, 65031, 65039, 65145] 0 (.node [56, 466, 484, 65031, 65097, 65447] 0 .leaf .leaf) .leaf)) (.node [80, 186, 292, 466, 65031, 65145, 65481] 0 (.node [80, 146, 292, 448, 65031, 65039, 65145] 0 (.node [80, 146, 292, 448, 466, 65031, 65039, 65145] 0 .leaf .leaf) .leaf) (.node [80, 186, 292, 65031, 65481] 0 (.node [80, 186, 292, 65031, 65145, 65481] 0 .leaf .leaf) .leaf))) (.node [146, 292, 316, 448, 65031, 65039, 65145, 65327] 0 (.node [146, 292, 312, 442, 448, 65031, 65047, 65097] 0 (.node [146, 292, 300, 448, 65031, 65039, 65145, 65327] 0 (.node [146, 150, 292, 448, 65031, 65039, 65145] 0 .leaf .leaf) .leaf) (.node [146, 292, 316, 448, 65031, 65039, 65103, 65145] 0 (.node [146, 292, 316, 448, 484, 65031, 65039, 65145] 0 .leaf .leaf) .leaf)) (.node [146, 292, 448, 466, 65031, 65039, 65145, 65319] 0 (.node [146, 292, 448, 452, 65031, 65039, 65145] 0 (.node [146, 292, 316, 448, 65031, 65047, 65145, 65481] 0 .leaf .leaf) .leaf) (.node [146, 292, 448, 466, 65031, 65039, 65145, 65327] 0 .leaf .leaf))))
def b6p74 : Cache := (.node [56, 466, 484, 65031, 65097, 65175, 65319, 65481] 0 b6p72 b6p73)
def b6p75 : Cache := (.node [146, 292, 448, 65031, 65035, 65145] 0 (.node [146, 292, 448, 484, 65031, 65039, 65145, 65327] 0 (.node [146, 292, 448, 484, 65031, 65039, 65145, 65183] 0 (.node [146, 292, 448, 484, 65031, 65039, 65145, 65175] 0 .leaf .leaf) .leaf) (.node [146, 292, 448, 65031, 65035, 65099, 65145] 0 (.node [146, 292, 448, 484, 65031, 65071, 65145] 0 .leaf .leaf) .leaf)) (.node [146, 292, 448, 65031, 65039, 65049, 65145, 65183] 0 (.node [146, 292, 448, 65031, 65039, 65049, 65145] 0 (.node [146, 292, 448, 65031, 65037, 65101, 65145] 0 .leaf .leaf) .leaf) (.node [146, 292, 448, 65031, 65039, 65065, 65145, 65327] 0 (.node [146, 292, 448, 65031, 65039, 65065, 65145] 0 .leaf .leaf) .leaf)))
def b6p76 : Cache := (.node [146, 292, 448, 65031, 65039, 65145, 65183, 65327] 0 (.node [146, 292, 448, 65031, 65039, 65103, 65145, 65327] 0 (.node [146, 292, 448, 65031, 65039, 65103, 65145, 65183] 0 (.node [146, 292, 448, 65031, 65039, 65103, 65145, 65175] 0 .leaf .leaf) .leaf) (.node [146, 292, 448, 65031, 65039, 65145, 65175, 65327] 0 (.node [146, 292, 448, 65031, 65039, 65145, 65149] 0 .leaf .leaf) .leaf)) (.node [146, 292, 448, 65031, 65065, 65069, 65145] 0 (.node [146, 292, 448, 65031, 65047, 65081, 65097, 65211] 0 (.node [146, 292, 448, 65031, 65039, 65145, 65327] 0 .leaf .leaf) .leaf) (.node [146, 292, 448, 65031, 65065, 65081, 65145] 0 (.node [146, 292, 448, 65031, 65065, 65071, 65145] 0 .leaf .leaf) .leaf)))
def b6p77 : Cache := (.node [146, 292, 448, 65031, 65039, 65101, 65145] 0 b6p75 b6p76)
def b6p78 : Cache := (.node [146, 316, 448, 484, 65031, 65039, 65145] 0 (.node [146, 292, 466, 484, 65031, 65039, 65145] 0 (.node [146, 292, 448, 65031, 65071, 65103, 65145] 0 (.node [146, 292, 448, 65031, 65069, 65145, 65149] 0 (.node [146, 292, 448, 65031, 65065, 65145, 65327] 0 .leaf .leaf) .leaf) (.node [146, 292, 448, 65031, 65071, 65145, 65327] 0 (.node [146, 292, 448, 65031, 65071, 65135, 65145] 0 .leaf .leaf) .leaf)) (.node [146, 300, 448, 65031, 65065, 65145] 0 (.node [146, 300, 448, 65031, 65039, 65145, 65327] 0 (.node [146, 300, 448, 65031, 65039, 65145, 65319] 0 .leaf .leaf) .leaf) (.node [146, 312, 484, 65031, 65047, 65097] 0 (.node [146, 300, 448, 65031, 65065, 65145, 65327] 0 .leaf .leaf) .leaf))) (.node [146, 316, 448, 65031, 65057, 65145, 65481] 0 (.node [146, 316, 448, 65031, 65039, 65097, 65145, 65327] 0 (.node [146, 316, 448, 65031, 65039, 65097, 65145, 65319] 0 (.node [146, 316, 448, 484, 65031, 65047, 65097, 65145] 0 .leaf .leaf) .leaf) (.node [146, 316, 448, 65031, 65039, 65145, 65327] 0 (.node [146, 316, 448, 65031, 65039, 65145, 65319] 0 .leaf .leaf) .leaf)) (.node [146, 316, 448, 65031, 65065, 65129] 0 (.node [146, 316, 448, 65031, 65065, 65087, 65129] 0 (.node [146, 316, 448, 65031, 65063, 65145, 65481] 0 .leaf .leaf) .leaf) (.node [146, 448, 484, 65031, 65039, 65145, 65319] 0 .leaf .leaf))))
def b6p79 : Cache := (.node [146, 292, 448, 65031, 65065, 65145] 0 b6p77 b6p78)
def b6p80 : Cache := (.node [146, 292, 448, 466, 65031, 65039, 65145, 65531] 0 b6p74 b6p79)
def b6p81 : Cache := (.node [186, 292, 308, 448, 65031, 65047, 65097, 65119] 0 (.node [186, 272, 316, 484, 65031, 65097] 0 (.node [186, 272, 316, 466, 484, 65031, 65097] 0 (.node [178, 316, 466, 484, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [186, 292, 308, 448, 65031, 65047, 65097, 65103] 0 (.node [186, 292, 308, 448, 65031, 65041, 65097] 0 .leaf .leaf) .leaf)) (.node [186, 292, 312, 448, 65031, 65047, 65097] 0 (.node [186, 292, 308, 448, 65031, 65047, 65097, 65481] 0 (.node [186, 292, 308, 448, 65031, 65047, 65097, 65335] 0 .leaf .leaf) .leaf) (.node [186, 292, 316, 448, 65031, 65041, 65097] 0 (.node [186, 292, 316, 448, 484, 65031, 65047, 65097] 0 .leaf .leaf) .leaf)))
def b6p82 : Cache := (.node [186, 292, 316, 466, 65031, 65103, 65481] 0 (.node [186, 292, 316, 448, 65031, 65047, 65097, 65335] 0 (.node [186, 292, 316, 448, 65031, 65047, 65097, 65119] 0 (.node [186, 292, 316, 448, 65031, 65047, 65097, 65103] 0 .leaf .leaf) .leaf) (.node [186, 292, 316, 448, 65031, 65047, 65097, 65481] 0 (.node [186, 292, 316, 448, 65031, 65047, 65097, 65343] 0 .leaf .leaf) .leaf)) (.node [186, 292, 448, 466, 65031, 65041, 65097, 65145] 0 (.node [186, 292, 448, 464, 65031, 65047, 65097, 65119] 0 (.node [186, 292, 448, 464, 65031, 65047, 65097, 65103] 0 .leaf .leaf) .leaf) (.node [186, 292, 448, 484, 65031, 65041, 65097] 0 (.node [186, 292, 448, 484, 500, 65031, 65047, 65097] 0 .leaf .leaf) .leaf)))
def b6p83 : Cache := (.node [186, 292, 316, 448, 65031, 65041, 65097, 65145] 0 b6p81 b6p82)
def b6p84 : Cache := (.node [186, 292, 448, 65031, 65041, 65047, 65097] 0 (.node [186, 292, 448, 500, 65031, 65047, 65097] 0 (.node [186, 292, 448, 484, 65031, 65047, 65097, 65145] 0 (.node [186, 292, 448, 484, 65031, 65047, 65097, 65113] 0 .leaf .leaf) .leaf) (.node [186, 292, 448, 65025, 65103, 65145, 65175] 0 (.node [186, 292, 448, 65025, 65041, 65103] 0 .leaf .leaf) .leaf)) (.node [186, 292, 448, 65031, 65041, 65081, 65097] 0 (.node [186, 292, 448, 65031, 65041, 65047, 65097, 65145] 0 (.node [186, 292, 448, 65031, 65041, 65047, 65097, 65113] 0 .leaf .leaf) .leaf) (.node [186, 292, 448, 65031, 65041, 65081, 65097, 65171] 0 (.node [186, 292, 448, 65031, 65041, 65081, 65097, 65145] 0 .leaf .leaf) .leaf)))
def b6p85 : Cache := (.node [186, 292, 448, 65031, 65041, 65097, 65145, 65211] 0 (.node [186, 292, 448, 65031, 65041, 65097, 65103, 65145] 0 (.node [186, 292, 448, 65031, 65041, 65097, 65103] 0 (.node [186, 292, 448, 65031, 65041, 65097] 0 .leaf .leaf) .leaf) (.node [186, 292, 448, 65031, 65041, 65097, 65145, 65175] 0 (.node [186, 292, 448, 65031, 65041, 65097, 65145] 0 .leaf .leaf) .leaf)) (.node [186, 292, 448, 65031, 65041, 65103, 65145] 0 (.node [186, 292, 448, 65031, 65041, 65097, 65211] 0 (.node [186, 292, 448, 65031, 65041, 65097, 65145, 65489] 0 .leaf .leaf) .leaf) (.node [186, 292, 448, 65031, 65041, 65103, 65145, 65175] 0 .leaf .leaf)))
def b6p86 : Cache := (.node [186, 292, 448, 65031, 65041, 65081, 65097, 65175] 0 b6p84 b6p85)
def b6p87 : Cache := (.node [186, 292, 448, 484, 65031, 65041, 65097, 65145] 0 b6p83 b6p86)
def b6p88 : Cache := (.node [186, 292, 464, 484, 65031, 65047, 65097] 0 (.node [186, 292, 448, 65031, 65047, 65103, 65113] 0 (.node [186, 292, 448, 65031, 65047, 65081, 65097] 0 (.node [186, 292, 448, 65031, 65041, 65145, 65481] 0 (.node [186, 292, 448, 65031, 65041, 65145, 65175, 65481] 0 .leaf .leaf) .leaf) (.node [186, 292, 448, 65031, 65047, 65097, 65103, 65145] 0 (.node [186, 292, 448, 65031, 65047, 65097, 65103, 65113] 0 .leaf .leaf) .leaf)) (.node [186, 292, 448, 65031, 65047, 65145, 65481] 0 (.node [186, 292, 448, 65031, 65047, 65113, 65481] 0 (.node [186, 292, 448, 65031, 65047, 65103, 65145] 0 .leaf .leaf) .leaf) (.node [186, 292, 448, 65031, 65073, 65097, 65175] 0 (.node [186, 292, 448, 65031, 65073, 65097, 65145, 65175] 0 .leaf .leaf) .leaf))) (.node [186, 292, 466, 65031, 65145, 65243, 65481] 0 (.node [186, 292, 466, 484, 65031, 65103, 65145] 0 (.node [186, 292, 464, 65031, 65113, 65481] 0 (.node [186, 292, 464, 65031, 65047, 65097, 65481] 0 .leaf .leaf) .leaf) (.node [186, 292, 466, 65031, 65113, 65481] 0 (.node [186, 292, 466, 65031, 65103, 65145, 65481] 0 .leaf .leaf) .leaf)) (.node [186, 292, 466, 65031, 65145, 65481, 65531] 0 (.node [186, 292, 466, 65031, 65145, 65319, 65481] 0 (.node [186, 292, 466, 65031, 65145, 65275, 65481] 0 .leaf .leaf) .leaf) (.node [186, 308, 448, 484, 65031, 65047, 65097] 0 .leaf .leaf))))
def b6p89 : Cache := (.node [186, 316, 466, 65031, 65097, 65319, 65481] 0 (.node [186, 316, 448, 65031, 65047, 65097, 65319] 0 (.node [186, 312, 402, 484, 65031, 65097] 0 (.node [186, 308, 466, 484, 65031, 65097] 0 (.node [186, 308, 464, 484, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [186, 316, 448, 484, 65031, 65047, 65097] 0 (.node [186, 312, 466, 484, 65031, 65097] 0 .leaf .leaf) .leaf)) (.node [186, 316, 466, 484, 65031, 65097, 65145] 0 (.node [186, 316, 466, 484, 65031, 65097, 65103] 0 (.node [186, 316, 466, 484, 65031, 65087, 65097] 0 .leaf .leaf) .leaf) (.node [186, 316, 466, 484, 65031, 65097, 65319] 0 (.node [186, 316, 466, 484, 65031, 65097, 65215] 0 .leaf .leaf) .leaf))) (.node [316, 402, 484, 65031, 65097, 65145] 0 (.node [292, 312, 442, 448, 65031, 65047, 65097] 0 (.node [186, 466, 484, 65031, 65097, 65145, 65319] 0 (.node [186, 402, 484, 65031, 65097, 65145] 0 .leaf .leaf) .leaf) (.node [292, 448, 466, 65031, 65039, 65145, 65183] 0 (.node [292, 448, 466, 65031, 65039, 65145, 65175] 0 .leaf .leaf) .leaf)) (.node [402, 442, 484, 65031, 65097, 65145] 0 (.node [316, 466, 484, 65031, 65097, 65145, 65175] 0 (.node [316, 420, 466, 65031, 65097, 65145] 0 .leaf .leaf) .leaf) (.node [420, 444, 466, 65031, 65097, 65145] 0 .leaf .leaf))))
def b6p90 : Cache := (.node [186, 308, 448, 65031, 65047, 65097, 65319] 0 b6p88 b6p89)
def b6p91 : Cache := (.node [186, 292, 448, 65031, 65041, 65103, 65175] 0 b6p87 b6p90)
def b6p92 : Cache := (.node [146, 448, 484, 65031, 65039, 65145, 65327] 0 b6p80 b6p91)
def b6p93 : Cache := (.node [56, 402, 484, 65031, 65097, 65431, 65517] 0 b6p71 b6p92)
def bank6 : Cache := (.node [56, 146, 292, 498, 65031, 65103, 65481] 0 b6p44 b6p93)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
abbrev a6 := pricedAudit minorT minorPairs 5 bank5 hint5
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p0 : b6p0.inspect a6=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p1 : b6p1.inspect a6=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p2 : b6p2.inspect a6=true := by
  simp only [b6p2, Cache.inspect, checkb6p0, checkb6p1, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p3 : b6p3.inspect a6=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p4 : b6p4.inspect a6=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p5 : b6p5.inspect a6=true := by
  simp only [b6p5, Cache.inspect, checkb6p3, checkb6p4, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p6 : b6p6.inspect a6=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p7 : b6p7.inspect a6=true := by
  simp only [b6p7, Cache.inspect, checkb6p5, checkb6p6, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p8 : b6p8.inspect a6=true := by
  simp only [b6p8, Cache.inspect, checkb6p2, checkb6p7, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p9 : b6p9.inspect a6=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p10 : b6p10.inspect a6=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p11 : b6p11.inspect a6=true := by
  simp only [b6p11, Cache.inspect, checkb6p9, checkb6p10, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p12 : b6p12.inspect a6=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p13 : b6p13.inspect a6=true := by
  simp only [b6p13, Cache.inspect, checkb6p11, checkb6p12, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p14 : b6p14.inspect a6=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p15 : b6p15.inspect a6=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p16 : b6p16.inspect a6=true := by
  simp only [b6p16, Cache.inspect, checkb6p14, checkb6p15, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p17 : b6p17.inspect a6=true := by
  simp only [b6p17, Cache.inspect, checkb6p13, checkb6p16, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p18 : b6p18.inspect a6=true := by
  simp only [b6p18, Cache.inspect, checkb6p8, checkb6p17, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p19 : b6p19.inspect a6=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p20 : b6p20.inspect a6=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p21 : b6p21.inspect a6=true := by
  simp only [b6p21, Cache.inspect, checkb6p19, checkb6p20, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p22 : b6p22.inspect a6=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p23 : b6p23.inspect a6=true := by
  simp only [b6p23, Cache.inspect, checkb6p21, checkb6p22, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p24 : b6p24.inspect a6=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p25 : b6p25.inspect a6=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p26 : b6p26.inspect a6=true := by
  simp only [b6p26, Cache.inspect, checkb6p24, checkb6p25, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p27 : b6p27.inspect a6=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p28 : b6p28.inspect a6=true := by
  simp only [b6p28, Cache.inspect, checkb6p26, checkb6p27, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p29 : b6p29.inspect a6=true := by
  simp only [b6p29, Cache.inspect, checkb6p23, checkb6p28, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p30 : b6p30.inspect a6=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p31 : b6p31.inspect a6=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p32 : b6p32.inspect a6=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p33 : b6p33.inspect a6=true := by
  simp only [b6p33, Cache.inspect, checkb6p31, checkb6p32, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p34 : b6p34.inspect a6=true := by
  simp only [b6p34, Cache.inspect, checkb6p30, checkb6p33, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p35 : b6p35.inspect a6=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p36 : b6p36.inspect a6=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p37 : b6p37.inspect a6=true := by
  simp only [b6p37, Cache.inspect, checkb6p35, checkb6p36, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p38 : b6p38.inspect a6=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p39 : b6p39.inspect a6=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p40 : b6p40.inspect a6=true := by
  simp only [b6p40, Cache.inspect, checkb6p38, checkb6p39, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p41 : b6p41.inspect a6=true := by
  simp only [b6p41, Cache.inspect, checkb6p37, checkb6p40, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p42 : b6p42.inspect a6=true := by
  simp only [b6p42, Cache.inspect, checkb6p34, checkb6p41, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p43 : b6p43.inspect a6=true := by
  simp only [b6p43, Cache.inspect, checkb6p29, checkb6p42, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p44 : b6p44.inspect a6=true := by
  simp only [b6p44, Cache.inspect, checkb6p18, checkb6p43, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p45 : b6p45.inspect a6=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p46 : b6p46.inspect a6=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p47 : b6p47.inspect a6=true := by
  simp only [b6p47, Cache.inspect, checkb6p45, checkb6p46, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p48 : b6p48.inspect a6=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p49 : b6p49.inspect a6=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p50 : b6p50.inspect a6=true := by
  simp only [b6p50, Cache.inspect, checkb6p48, checkb6p49, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p51 : b6p51.inspect a6=true := by
  simp only [b6p51, Cache.inspect, checkb6p47, checkb6p50, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p52 : b6p52.inspect a6=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p53 : b6p53.inspect a6=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p54 : b6p54.inspect a6=true := by
  simp only [b6p54, Cache.inspect, checkb6p52, checkb6p53, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p55 : b6p55.inspect a6=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p56 : b6p56.inspect a6=true := by
  simp only [b6p56, Cache.inspect, checkb6p54, checkb6p55, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p57 : b6p57.inspect a6=true := by
  simp only [b6p57, Cache.inspect, checkb6p51, checkb6p56, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p58 : b6p58.inspect a6=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p59 : b6p59.inspect a6=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p60 : b6p60.inspect a6=true := by
  simp only [b6p60, Cache.inspect, checkb6p58, checkb6p59, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p61 : b6p61.inspect a6=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p62 : b6p62.inspect a6=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p63 : b6p63.inspect a6=true := by
  simp only [b6p63, Cache.inspect, checkb6p61, checkb6p62, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p64 : b6p64.inspect a6=true := by
  simp only [b6p64, Cache.inspect, checkb6p60, checkb6p63, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p65 : b6p65.inspect a6=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p66 : b6p66.inspect a6=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p67 : b6p67.inspect a6=true := by
  simp only [b6p67, Cache.inspect, checkb6p65, checkb6p66, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p68 : b6p68.inspect a6=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p69 : b6p69.inspect a6=true := by
  simp only [b6p69, Cache.inspect, checkb6p67, checkb6p68, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p70 : b6p70.inspect a6=true := by
  simp only [b6p70, Cache.inspect, checkb6p64, checkb6p69, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p71 : b6p71.inspect a6=true := by
  simp only [b6p71, Cache.inspect, checkb6p57, checkb6p70, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p72 : b6p72.inspect a6=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p73 : b6p73.inspect a6=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p74 : b6p74.inspect a6=true := by
  simp only [b6p74, Cache.inspect, checkb6p72, checkb6p73, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p75 : b6p75.inspect a6=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p76 : b6p76.inspect a6=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p77 : b6p77.inspect a6=true := by
  simp only [b6p77, Cache.inspect, checkb6p75, checkb6p76, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p78 : b6p78.inspect a6=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p79 : b6p79.inspect a6=true := by
  simp only [b6p79, Cache.inspect, checkb6p77, checkb6p78, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p80 : b6p80.inspect a6=true := by
  simp only [b6p80, Cache.inspect, checkb6p74, checkb6p79, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p81 : b6p81.inspect a6=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p82 : b6p82.inspect a6=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p83 : b6p83.inspect a6=true := by
  simp only [b6p83, Cache.inspect, checkb6p81, checkb6p82, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p84 : b6p84.inspect a6=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p85 : b6p85.inspect a6=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p86 : b6p86.inspect a6=true := by
  simp only [b6p86, Cache.inspect, checkb6p84, checkb6p85, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p87 : b6p87.inspect a6=true := by
  simp only [b6p87, Cache.inspect, checkb6p83, checkb6p86, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p88 : b6p88.inspect a6=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p89 : b6p89.inspect a6=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p90 : b6p90.inspect a6=true := by
  simp only [b6p90, Cache.inspect, checkb6p88, checkb6p89, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p91 : b6p91.inspect a6=true := by
  simp only [b6p91, Cache.inspect, checkb6p87, checkb6p90, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p92 : b6p92.inspect a6=true := by
  simp only [b6p92, Cache.inspect, checkb6p80, checkb6p91, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb6p93 : b6p93.inspect a6=true := by
  simp only [b6p93, Cache.inspect, checkb6p71, checkb6p92, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkbank6 : bank6.inspect a6=true := by
  simp only [bank6, Cache.inspect, checkb6p44, checkb6p93, Bool.and_true] <;> decide +kernel
theorem audit6 : bank6.inspect (pricedAudit minorT minorPairs 5 bank5 hint5)=true := checkbank6
theorem safe6 : knownSafe minorT 6 bank6 :=
  safe_prices minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 5 _ _ _ safe5 audit6
def t7p0 : Blob := (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 28711072033064576) (.data 212762815353759)) (.branch 1 (.data 140749417791488) (.data 32281661449146395))) (.branch 2 (.branch 1 (.data 15218512329361321) (.data 20940413022047872)) (.branch 1 (.data 7318807431987200) (.data 2526418949195392)))) (.branch 4 (.branch 2 (.branch 1 (.data 15389530706903176) (.data 30400054832207293)) (.branch 1 (.data 30601617368420363) (.data 3010408089325696))) (.branch 2 (.branch 1 (.data 33328918073187200) (.data 24277663417896448)) (.branch 1 (.data 118748707084699) (.data 7903564521899675))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 11863491557052303) (.data 10845592391521152)) (.branch 1 (.data 14337631713148989) (.data 15200139287203456))) (.branch 2 (.branch 1 (.data 15398557364256813) (.data 191043366555674)) (.branch 1 (.data 7437902225114270) (.data 1548972018052)))) (.branch 4 (.branch 2 (.branch 1 (.data 21392108550674048) (.data 15296413917483031)) (.branch 1 (.data 9830364948774912) (.data 27634921311460887))) (.branch 2 (.branch 1 (.data 1927635978920) (.data 25333675617845293)) (.branch 1 (.data 111300157905947) (.data 97203699847456))))))
def t7p1 : Blob := (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 18014399382772992) (.data 2027252455050)) (.branch 1 (.data 30457236994349842) (.data 5755519030))) (.branch 2 (.branch 1 (.data 31771488829097768) (.data 1450438775852)) (.branch 1 (.data 177895948408320) (.data 16493000156779181)))) (.branch 4 (.branch 2 (.branch 1 (.data 6311894682880668) (.data 140741077405986)) (.branch 1 (.data 32088147345084305) (.data 15428801186332672))) (.branch 2 (.branch 1 (.data 123605139229467) (.data 12525649946433324)) (.branch 1 (.data 5282814874796339) (.data 32163228553543680))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 29955998933172272) (.data 13757096801865784)) (.branch 1 (.data 9570155193800320) (.data 35017251200204857))) (.branch 2 (.branch 1 (.data 621055811720603) (.data 15399604971372557)) (.branch 1 (.data 33216214332037142) (.data 195060235245111)))) (.branch 4 (.branch 2 (.branch 1 (.data 31593070873299104) (.data 9645294006927360)) (.branch 1 (.data 20877526839086246) (.data 133605159142294))) (.branch 2 (.branch 1 (.data 30097416344573098) (.data 26156453928632370)) (.data 7318353690476969)))))
def t7p2 : Blob := (.branch 32 t7p0 t7p1)
def t7p3 : Blob := (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 34340466321260544) (.data 59041910888192)) (.branch 1 (.data 33355540656821014) (.data 24912475517279930))) (.branch 2 (.branch 1 (.data 59274162077718) (.data 18797258148038272)) (.branch 1 (.data 31729482796635706) (.data 26010057804619136)))) (.branch 4 (.branch 2 (.branch 1 (.data 33310808910043904) (.data 4627203149875245)) (.branch 1 (.data 10842564454285470) (.data 32651866367033357))) (.branch 2 (.branch 1 (.data 13097499115919616) (.data 7318593406508086)) (.branch 1 (.data 32889052472542848) (.data 25435072396001549))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 7450305935659264) (.data 35189203927040)) (.branch 1 (.data 14712569986178237) (.data 25333848227480764))) (.branch 2 (.branch 1 (.data 8598215346003749) (.data 1115886198434)) (.branch 1 (.data 1355531747511574) (.data 5718398407280828)))) (.branch 4 (.branch 2 (.branch 1 (.data 35115695622964265) (.data 5207287114139790)) (.branch 1 (.data 31117910856647808) (.data 30399413986463744))) (.branch 2 (.branch 1 (.data 17030507474978304) (.data 10823592527086093)) (.data 15201269555661056)))))
def t7p4 : Blob := (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 23117243565035520) (.data 270311369621504)) (.branch 1 (.data 9273124033925761) (.data 32850729639140736))) (.branch 2 (.branch 1 (.data 9711624397003834) (.data 30518975943509632)) (.branch 1 (.data 1795342767503) (.data 15401966477772173)))) (.branch 4 (.branch 2 (.branch 1 (.data 18719907055206422) (.data 12424486794463246)) (.branch 1 (.data 28711423399955901) (.data 13067352114039169))) (.branch 2 (.branch 1 (.data 9602186211002669) (.data 53020565962811)) (.branch 1 (.data 24208778891468330) (.data 32330048493505432))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 20426074255530158) (.data 7882128323710875)) (.branch 1 (.data 927712940962) (.data 70379595482683))) (.branch 2 (.branch 1 (.data 2454109980459061) (.data 26498374943916059)) (.branch 1 (.data 88450298551321) (.data 20424528043921445)))) (.branch 4 (.branch 2 (.branch 1 (.data 202454826749952) (.data 57183194586504)) (.branch 1 (.data 10869544596) (.data 16968110131120554))) (.branch 2 (.branch 1 (.data 9059975894679552) (.data 30597669779330715)) (.data 30962247472091056)))))
def t7p5 : Blob := (.branch 31 t7p3 t7p4)
def t7p6 : Blob := (.branch 63 t7p2 t7p5)
def t7p7 : Blob := (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 1790309303936) (.data 25451505727803008)) (.branch 1 (.data 199360611009286) (.data 30399297519042950))) (.branch 2 (.branch 1 (.data 19140581674958884) (.data 20376909477338904)) (.branch 1 (.data 33356887682453139) (.data 27150084437395126)))) (.branch 4 (.branch 2 (.branch 1 (.data 6756120996003844) (.data 6755399441612862)) (.branch 1 (.data 33354788529916932) (.data 14862923306603656))) (.branch 2 (.branch 1 (.data 16439897885774256) (.data 14211943817517184)) (.branch 1 (.data 7516261487923262) (.data 103182383045155))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 12636687138768565) (.data 33848884598328192)) (.branch 1 (.data 2103242342447) (.data 22188153029689985))) (.branch 2 (.branch 1 (.data 10011892256182) (.data 17051226350813214)) (.branch 1 (.data 58142583740728) (.data 15199656046772900)))) (.branch 4 (.branch 2 (.branch 1 (.data 93395702185984) (.data 17702557845767344)) (.branch 1 (.data 17540756764755968) (.data 10190284588467874))) (.branch 2 (.branch 1 (.data 88800932384567) (.data 34473441463632319)) (.branch 1 (.data 24242734427151744) (.data 2880863610493197))))))
def t7p8 : Blob := (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 33825384053084059) (.data 25474597026422192)) (.branch 1 (.data 27584549715018496) (.data 30610403717857283))) (.branch 2 (.branch 1 (.data 446676811830) (.data 21640423307691648)) (.branch 1 (.data 7432699264451346) (.data 27295450812222850)))) (.branch 4 (.branch 2 (.branch 1 (.data 8001987688742934) (.data 1683730829312)) (.branch 1 (.data 255090188340626) (.data 25896332193438742))) (.branch 2 (.branch 1 (.data 12386788760947503) (.data 59236296594176)) (.branch 1 (.data 22660594568396823) (.data 33312006961070720))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 278004708263552) (.data 7551961314820109)) (.branch 1 (.data 23306568403517440) (.data 1927734330658198))) (.branch 2 (.branch 1 (.data 17544907044423808) (.data 15315109543152384)) (.branch 1 (.data 140738897641505) (.data 33835477547089964)))) (.branch 4 (.branch 2 (.branch 1 (.data 7399040556634669) (.data 1793279450523)) (.branch 1 (.data 29838450779756429) (.data 18116900452483072))) (.branch 2 (.branch 1 (.data 13203392558960285) (.data 700870071156767)) (.data 4503610365399053)))))
def t7p9 : Blob := (.branch 32 t7p7 t7p8)
def t7p10 : Blob := (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 19931946919185792) (.data 12654561449869323)) (.branch 1 (.data 565621692438) (.data 25333889050381965))) (.branch 2 (.branch 1 (.data 6755405661734536) (.data 22518451044093462)) (.branch 1 (.data 7358000633217976) (.data 18274930761027585)))) (.branch 4 (.branch 2 (.branch 1 (.data 14118313456042112) (.data 1926798038695936)) (.branch 1 (.data 34367091620446208) (.data 33272533508603904))) (.branch 2 (.branch 1 (.data 23679082440951832) (.data 14740327814565)) (.branch 1 (.data 16384792102699019) (.data 20385951471635759))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 3498519623322115) (.data 15200748321477024)) (.branch 1 (.data 12949134781186192) (.data 12415904344358967))) (.branch 2 (.branch 1 (.data 35430894404771) (.data 15201515979643296)) (.branch 1 (.data 8567915939726491) (.data 25952888052567323)))) (.branch 4 (.branch 2 (.branch 1 (.data 14172364835131446) (.data 17510452336527035)) (.branch 1 (.data 118747348518144) (.data 16023601174384038))) (.branch 2 (.branch 1 (.data 18177139653053847) (.data 18579080463470465)) (.data 5730730615245588)))))
def t7p11 : Blob := (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 21476039071645750) (.data 238629262073485)) (.branch 1 (.data 7467883030384056) (.data 3968084583088186))) (.branch 2 (.branch 1 (.data 216781564496030) (.data 7438100331157120)) (.branch 1 (.data 19713288392672896) (.data 162937369644464)))) (.branch 4 (.branch 2 (.branch 1 (.data 14756480421958029) (.data 32652200327643915)) (.branch 1 (.data 30659895700162203) (.data 16383385754664960))) (.branch 2 (.branch 1 (.data 31666765734089856) (.data 10228031113)) (.branch 1 (.data 215517181188608) (.data 26719926584820096))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 28769137901707192) (.data 12393939401965607)) (.branch 1 (.data 4591560641691648) (.data 20830290796970017))) (.branch 2 (.branch 1 (.data 412317009556) (.data 98685732949560)) (.branch 1 (.data 24397962767948557) (.data 32088147458360863)))) (.branch 4 (.branch 2 (.branch 1 (.data 9253498845679616) (.data 16325995353722514)) (.branch 1 (.data 27774528747707565) (.data 30399684032547234))) (.branch 2 (.branch 1 (.data 202317507708340) (.data 702541941538)) (.data 12949944961697408)))))
def t7p12 : Blob := (.branch 31 t7p10 t7p11)
def t7p13 : Blob := (.branch 63 t7p9 t7p12)
def t7p14 : Blob := (.branch 125 t7p6 t7p13)
def t7p15 : Blob := (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 15384372457084548) (.data 22089165634014495)) (.branch 1 (.data 22519303886751360) (.data 35664205841434253))) (.branch 2 (.branch 1 (.data 29450180847730737) (.data 238456708940091)) (.branch 1 (.data 119022172307480) (.data 16951170815761837)))) (.branch 4 (.branch 2 (.branch 1 (.data 461440554656) (.data 142364599651117)) (.branch 1 (.data 7557164172317824) (.data 7489873275518989))) (.branch 2 (.branch 1 (.data 22075135563407152) (.data 22673423987641767)) (.branch 1 (.data 34480684758210201) (.data 18273883354863379))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 28310229501021848) (.data 26107262914101294)) (.branch 1 (.data 13714165174) (.data 13547460723592960))) (.branch 2 (.branch 1 (.data 12444146836963772) (.data 7555851154574774)) (.branch 1 (.data 29432385724973078) (.data 25398718629223830)))) (.branch 4 (.branch 2 (.branch 1 (.data 1821093513997) (.data 65970698030464)) (.branch 1 (.data 33900142570868365) (.data 2251807118802944))) (.branch 2 (.branch 1 (.data 28403766037299200) (.data 70384644790157)) (.branch 1 (.data 34920867256059533) (.data 140737489047829))))))
def t7p16 : Blob := (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 12949544176191616) (.data 25416318035591480)) (.branch 1 (.data 92359604000512) (.data 1722818926216))) (.branch 2 (.branch 1 (.data 682046722676100) (.data 19140298416324619)) (.branch 1 (.data 23178739445661707) (.data 7592410465797819)))) (.branch 4 (.branch 2 (.branch 1 (.data 2397382025512592) (.data 211566913919531)) (.branch 1 (.data 18169099325277846) (.data 33368678691225646))) (.branch 2 (.branch 1 (.data 2143583915149) (.data 17627373912462215)) (.branch 1 (.data 446788702848) (.data 25367944438171581))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 96760532336697) (.data 10880767146610747)) (.branch 1 (.data 7415862346860160) (.data 25417423453061136))) (.branch 2 (.branch 1 (.data 15258376797691790) (.data 31526949806149019)) (.branch 1 (.data 18014398606313873) (.data 7494614976839696)))) (.branch 4 (.branch 2 (.branch 1 (.data 105561437978656) (.data 11316555120738474)) (.branch 1 (.data 98579432348800) (.data 1244657416019586))) (.branch 2 (.branch 1 (.data 12571660536257305) (.data 7319147039948800)) (.data 30589251056000413)))))
def t7p17 : Blob := (.branch 32 t7p15 t7p16)
def t7p18 : Blob := (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 29414618833881878) (.data 26084813960564794)) (.branch 1 (.data 30409038053527171) (.data 26458657319767192))) (.branch 2 (.branch 1 (.data 12385658509201421) (.data 101612530273024)) (.branch 1 (.data 9807884238148864) (.data 5850780638856832)))) (.branch 4 (.branch 2 (.branch 1 (.data 25906561791477432) (.data 25333851784582797)) (.branch 1 (.data 12386861045864208) (.data 28160863609836544))) (.branch 2 (.branch 1 (.data 4016072817328147) (.data 58205396801971)) (.branch 1 (.data 19140301370118144) (.data 16450256311027328))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 21392866316173355) (.data 1903811369910)) (.branch 1 (.data 248220655697920) (.data 26517680627057543))) (.branch 2 (.branch 1 (.data 37223252843055) (.data 15395028420329472)) (.branch 1 (.data 17077629662715286) (.data 27259103014209165)))) (.branch 4 (.branch 2 (.branch 1 (.data 33271237727755545) (.data 15300822683)) (.branch 1 (.data 6334981792464959) (.data 33394379345813120))) (.branch 2 (.branch 1 (.data 49725917336987) (.data 57292207377179)) (.data 13524935565643282)))))
def t7p19 : Blob := (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 24457541040545058) (.data 17549030213585716)) (.branch 1 (.data 27585658614710272) (.data 19340318900620672))) (.branch 2 (.branch 1 (.data 79170770853814) (.data 28149421841779232)) (.branch 1 (.data 120713055800083) (.data 7320002164628865)))) (.branch 4 (.branch 2 (.branch 1 (.data 15256831937824395) (.data 34902897143783214)) (.branch 1 (.data 15459149324278584) (.data 7318352347283478))) (.branch 2 (.branch 1 (.data 141028212347826) (.data 29414143752933814)) (.branch 1 (.data 28245400673426816) (.data 140737488358331))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 15320079625977871) (.data 25535826582570670)) (.branch 1 (.data 18209699302211642) (.data 29929131217636736))) (.branch 2 (.branch 1 (.data 18054743918645376) (.data 109955783840442)) (.branch 1 (.data 15406361880514944) (.data 29850588300705805)))) (.branch 4 (.branch 2 (.branch 1 (.data 771489924868) (.data 32102938262396672)) (.branch 1 (.data 4732313999510912) (.data 34586928481438464))) (.branch 2 (.branch 1 (.data 15201607250136355) (.data 28151899234868264)) (.data 27123937016858809)))))
def t7p20 : Blob := (.branch 31 t7p18 t7p19)
def t7p21 : Blob := (.branch 63 t7p17 t7p20)
def t7p22 : Blob := (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 94430841801268) (.data 18099657229999762)) (.branch 1 (.data 3500149382) (.data 34463106485469184))) (.branch 2 (.branch 1 (.data 30400474591005594) (.data 11839544729014400)) (.branch 1 (.data 2933671245912832) (.data 35656172923001395)))) (.branch 4 (.branch 2 (.branch 1 (.data 246290651645857) (.data 15469481730818061)) (.branch 1 (.data 11260789388809856) (.data 119620053025408))) (.branch 2 (.branch 1 (.data 15248350987716224) (.data 31527058750721408)) (.branch 1 (.data 2877250215821337) (.data 34340707156102669))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 25405284801892871) (.data 28148047511076922)) (.branch 1 (.data 74942203364992) (.data 28195876182695471))) (.branch 2 (.branch 1 (.data 16890122928790834) (.data 12386720042141759)) (.branch 1 (.data 1928071217159296) (.data 2393471017354928)))) (.branch 4 (.branch 2 (.branch 1 (.data 142764839638035) (.data 7433497803819776)) (.branch 1 (.data 25364362734982051) (.data 215954445868032))) (.branch 2 (.branch 1 (.data 592732749974) (.data 13630315530552977)) (.branch 1 (.data 19140443109449101) (.data 263885011929532))))))
def t7p23 : Blob := (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 22575735436951552) (.data 7586739281461637)) (.branch 1 (.data 26112167745865399) (.data 7518301704066560))) (.branch 2 (.branch 1 (.data 97212390443136) (.data 30422043738609024)) (.branch 1 (.data 109965927235597) (.data 7518082553610293)))) (.branch 4 (.branch 2 (.branch 1 (.data 5854830771834269) (.data 7883330089912863)) (.branch 1 (.data 18814848937284630) (.data 15881800681261884))) (.branch 2 (.branch 1 (.data 7503073896025472) (.data 7460749035462016)) (.branch 1 (.data 1689960204485055) (.data 20874233447972892))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 23842365831741476) (.data 12385666969337856)) (.branch 1 (.data 35021651639255100) (.data 32088879637759543))) (.branch 2 (.branch 1 (.data 18014398509482005) (.data 202323631130299)) (.branch 1 (.data 4504677933030683) (.data 1957268239158021)))) (.branch 4 (.branch 2 (.branch 1 (.data 19378894050263041) (.data 755914246405)) (.branch 1 (.data 18016116523666585) (.data 27197529066640422))) (.branch 2 (.branch 1 (.data 11272193262485504) (.data 26080415932661760)) (.data 215511852748416)))))
def t7p24 : Blob := (.branch 32 t7p22 t7p23)
def t7p25 : Blob := (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 8471772827502230) (.data 237501558034067)) (.branch 1 (.data 58278994611622) (.data 237633138119309))) (.branch 2 (.branch 1 (.data 22788082324036246) (.data 15243636480987136)) (.branch 1 (.data 26458655086067743) (.data 798171942589)))) (.branch 4 (.branch 2 (.branch 1 (.data 13563587109503021) (.data 13198999826423732)) (.branch 1 (.data 16888859210679312) (.data 27490825666572))) (.branch 2 (.branch 1 (.data 18213866725281034) (.data 18657966368491182)) (.branch 1 (.data 10134345241280796) (.data 11260149851734078))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 25906523859324961) (.data 5102842323783479)) (.branch 1 (.data 31714911813677) (.data 7482283244133760))) (.branch 2 (.branch 1 (.data 16327040670551830) (.data 18028969838501280)) (.branch 1 (.data 13704690886481555) (.data 24409167041134634)))) (.branch 4 (.branch 2 (.branch 1 (.data 4623102882136109) (.data 1450356989325)) (.branch 1 (.data 1074266116) (.data 158780109462555))) (.branch 2 (.branch 1 (.data 12384901659625126) (.data 17667365198107311)) (.data 33835446878721299)))))
def t7p26 : Blob := (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 22918044499981) (.data 15293112895472640)) (.branch 1 (.data 28794766422442014) (.data 11351890464))) (.branch 2 (.branch 1 (.data 20465660125709952) (.data 18639161632866365)) (.branch 1 (.data 89584455483440) (.data 12443730122902299)))) (.branch 4 (.branch 2 (.branch 1 (.data 237817246555931) (.data 18163936778787968)) (.branch 1 (.data 31129381852992439) (.data 212874148810112))) (.branch 2 (.branch 1 (.data 31099529625341837) (.data 33276726681492123)) (.branch 1 (.data 41943040) (.data 7565155528167168))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 2040136761352) (.data 190124587540224)) (.branch 1 (.data 25521880278961280) (.data 15199654492766210))) (.branch 2 (.branch 1 (.data 3585816769807800) (.data 58171047756928)) (.branch 1 (.data 18838695919255602) (.data 277087714115619)))) (.branch 4 (.branch 2 (.branch 1 (.data 105794688) (.data 32088147345872565)) (.branch 1 (.data 12530043100830465) (.data 10134131390287488))) (.branch 2 (.branch 1 (.data 5304044176902678) (.data 15200754269605278)) (.data 4505119508923414)))))
def t7p27 : Blob := (.branch 31 t7p25 t7p26)
def t7p28 : Blob := (.branch 63 t7p24 t7p27)
def t7p29 : Blob := (.branch 125 t7p21 t7p28)
def t7p30 : Blob := (.branch 250 t7p14 t7p29)
def t7p31 : Blob := (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 30527677929324544) (.data 17592667171127296)) (.branch 1 (.data 23775839466291232) (.data 12653632701385997))) (.branch 2 (.branch 1 (.data 8445249255425280) (.data 17698830898994)) (.branch 1 (.data 15297505400979501) (.data 15283658411839149)))) (.branch 4 (.branch 2 (.branch 1 (.data 7415831307223044) (.data 10225458239143958)) (.branch 1 (.data 11501832342519860) (.data 9008141039913618))) (.branch 2 (.branch 1 (.data 11919911441924141) (.data 229629925264141)) (.branch 1 (.data 44839545061376) (.data 16384765511843858))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 13022623772890880) (.data 15441541357324194)) (.branch 1 (.data 31099724843762582) (.data 1363409748836409))) (.branch 2 (.branch 1 (.data 4750130813078718) (.data 31582619051229184)) (.branch 1 (.data 5173800579534226) (.data 20976345486597784)))) (.branch 4 (.branch 2 (.branch 1 (.data 1127489044791311) (.data 7881505552685453)) (.branch 1 (.data 15243633502504357) (.data 6853324696371243))) (.branch 2 (.branch 1 (.data 15200026777108480) (.data 24769807641477142)) (.branch 1 (.data 704147003490304) (.data 1134696099168672))))))
def t7p32 : Blob := (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 29415681378664448) (.data 25585033478151053)) (.branch 1 (.data 17570195883363072) (.data 24818295926980661))) (.branch 2 (.branch 1 (.data 7333209713268278) (.data 168752830963200)) (.branch 1 (.data 230250641096878) (.data 15200316463923200)))) (.branch 4 (.branch 2 (.branch 1 (.data 32274867318248887) (.data 25566297884463423)) (.branch 1 (.data 219915867014144) (.data 25896833121255424))) (.branch 2 (.branch 1 (.data 3062670637531798) (.data 29838306036419363)) (.branch 1 (.data 21393816289089936) (.data 18071589220980027))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 1721525971456000) (.data 13529333942012675)) (.branch 1 (.data 25341756113952306) (.data 32349222089645325))) (.branch 2 (.branch 1 (.data 22001506847408) (.data 25570254831437467)) (.branch 1 (.data 7320074662710016) (.data 14742273924126)))) (.branch 4 (.branch 2 (.branch 1 (.data 35022554678920870) (.data 7318692991862302)) (.branch 1 (.data 14192496158444160) (.data 7424664416862243))) (.branch 2 (.branch 1 (.data 10697011457073063) (.data 31120756463978643)) (.data 6874978677669918)))))
def t7p33 : Blob := (.branch 32 t7p31 t7p32)
def t7p34 : Blob := (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 25392018540939706) (.data 6192808730365976)) (.branch 1 (.data 186173463911296) (.data 140749031655200))) (.branch 2 (.branch 1 (.data 27738493841577774) (.data 15200404657150363)) (.branch 1 (.data 25333512454935552) (.data 30401324755984013)))) (.branch 4 (.branch 2 (.branch 1 (.data 12583093250559771) (.data 235138577339520)) (.branch 1 (.data 57630408048668) (.data 34960457515142550))) (.branch 2 (.branch 1 (.data 34459453818849046) (.data 1483138041504)) (.branch 1 (.data 30786365441920) (.data 29938987374923803))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 9064408312323647) (.data 24476553985921805)) (.branch 1 (.data 110034647056431) (.data 15258932260212998))) (.branch 2 (.branch 1 (.data 30976832073669393) (.data 1858943238306)) (.branch 1 (.data 16945823856416409) (.data 33778474796113676)))) (.branch 4 (.branch 2 (.branch 1 (.data 33408883475828144) (.data 39588351442992)) (.branch 1 (.data 11865929783219981) (.data 22660805800099840))) (.branch 2 (.branch 1 (.data 30457399840145408) (.data 74766913035008)) (.data 33453087978949436)))))
def t7p35 : Blob := (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 7518288806939264) (.data 10195119926247432)) (.branch 1 (.data 12429341954890262) (.data 8001421049856034))) (.branch 2 (.branch 1 (.data 31740708919279670) (.data 21616915608930304)) (.branch 1 (.data 19167620961929632) (.data 24347591391566336)))) (.branch 4 (.branch 2 (.branch 1 (.data 7406763010361856) (.data 455535806391)) (.branch 1 (.data 15763354610980785) (.data 8612650206367543))) (.branch 2 (.branch 1 (.data 234037438316550) (.data 1104930670213)) (.branch 1 (.data 23799656712503605) (.data 16541065626619830))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 15860283555711382) (.data 8646559440833920)) (.branch 1 (.data 1218610020748032) (.data 29878060310759089))) (.branch 2 (.branch 1 (.data 1338317820711835) (.data 23082510720409088)) (.branch 1 (.data 6228802208481328) (.data 189116075627928)))) (.branch 4 (.branch 2 (.branch 1 (.data 1268286675226371) (.data 7881299355163648)) (.branch 1 (.data 12579822322636474) (.data 32651626948855836))) (.branch 2 (.branch 1 (.data 5068146013111170) (.data 1107909263360)) (.data 20398151078776206)))))
def t7p36 : Blob := (.branch 31 t7p34 t7p35)
def t7p37 : Blob := (.branch 63 t7p33 t7p36)
def t7p38 : Blob := (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 5714024614545059) (.data 23856344386687104)) (.branch 1 (.data 18183392111693184) (.data 27282915767945216))) (.branch 2 (.branch 1 (.data 9732888471797805) (.data 31525644085511808)) (.branch 1 (.data 14227439888) (.data 15200751318126651)))) (.branch 4 (.branch 2 (.branch 1 (.data 34905033951645696) (.data 67209344)) (.branch 1 (.data 5705022292492288) (.data 1125899909758980))) (.branch 2 (.branch 1 (.data 261580755943456) (.data 40686818690733)) (.branch 1 (.data 14333237982003205) (.data 137893545614336))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 27101732495232429) (.data 12444140533334016)) (.branch 1 (.data 22539988638109696) (.data 4667117669374491))) (.branch 2 (.branch 1 (.data 141665201621122) (.data 15200748254008835)) (.branch 1 (.data 4056235949162500) (.data 518992698636)))) (.branch 4 (.branch 2 (.branch 1 (.data 1149715349553) (.data 831232426382386)) (.branch 1 (.data 17728703486795421) (.data 26489575065128960))) (.branch 2 (.branch 1 (.data 31234926322352148) (.data 167331957737627)) (.branch 1 (.data 14874202454671392) (.data 2375872875316891))))))
def t7p39 : Blob := (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 19189060852369024) (.data 7386319937176476)) (.branch 1 (.data 1384121272704) (.data 19141226254024764))) (.branch 2 (.branch 1 (.data 6312811680497687) (.data 31129384242905479)) (.branch 1 (.data 20266757235343360) (.data 29893972393345171)))) (.branch 4 (.branch 2 (.branch 1 (.data 13155498862673965) (.data 238078734994875)) (.branch 1 (.data 14198240987977088) (.data 118968717887104))) (.branch 2 (.branch 1 (.data 26727890807373838) (.data 12589064540720534)) (.branch 1 (.data 15367705712756410) (.data 1099524259872))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 118753277531136) (.data 29511346041229312)) (.branch 1 (.data 26054480113962395) (.data 202897856086784))) (.branch 2 (.branch 1 (.data 15309599963880621) (.data 26120002529055488)) (.branch 1 (.data 98420518297100) (.data 259490169716737)))) (.branch 4 (.branch 2 (.branch 1 (.data 238496942132654) (.data 16550952050196508)) (.branch 1 (.data 32184907858083899) (.data 21393026014267919))) (.branch 2 (.branch 1 (.data 118963950534678) (.data 92807646023041)) (.data 202385414684680)))))
def t7p40 : Blob := (.branch 32 t7p38 t7p39)
def t7p41 : Blob := (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 96764296172429) (.data 97693622028315)) (.branch 1 (.data 10698228543242246) (.data 30487789762860544))) (.branch 2 (.branch 1 (.data 31160503128559885) (.data 33298228626441219)) (.branch 1 (.data 15199654239010816) (.data 3410149541103260)))) (.branch 4 (.branch 2 (.branch 1 (.data 25386625629164032) (.data 7354571817638579)) (.branch 1 (.data 98455697824512) (.data 24207615723083264))) (.branch 2 (.branch 1 (.data 7495374298152960) (.data 137030194267787)) (.branch 1 (.data 21449276641837056) (.data 15200513150681110))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 61572722458673) (.data 26388280102272)) (.branch 1 (.data 24906278336058553) (.data 19219477749602304))) (.branch 2 (.branch 1 (.data 28200274277876352) (.data 15305214016327058)) (.branch 1 (.data 15258832672392500) (.data 24853363787956258)))) (.branch 4 (.branch 2 (.branch 1 (.data 931202666030) (.data 233371343650863)) (.branch 1 (.data 15200786443371030) (.data 7349994797926403))) (.branch 2 (.branch 1 (.data 8444902204391448) (.data 6192449521270787)) (.data 793766514071)))))
def t7p42 : Blob := (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 33857261606947510) (.data 940421678767)) (.branch 1 (.data 164583214530618) (.data 19796537508890551))) (.branch 2 (.branch 1 (.data 6190799789) (.data 1337569586283451)) (.branch 1 (.data 12587731759403776) (.data 16384578736723968)))) (.branch 4 (.branch 2 (.branch 1 (.data 13210067402797) (.data 15200819712647100)) (.branch 1 (.data 25606877167861813) (.data 57638289231754))) (.branch 2 (.branch 1 (.data 13607949746389888) (.data 18058384611743763)) (.branch 1 (.data 34015179030052923) (.data 6813091143081088))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 191146552725659) (.data 32651241189196827)) (.branch 1 (.data 8681759147302700) (.data 12504196092186683))) (.branch 2 (.branch 1 (.data 20947895801040284) (.data 197917999366144)) (.branch 1 (.data 21393729313052832) (.data 32757629495494016)))) (.branch 4 (.branch 2 (.branch 1 (.data 28244254721579296) (.data 242655768450304)) (.branch 1 (.data 31165659887126171) (.data 15305214032871454))) (.branch 2 (.branch 1 (.data 15437638785834368) (.data 21394140241592347)) (.data 33214047361701637)))))
def t7p43 : Blob := (.branch 31 t7p41 t7p42)
def t7p44 : Blob := (.branch 63 t7p40 t7p43)
def t7p45 : Blob := (.branch 125 t7p37 t7p44)
def t7p46 : Blob := (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 12500313336447008) (.data 3610796311678221)) (.branch 1 (.data 18212417288800315) (.data 8444806622087936))) (.branch 2 (.branch 1 (.data 35677893415668266) (.data 48763784627862)) (.branch 1 (.data 127557152279949) (.data 9798864282325019)))) (.branch 4 (.branch 2 (.branch 1 (.data 57187320648704) (.data 25399268404321024)) (.branch 1 (.data 25447382192018977) (.data 25993562982731910))) (.branch 2 (.branch 1 (.data 11505908203749377) (.data 762105036842)) (.branch 1 (.data 19199637685373696) (.data 2814756746428458))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 259484874539021) (.data 59215519876785)) (.branch 1 (.data 30074305094321837) (.data 21392098286927894))) (.branch 2 (.branch 1 (.data 33453448279048192) (.data 31221742708676224)) (.branch 1 (.data 15354416880637824) (.data 18740085089075213)))) (.branch 4 (.branch 2 (.branch 1 (.data 131948744214176) (.data 7318352952066057)) (.branch 1 (.data 12522179334198912) (.data 28711035288867119))) (.branch 2 (.branch 1 (.data 19140745120356352) (.data 26718134020866070)) (.branch 1 (.data 21001599895752064) (.data 15318410876076043))))))
def t7p47 : Blob := (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 28829204936179757) (.data 57174628306329)) (.branch 1 (.data 7483253971746816) (.data 18595912797601))) (.branch 2 (.branch 1 (.data 9808331026040064) (.data 4503599627601325)) (.branch 1 (.data 7468921122718208) (.data 57181914205618)))) (.branch 4 (.branch 2 (.branch 1 (.data 24888551917964685) (.data 145139830147840)) (.branch 1 (.data 25457989180169478) (.data 57174661480456))) (.branch 2 (.branch 1 (.data 15346794054259072) (.data 29332633827674799)) (.branch 1 (.data 447751127808) (.data 149980258191008))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 93370028393088) (.data 65986535395342)) (.branch 1 (.data 6284815840084141) (.data 7366740907180042))) (.branch 2 (.branch 1 (.data 31103927972272000) (.data 19194415809563392)) (.branch 1 (.data 34480691626590253) (.data 250694607340160)))) (.branch 4 (.branch 2 (.branch 1 (.data 16893036772904976) (.data 2327123340361741)) (.branch 1 (.data 11324976265609216) (.data 1688849988556600))) (.branch 2 (.branch 1 (.data 34398839830400519) (.data 198126841577472)) (.data 197927931102976)))))
def t7p48 : Blob := (.branch 32 t7p46 t7p47)
def t7p49 : Blob := (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 11821949021996709) (.data 162727835075893)) (.branch 1 (.data 15477275526956713) (.data 15763394116196251))) (.branch 2 (.branch 1 (.data 7425804997230614) (.data 17007252837763840)) (.branch 1 (.data 115289393991056) (.data 93123038412800)))) (.branch 4 (.branch 2 (.branch 1 (.data 23080948190937101) (.data 142111901007872)) (.branch 1 (.data 171529843595181) (.data 141233855862572))) (.branch 2 (.branch 1 (.data 27123921394667520) (.data 7555847524046227)) (.branch 1 (.data 21392555422157952) (.data 13031868482438686))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 26616981042757676) (.data 212941794630272)) (.branch 1 (.data 141430588709632) (.data 2873142574170134))) (.branch 2 (.branch 1 (.data 10755397030256004) (.data 27778066328264086)) (.branch 1 (.data 19822002932027430) (.data 7403839960320128)))) (.branch 4 (.branch 2 (.branch 1 (.data 197913762693120) (.data 237510349573394)) (.branch 1 (.data 30400096674093473) (.data 6392532149731380))) (.branch 2 (.branch 1 (.data 88729840959547) (.data 3606844815707136)) (.data 25411912758152749)))))
def t7p50 : Blob := (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 119210625867053) (.data 12455886253670449)) (.branch 1 (.data 6909341366616102) (.data 29836351104879003))) (.branch 2 (.branch 1 (.data 12623668018741270) (.data 167138746908713)) (.branch 1 (.data 30399718423003182) (.data 118749250358718)))) (.branch 4 (.branch 2 (.branch 1 (.data 27141109525007148) (.data 2415919122)) (.branch 1 (.data 19203417255821328) (.data 18775260658666936))) (.branch 2 (.branch 1 (.data 30456474549354523) (.data 259553529348118)) (.branch 1 (.data 22223337879191574) (.data 4514048777912354))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 11259042656061184) (.data 1686146531328)) (.branch 1 (.data 18015535346437504) (.data 18262578990630528))) (.branch 2 (.branch 1 (.data 18577807326052866) (.data 6193961383530412)) (.branch 1 (.data 2908211745603597) (.data 186793341976627)))) (.branch 4 (.branch 2 (.branch 1 (.data 12534439055722136) (.data 13480757901)) (.branch 1 (.data 270308061747970) (.data 243541838579085))) (.branch 2 (.branch 1 (.data 28711547260586760) (.data 197920005734434)) (.data 12609206448786850)))))
def t7p51 : Blob := (.branch 31 t7p49 t7p50)
def t7p52 : Blob := (.branch 63 t7p48 t7p51)
def t7p53 : Blob := (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 9694751106960817) (.data 24208473460265660)) (.branch 1 (.data 36387053553590) (.data 18133220122116104))) (.branch 2 (.branch 1 (.data 7319655122010112) (.data 7438196698776965)) (.branch 1 (.data 32901963180777135) (.data 7443521938131886)))) (.branch 4 (.branch 2 (.branch 1 (.data 96769103790120) (.data 28195882625499168)) (.branch 1 (.data 21055078857726720) (.data 9593998356693022))) (.branch 2 (.branch 1 (.data 105971958090368) (.data 242729059616175)) (.branch 1 (.data 5067901736763776) (.data 16529722287348915))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 12589167666747168) (.data 106446476117779)) (.branch 1 (.data 2253728254085645) (.data 4760576178667536))) (.branch 2 (.branch 1 (.data 171534310446720) (.data 23732788115295675)) (.branch 1 (.data 58941023404083) (.data 683038397352629)))) (.branch 4 (.branch 2 (.branch 1 (.data 27080356943515154) (.data 20354296732401723)) (.branch 1 (.data 15262051420064820) (.data 15199650622161280))) (.branch 2 (.branch 1 (.data 30435241318258306) (.data 12439543401791531)) (.data 18115897176922041)))))
def t7p54 : Blob := (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 23080955338245805) (.data 19281488546023062)) (.branch 1 (.data 31152093583496214) (.data 7938933891743765))) (.branch 2 (.branch 1 (.data 32089084990392885) (.data 28917155861282860)) (.branch 1 (.data 97008392311561) (.data 68816389550)))) (.branch 4 (.branch 2 (.branch 1 (.data 97512938178192) (.data 84537651429416)) (.branch 1 (.data 12460290191313837) (.data 16945986010611725))) (.branch 2 (.branch 1 (.data 21506451042211841) (.data 7437546816536576)) (.branch 1 (.data 7345500835549971) (.data 27136878713472685))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 199836303574400) (.data 1477590828187)) (.branch 1 (.data 118762099966001) (.data 29330572214747136))) (.branch 2 (.branch 1 (.data 58730580725504) (.data 15241125063294976)) (.branch 1 (.data 29977531698745472) (.data 17090808810111018)))) (.branch 4 (.branch 2 (.branch 1 (.data 22583977961373731) (.data 34499048945745971)) (.branch 1 (.data 1924273636992) (.data 14636711950729267))) (.branch 2 (.branch 1 (.data 54811567325703) (.data 13145769643083298)) (.data 233108822360347)))))
def t7p55 : Blob := (.branch 31 t7p53 t7p54)
def t7p56 : Blob := (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 10191004206735291) (.data 25455898307280918)) (.branch 1 (.data 7961494998599044) (.data 29473168716517914))) (.branch 2 (.branch 1 (.data 446677536128) (.data 96757080428576)) (.branch 1 (.data 140946899471522) (.data 33216211979209219)))) (.branch 4 (.branch 2 (.branch 1 (.data 15410755002390171) (.data 3940651886444672)) (.branch 1 (.data 32652643581034496) (.data 1718110650496))) (.branch 2 (.branch 1 (.data 31827112762112) (.data 120608404822912)) (.branch 1 (.data 1893306732544) (.data 32734662112100774))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 35110511544634760) (.data 25332754476924988)) (.branch 1 (.data 5068352662539805) (.data 10368154152730683))) (.branch 2 (.branch 1 (.data 16445223746016953) (.data 19823610561265664)) (.branch 1 (.data 3378643809001019) (.data 7556475648327691)))) (.branch 4 (.branch 2 (.branch 1 (.data 8080121732828731) (.data 123398510348928)) (.branch 1 (.data 29991390214127616) (.data 15227595346709632))) (.branch 2 (.branch 1 (.data 30399310418722879) (.data 12582814604869650)) (.data 35040176623770144)))))
def t7p57 : Blob := (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 221870859754368) (.data 22777944399384609)) (.branch 1 (.data 76416075911203) (.data 32290469631575424))) (.branch 2 (.branch 1 (.data 4059400487108655) (.data 3655601285433984)) (.branch 1 (.data 208579718028701) (.data 16446020391534592)))) (.branch 4 (.branch 2 (.branch 1 (.data 15423961194250240) (.data 33873754229491246)) (.branch 1 (.data 32340459581868288) (.data 7319770605276704))) (.branch 2 (.branch 1 (.data 3940890220088576) (.data 30598599268322048)) (.branch 1 (.data 18271374992738741) (.data 18155147540561920))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 27858440052116274) (.data 15314685249507500)) (.branch 1 (.data 7562343896747648) (.data 13568161716640686))) (.branch 2 (.branch 1 (.data 7366731502716214) (.data 6439681283588096)) (.branch 1 (.data 7331545170214916) (.data 194447788737462)))) (.branch 4 (.branch 2 (.branch 1 (.data 7595873029069056) (.data 19140301683937673)) (.branch 1 (.data 7415724930980260) (.data 7332643056126772))) (.branch 2 (.branch 1 (.data 7508261645403776) (.data 18577627663047181)) (.data 32881831091473845)))))
def t7p58 : Blob := (.branch 31 t7p56 t7p57)
def t7p59 : Blob := (.branch 62 t7p55 t7p58)
def t7p60 : Blob := (.branch 125 t7p52 t7p59)
def t7p61 : Blob := (.branch 250 t7p45 t7p60)
def t7p62 : Blob := (.branch 500 t7p30 t7p61)
def t7p63 : Blob := (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 57174604650411) (.data 18045840728440893)) (.branch 1 (.data 2280163029762075) (.data 25333615253263932))) (.branch 2 (.branch 1 (.data 19730088244085552) (.data 15341157177365530)) (.branch 1 (.data 20527418051657728) (.data 1993727591808)))) (.branch 4 (.branch 2 (.branch 1 (.data 756034519049) (.data 133465303419562)) (.branch 1 (.data 25333435155677184) (.data 173383079739906))) (.branch 2 (.branch 1 (.data 11811504128) (.data 23863808987075328)) (.branch 1 (.data 44641890961846) (.data 247390653128064))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 29533644456641920) (.data 32145850256331904)) (.branch 1 (.data 240623034123) (.data 12385311338709024))) (.branch 2 (.branch 1 (.data 7412255998496315) (.data 8463768397201467)) (.branch 1 (.data 22717986310541339) (.data 33952926384783405)))) (.branch 4 (.branch 2 (.branch 1 (.data 25895951825272847) (.data 28989422949107584)) (.branch 1 (.data 1939538512413184) (.data 18014412200135053))) (.branch 2 (.branch 1 (.data 12526777371394061) (.data 35191888289593)) (.branch 1 (.data 7429331444424070) (.data 198118252269214))))))
def t7p64 : Blob := (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 9817340950609980) (.data 22519858126919341)) (.branch 1 (.data 30496517089480973) (.data 27197561270130847))) (.branch 2 (.branch 1 (.data 33214054623561773) (.data 83570243589782)) (.branch 1 (.data 18647725650415263) (.data 16445223724941339)))) (.branch 4 (.branch 2 (.branch 1 (.data 16422314021226112) (.data 34966299956399536)) (.branch 1 (.data 11844660809647669) (.data 15201304012656000))) (.branch 2 (.branch 1 (.data 1149737061805) (.data 943371278253)) (.branch 1 (.data 27637340753107072) (.data 457741847984))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 67223549332864) (.data 5103156185746838)) (.branch 1 (.data 11299979268) (.data 35043852863981755))) (.branch 2 (.branch 1 (.data 12596464591044622) (.data 5631045848941312)) (.branch 1 (.data 5903524361666573) (.data 128929281610112)))) (.branch 4 (.branch 2 (.branch 1 (.data 7377035949706129) (.data 25334407640681622)) (.branch 1 (.data 119208440941985) (.data 95372971))) (.branch 2 (.branch 1 (.data 13541585224468640) (.data 18141953402031645)) (.data 12074802336940095)))))
def t7p65 : Blob := (.branch 32 t7p63 t7p64)
def t7p66 : Blob := (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 7516267496703673) (.data 419577643061)) (.branch 1 (.data 5207287115284511) (.data 15437352155661736))) (.branch 2 (.branch 1 (.data 229454379702427) (.data 34537859251703168)) (.branch 1 (.data 33285531398573456) (.data 2513186155397157)))) (.branch 4 (.branch 2 (.branch 1 (.data 32681883655475639) (.data 1126659351560208)) (.branch 1 (.data 20267126036611072) (.data 32681888785620096))) (.branch 2 (.branch 1 (.data 24259624658879914) (.data 26517685122843008)) (.branch 1 (.data 28790206620502438) (.data 7319895629809152))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 22608055011115061) (.data 4710758084872960)) (.branch 1 (.data 197917250325533) (.data 1858002927945760))) (.branch 2 (.branch 1 (.data 30401340574875661) (.data 22096232932136064)) (.branch 1 (.data 14337877637021732) (.data 19141569740259379)))) (.branch 4 (.branch 2 (.branch 1 (.data 12989974432) (.data 27021597764439424)) (.branch 1 (.data 449630132998) (.data 11528207645806001))) (.branch 2 (.branch 1 (.data 7881313579910552) (.data 171730045763611)) (.data 33825391061763354)))))
def t7p67 : Blob := (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 118760946108312) (.data 30964140445450259)) (.branch 1 (.data 118861073350660) (.data 140751984319643))) (.branch 2 (.branch 1 (.data 31794406007247108) (.data 15305201938483995)) (.branch 1 (.data 17451929592614832) (.data 65974187543988)))) (.branch 4 (.branch 2 (.branch 1 (.data 5832753061217950) (.data 7368755130875954)) (.branch 1 (.data 1690300513426560) (.data 118850341699640))) (.branch 2 (.branch 1 (.data 23714270009741824) (.data 118750861563392)) (.branch 1 (.data 20830150346592256) (.data 29275091781124640))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 97523767433984) (.data 120301012877578)) (.branch 1 (.data 15274458506252810) (.data 199018982934400))) (.branch 2 (.branch 1 (.data 1374488395802) (.data 19259060798886683)) (.branch 1 (.data 23759724772596352) (.data 199016515010582)))) (.branch 4 (.branch 2 (.branch 1 (.data 13511261222338588) (.data 33332794508541952)) (.branch 1 (.data 28305834708566696) (.data 1168240263227))) (.branch 2 (.branch 1 (.data 14638726060328232) (.data 25438310469992448)) (.data 33798996357619616)))))
def t7p68 : Blob := (.branch 31 t7p66 t7p67)
def t7p69 : Blob := (.branch 63 t7p65 t7p68)
def t7p70 : Blob := (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 1210207919872) (.data 97862241229748)) (.branch 1 (.data 563260533604352) (.data 255264993312822))) (.branch 2 (.branch 1 (.data 259931487862837) (.data 709982546821120)) (.branch 1 (.data 9007206531861901) (.data 24255226565477043)))) (.branch 4 (.branch 2 (.branch 1 (.data 20266201878056351) (.data 206715502986880)) (.branch 1 (.data 9834035612385321) (.data 248386549421571))) (.branch 2 (.branch 1 (.data 35043648912328832) (.data 154875447334528)) (.branch 1 (.data 7319345883861005) (.data 4575344103260205))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 25601044042204288) (.data 32286059553757595)) (.branch 1 (.data 25897245119881116) (.data 118794768925483))) (.branch 2 (.branch 1 (.data 110481389914923) (.data 61572708419597)) (.branch 1 (.data 35563978479058982) (.data 937448767544)))) (.branch 4 (.branch 2 (.branch 1 (.data 28710447673088256) (.data 32089125897110144)) (.branch 1 (.data 16549856873549056) (.data 15375685869620608))) (.branch 2 (.branch 1 (.data 27079222568767104) (.data 34537862741803008)) (.branch 1 (.data 225059551790732) (.data 145597830165))))))
def t7p71 : Blob := (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 30637176184326580) (.data 27220450467712544)) (.branch 1 (.data 198977245598349) (.data 39596914940079))) (.branch 2 (.branch 1 (.data 25426106366623744) (.data 9007214834584347)) (.branch 1 (.data 18089165357173530) (.data 12575462759695784)))) (.branch 4 (.branch 2 (.branch 1 (.data 12631947666791296) (.data 15803289314530082)) (.branch 1 (.data 211113512191671) (.data 13666654714303232))) (.branch 2 (.branch 1 (.data 18014399887840941) (.data 15199723963062156)) (.branch 1 (.data 19202386531319860) (.data 35722973883351040))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 33354788295023366) (.data 7247757356)) (.branch 1 (.data 15358428594491008) (.data 98521249054720))) (.branch 2 (.branch 1 (.data 8541076117964416) (.data 2309940018971319)) (.branch 1 (.data 29983629235215285) (.data 103016449444352)))) (.branch 4 (.branch 2 (.branch 1 (.data 635018968268809) (.data 5067931264663552)) (.branch 1 (.data 343710714624) (.data 16554258077843469))) (.branch 2 (.branch 1 (.data 564049539259666) (.data 25895701398161441)) (.data 30399996841775111)))))
def t7p72 : Blob := (.branch 32 t7p70 t7p71)
def t7p73 : Blob := (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 2147273934464) (.data 5153988411403)) (.branch 1 (.data 7437103898920616) (.data 18128756363249933))) (.branch 2 (.branch 1 (.data 14163460620335) (.data 8554925621693863)) (.branch 1 (.data 11822395755791744) (.data 14272570197872004)))) (.branch 4 (.branch 2 (.branch 1 (.data 1125916924002576) (.data 35523031917412352)) (.branch 1 (.data 1940092916643) (.data 7505163298802451))) (.branch 2 (.branch 1 (.data 8712112956) (.data 184786719571983)) (.branch 1 (.data 28147497722183680) (.data 1546240740266))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 207477608242861) (.data 9570166119598361)) (.branch 1 (.data 279247499297466) (.data 35000100913512502))) (.branch 2 (.branch 1 (.data 34903427329054081) (.data 18133156293623870)) (.branch 1 (.data 14251577393025792) (.data 11821949105950368)))) (.branch 4 (.branch 2 (.branch 1 (.data 12384907597021184) (.data 33333550526961037)) (.branch 1 (.data 19703710940880256) (.data 29955110732169245))) (.branch 2 (.branch 1 (.data 154069092011648) (.data 34014499769975195)) (.data 34055935467180960)))))
def t7p74 : Blob := (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 25530660056259368) (.data 220466040456845)) (.branch 1 (.data 25552856736072763) (.data 22748208432267400))) (.branch 2 (.branch 1 (.data 6381580078384191) (.data 30456755910220857)) (.branch 1 (.data 58136677326221) (.data 72189927800832)))) (.branch 4 (.branch 2 (.branch 1 (.data 1826122987952041) (.data 7375676739115288)) (.branch 1 (.data 24844580653170710) (.data 12385838844070656))) (.branch 2 (.branch 1 (.data 37952159766) (.data 27149141140997918)) (.branch 1 (.data 18024744591638528) (.data 207514834796600))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 26640522620116618) (.data 277458435872309)) (.branch 1 (.data 28237599487508520) (.data 18062777021112118))) (.branch 2 (.branch 1 (.data 32824305123343) (.data 7565877017219476)) (.branch 1 (.data 14074195525504387) (.data 287808999303)))) (.branch 4 (.branch 2 (.branch 1 (.data 10372622791904537) (.data 30519123973161003)) (.branch 1 (.data 208783582969897) (.data 12565978287017344))) (.branch 2 (.branch 1 (.data 120444573371136) (.data 25404707963896606)) (.data 1126827647828150)))))
def t7p75 : Blob := (.branch 31 t7p73 t7p74)
def t7p76 : Blob := (.branch 63 t7p72 t7p75)
def t7p77 : Blob := (.branch 125 t7p69 t7p76)
def t7p78 : Blob := (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 25535332921378743) (.data 62053688020258)) (.branch 1 (.data 10172956521405312) (.data 30519734810921600))) (.branch 2 (.branch 1 (.data 35006081017053998) (.data 4694582087305754)) (.branch 1 (.data 58999965746048) (.data 257020316274073)))) (.branch 4 (.branch 2 (.branch 1 (.data 33408661414545024) (.data 21392110335426562)) (.branch 1 (.data 7565092642102569) (.data 149808547364885))) (.branch 2 (.branch 1 (.data 4560790875410816) (.data 41303916218797)) (.branch 1 (.data 21392098255182354) (.data 15201718197555235))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 9038913293419170) (.data 7564758693713792)) (.branch 1 (.data 7375533469864069) (.data 18163948027330560))) (.branch 2 (.branch 1 (.data 12976308028408704) (.data 185645790134272)) (.branch 1 (.data 29274441817001997) (.data 12578429127884863)))) (.branch 4 (.branch 2 (.branch 1 (.data 6192896164446216) (.data 16924441118244912)) (.branch 1 (.data 24326425839353898) (.data 11259389105719821))) (.branch 2 (.branch 1 (.data 30001082934023981) (.data 25338728981466510)) (.branch 1 (.data 820170568536878) (.data 12099038050524588))))))
def t7p79 : Blob := (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 22194295847919387) (.data 119336516541709)) (.branch 1 (.data 10706059987735840) (.data 41266127754912))) (.branch 2 (.branch 1 (.data 18155317261339008) (.data 19704188186232448)) (.branch 1 (.data 7494374380394368) (.data 352286277645)))) (.branch 4 (.branch 2 (.branch 1 (.data 5686674239766560) (.data 14778539279537835)) (.branch 1 (.data 564049488464640) (.data 6320589333602093))) (.branch 2 (.branch 1 (.data 58801592307112) (.data 33342595421700096)) (.branch 1 (.data 31527239183189773) (.data 199983877849088))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 13520225568757376) (.data 25389931098540853)) (.branch 1 (.data 15925334566242224) (.data 94588448))) (.branch 2 (.branch 1 (.data 193514046491392) (.data 7417217947797176)) (.branch 1 (.data 5134213055874195) (.data 67212065687424)))) (.branch 4 (.branch 2 (.branch 1 (.data 1347765570129311) (.data 14562623488)) (.branch 1 (.data 22796084986302477) (.data 11827001823088059))) (.branch 2 (.branch 1 (.data 19245857484823200) (.data 15399416261598848)) (.data 7318525219969048)))))
def t7p80 : Blob := (.branch 32 t7p78 t7p79)
def t7p81 : Blob := (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 30572826256690582) (.data 19150335755521422)) (.branch 1 (.data 74774038446080) (.data 1702731195256960))) (.branch 2 (.branch 1 (.data 15199906266357156) (.data 33777035703146530)) (.branch 1 (.data 25473806753596928) (.data 33237076598325280)))) (.branch 4 (.branch 2 (.branch 1 (.data 141188254406400) (.data 18218014436491685)) (.branch 1 (.data 15397676884164608) (.data 14638865332162102))) (.branch 2 (.branch 1 (.data 27023324090386304) (.data 19848737007308206)) (.branch 1 (.data 29538979391717427) (.data 22519864369498552))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 57861887643906) (.data 790306422821)) (.branch 1 (.data 162727790337553) (.data 3940649709898248))) (.branch 2 (.branch 1 (.data 664693276680) (.data 30401370418906005)) (.branch 1 (.data 217187906228271) (.data 12584188975153165)))) (.branch 4 (.branch 2 (.branch 1 (.data 1935600926563328) (.data 7411811439640637)) (.branch 1 (.data 25607460014264991) (.data 455268632219))) (.branch 2 (.branch 1 (.data 483758441244) (.data 21393063893221403)) (.data 832914417778733)))))
def t7p82 : Blob := (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 32652035480882239) (.data 29273468835727753)) (.branch 1 (.data 693767243558) (.data 120156005073566))) (.branch 2 (.branch 1 (.data 14637325049403405) (.data 34903824825703168)) (.branch 1 (.data 31728437985955332) (.data 25334534637617175)))) (.branch 4 (.branch 2 (.branch 1 (.data 119408708034198) (.data 26458647868444672)) (.branch 1 (.data 26557026282770816) (.data 7375540986136324))) (.branch 2 (.branch 1 (.data 221207996307085) (.data 830278090880)) (.branch 1 (.data 96757050507928) (.data 19146758090049280))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 8446289956050312) (.data 142192146388608)) (.branch 1 (.data 114349303841078) (.data 1126663174475541))) (.branch 2 (.branch 1 (.data 34340153384766860) (.data 10895725634256896)) (.branch 1 (.data 10801753119263500) (.data 34960080843571213)))) (.branch 4 (.branch 2 (.branch 1 (.data 568997267849224) (.data 27119162067998734)) (.branch 1 (.data 30537526712421142) (.data 22154621176775552))) (.branch 2 (.branch 1 (.data 34469044503450410) (.data 57174604647102)) (.data 278623118426137)))))
def t7p83 : Blob := (.branch 31 t7p81 t7p82)
def t7p84 : Blob := (.branch 63 t7p80 t7p83)
def t7p85 : Blob := (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 13609414821331734) (.data 21559498902734493)) (.branch 1 (.data 15438723837804544) (.data 18014639080934558))) (.branch 2 (.branch 1 (.data 32228899865823744) (.data 24206854763401250)) (.branch 1 (.data 19704897727365156) (.data 7320045204020918)))) (.branch 4 (.branch 2 (.branch 1 (.data 11454377189654528) (.data 30000384419139647)) (.branch 1 (.data 15368153207406651) (.data 6989561063022464))) (.branch 2 (.branch 1 (.data 666549174804) (.data 29894462253564315)) (.branch 1 (.data 18723964150874112) (.data 10933997045923859))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 256186277134384) (.data 18152777255927828)) (.branch 1 (.data 197912093429888) (.data 27135947001500456))) (.branch 2 (.branch 1 (.data 7438952208762514) (.data 14857903266560)) (.branch 1 (.data 30962419360603817) (.data 151230150167968)))) (.branch 4 (.branch 2 (.branch 1 (.data 9677017447239042) (.data 17007933053279104)) (.branch 1 (.data 107590542409741) (.data 7319322473008146))) (.branch 2 (.branch 1 (.data 13503660076) (.data 164222101520406)) (.branch 1 (.data 15762599857621660) (.data 29273398150648609))))))
def t7p86 : Blob := (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 19140753796694029) (.data 53606829606912)) (.branch 1 (.data 31696727652384768) (.data 7335941637590436))) (.branch 2 (.branch 1 (.data 17548961588807854) (.data 30962262275659396)) (.branch 1 (.data 28424582688724608) (.data 59273625787776)))) (.branch 4 (.branch 2 (.branch 1 (.data 563581360690198) (.data 239495184121856)) (.branch 1 (.data 208264156102704) (.data 33214494039758519))) (.branch 2 (.branch 1 (.data 30400412566290464) (.data 1390415880)) (.branch 1 (.data 16889569750286336) (.data 16985705010118709))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 7320218511003401) (.data 120097218691088)) (.branch 1 (.data 18814843087749174) (.data 26045231566864416))) (.branch 2 (.branch 1 (.data 251666562240556) (.data 26578950751425163)) (.branch 1 (.data 22518006754050091) (.data 23222376799932467)))) (.branch 4 (.branch 2 (.branch 1 (.data 761866474911) (.data 26635028194856982)) (.branch 1 (.data 237528871780383) (.data 34903042966947106))) (.branch 2 (.branch 1 (.data 11997874397386112) (.data 2816124156679936)) (.data 18722843701283250)))))
def t7p87 : Blob := (.branch 32 t7p85 t7p86)
def t7p88 : Blob := (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 83631603947807) (.data 212663724851712)) (.branch 1 (.data 2331660167417019) (.data 15423960724897792))) (.branch 2 (.branch 1 (.data 29354417840980003) (.data 57632076269572)) (.branch 1 (.data 57181173596557) (.data 7415557978587190)))) (.branch 4 (.branch 2 (.branch 1 (.data 27721574480746752) (.data 9781264568354432)) (.branch 1 (.data 764823339441) (.data 18015429306793990))) (.branch 2 (.branch 1 (.data 23675456148996352) (.data 10322971076165632)) (.branch 1 (.data 26599388833733248) (.data 89129215852562))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 155202984352256) (.data 120307940348288)) (.branch 1 (.data 167133026271264) (.data 27834628265600))) (.branch 2 (.branch 1 (.data 12956657133256758) (.data 1133905546624)) (.branch 1 (.data 668773679148) (.data 15340386231566336)))) (.branch 4 (.branch 2 (.branch 1 (.data 27259097429147702) (.data 129298648486821)) (.branch 1 (.data 130029696) (.data 29891154804263680))) (.branch 2 (.branch 1 (.data 15256825834577583) (.data 15351043682680832)) (.data 29534428630013462)))))
def t7p89 : Blob := (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 3434984702483456) (.data 33222855720178580)) (.branch 1 (.data 33420762742478336) (.data 15199665743988480))) (.branch 2 (.branch 1 (.data 18014949387801613) (.data 15258411142847027)) (.branch 1 (.data 7320281593511936) (.data 15089751990)))) (.branch 4 (.branch 2 (.branch 1 (.data 24208607715540992) (.data 21665371991872256)) (.branch 1 (.data 12500007108214807) (.data 316754582414))) (.branch 2 (.branch 1 (.data 26460817910876054) (.data 15199648843796784)) (.branch 1 (.data 25332747904204800) (.data 8800925306255))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 3379421266313216) (.data 13511425698089632)) (.branch 1 (.data 1192630859865373) (.data 12598007199456435))) (.branch 2 (.branch 1 (.data 25587834629642005) (.data 26028063169773627)) (.branch 1 (.data 15200662122320385) (.data 35044535739225909)))) (.branch 4 (.branch 2 (.branch 1 (.data 4561329625534487) (.data 65976603252363)) (.branch 1 (.data 18173106248605312) (.data 20367353458786361))) (.branch 2 (.branch 1 (.data 16458259122733056) (.data 252110107054853)) (.data 4059396976099328)))))
def t7p90 : Blob := (.branch 31 t7p88 t7p89)
def t7p91 : Blob := (.branch 63 t7p87 t7p90)
def t7p92 : Blob := (.branch 125 t7p84 t7p91)
def t7p93 : Blob := (.branch 250 t7p77 t7p92)
def t7p94 : Blob := (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 14790630417630880) (.data 164389336386237)) (.branch 1 (.data 10402891922489373) (.data 7336882719948827))) (.branch 2 (.branch 1 (.data 7447956299581104) (.data 33791393935658678)) (.branch 1 (.data 5068696003287861) (.data 44731818)))) (.branch 4 (.branch 2 (.branch 1 (.data 6843360470552320) (.data 31525206787047484)) (.branch 1 (.data 2814749878255918) (.data 12394155447682710))) (.branch 2 (.branch 1 (.data 71743221792811) (.data 198255798075395)) (.branch 1 (.data 12385826791607681) (.data 1715246729265152))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 13098688180126384) (.data 10084440611341)) (.branch 1 (.data 18186144413913613) (.data 31188097488605824))) (.branch 2 (.branch 1 (.data 35131595558207502) (.data 3997824547029248)) (.branch 1 (.data 32089220631762710) (.data 167137582780544)))) (.branch 4 (.branch 2 (.branch 1 (.data 184732543352857) (.data 221761815712390)) (.branch 1 (.data 14636707430107947) (.data 215515822145536))) (.branch 2 (.branch 1 (.data 36249524502572) (.data 15234833242866689)) (.branch 1 (.data 28459829035030) (.data 18014851158773160))))))
def t7p95 : Blob := (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 14312592518534280) (.data 12503646231068724)) (.branch 1 (.data 15200384839062422) (.data 18086389946353723))) (.branch 2 (.branch 1 (.data 4038958862307890) (.data 12516840920058624)) (.branch 1 (.data 57627483495962) (.data 15406362961903637)))) (.branch 4 (.branch 2 (.branch 1 (.data 88581821628446) (.data 98478500184091)) (.branch 1 (.data 33214057492692992) (.data 20407700377259437))) (.branch 2 (.branch 1 (.data 27600865099808) (.data 3997824305860022)) (.branch 1 (.data 21512563472963328) (.data 10388785813441954))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 7377276354365101) (.data 8000061179725696)) (.branch 1 (.data 9007660251137664) (.data 7320323593027587))) (.branch 2 (.branch 1 (.data 18225510773866662) (.data 12126588344)) (.branch 1 (.data 33835661954555008) (.data 771005351552)))) (.branch 4 (.branch 2 (.branch 1 (.data 120293444292022) (.data 18120217460790)) (.branch 1 (.data 23763104141677315) (.data 18016150856142255))) (.branch 2 (.branch 1 (.data 28218973285777408) (.data 207478690152461)) (.data 387365164443)))))
def t7p96 : Blob := (.branch 32 t7p94 t7p95)
def t7p97 : Blob := (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 35225288427904) (.data 771819045693)) (.branch 1 (.data 2067872153600) (.data 7487306428776448))) (.branch 2 (.branch 1 (.data 7415106493390521) (.data 4763092279888403)) (.branch 1 (.data 4035805191) (.data 1479347800864)))) (.branch 4 (.branch 2 (.branch 1 (.data 119846780229293) (.data 54640641148087)) (.branch 1 (.data 2253552207387318) (.data 34577510390633600))) (.branch 2 (.branch 1 (.data 19756849561627) (.data 15199993739001865)) (.branch 1 (.data 1246392078631) (.data 171977818423296))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 18133532323217408) (.data 15199789670989848)) (.branch 1 (.data 2815333943476249) (.data 10249560985540224))) (.branch 2 (.branch 1 (.data 18015498048372773) (.data 2108561539072)) (.branch 1 (.data 18014405757780029) (.data 5278660835672078)))) (.branch 4 (.branch 2 (.branch 1 (.data 141699561029632) (.data 689879128593)) (.branch 1 (.data 17610918121184000) (.data 24468188223768365))) (.branch 2 (.branch 1 (.data 26594988159223093) (.data 12170124928)) (.data 15201608589646767)))))
def t7p98 : Blob := (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 10394137951999616) (.data 15406367980388352)) (.branch 1 (.data 61588814397480) (.data 97312709806141))) (.branch 2 (.branch 1 (.data 18577558157579529) (.data 18288044057531579)) (.branch 1 (.data 12503656706342952) (.data 14703122983518208)))) (.branch 4 (.branch 2 (.branch 1 (.data 603923459358747) (.data 7415324717304200)) (.branch 1 (.data 10955602691883021) (.data 30641636720412682))) (.branch 2 (.branch 1 (.data 2252246491027200) (.data 11823576015441334)) (.branch 1 (.data 167133015834656) (.data 229530077977344))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 13511431853953677) (.data 20829148331114533)) (.branch 1 (.data 14638803439124491) (.data 84258769076256))) (.branch 2 (.branch 1 (.data 14087333817309627) (.data 177684408406528)) (.branch 1 (.data 31197508567744567) (.data 16523916075859968)))) (.branch 4 (.branch 2 (.branch 1 (.data 27703294973805444) (.data 41453413736081)) (.branch 1 (.data 17090812232830723) (.data 167578350425728))) (.branch 2 (.branch 1 (.data 2110198382599) (.data 30540905333131008)) (.data 17603997436960)))))
def t7p99 : Blob := (.branch 31 t7p97 t7p98)
def t7p100 : Blob := (.branch 63 t7p96 t7p99)
def t7p101 : Blob := (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 31527060134428694) (.data 31168955624200591)) (.branch 1 (.data 28887993904103462) (.data 1127836180682368))) (.branch 2 (.branch 1 (.data 17087621439143963) (.data 7533856937661110)) (.branch 1 (.data 16327109360796672) (.data 32090243391946752)))) (.branch 4 (.branch 2 (.branch 1 (.data 2172783886369) (.data 7318349422104576)) (.branch 1 (.data 19413317637760) (.data 28148922572816397))) (.branch 2 (.branch 1 (.data 15201676024256640) (.data 9798847630934017)) (.branch 1 (.data 23784650833314459) (.data 15420005554324644))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 24840166707304342) (.data 241900951912495)) (.branch 1 (.data 931215773725) (.data 119165478242560))) (.branch 2 (.branch 1 (.data 13102442009845127) (.data 215713927257116)) (.branch 1 (.data 18579100810199198) (.data 96764384253060)))) (.branch 4 (.branch 2 (.branch 1 (.data 16498446853245188) (.data 7318349467878070)) (.branch 1 (.data 31665946263289856) (.data 18247955100898965))) (.branch 2 (.branch 1 (.data 30621242986022190) (.data 97860830150715)) (.branch 1 (.data 10961555459932199) (.data 75228045297312))))))
def t7p102 : Blob := (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 20831143405132672) (.data 22685137058140841)) (.branch 1 (.data 33214060942073229) (.data 2688867747))) (.branch 2 (.branch 1 (.data 32112312469110784) (.data 18059616039174528)) (.branch 1 (.data 25545606592205979) (.data 259519104648832)))) (.branch 4 (.branch 2 (.branch 1 (.data 237509657690112) (.data 19704176109944843)) (.branch 1 (.data 1323819785214886) (.data 6777398894792859))) (.branch 2 (.branch 1 (.data 15245292186681344) (.data 7565611209743777)) (.branch 1 (.data 12587215115292343) (.data 32920307784581128))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 28337335245177493) (.data 140751984133760)) (.branch 1 (.data 1861355262720) (.data 1010166663227))) (.branch 2 (.branch 1 (.data 13182151317357103) (.data 12553983879020595)) (.branch 1 (.data 35466774886419725) (.data 53024324585634)))) (.branch 4 (.branch 2 (.branch 1 (.data 28710463467325056) (.data 118888265072640)) (.branch 1 (.data 2815918055407616) (.data 29274945377193371))) (.branch 2 (.branch 1 (.data 25994035428802843) (.data 8683599239303177)) (.data 2141578071424)))))
def t7p103 : Blob := (.branch 32 t7p101 t7p102)
def t7p104 : Blob := (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 8642167327529888) (.data 7588633566281762)) (.branch 1 (.data 7495855081117824) (.data 119682587989937))) (.branch 2 (.branch 1 (.data 7460155606715776) (.data 22074587714494349)) (.branch 1 (.data 31623437634064896) (.data 1314297745300)))) (.branch 4 (.branch 2 (.branch 1 (.data 93264455671227) (.data 12596005281929216)) (.branch 1 (.data 18194993294562971) (.data 1783252014599552))) (.branch 2 (.branch 1 (.data 7883154773775109) (.data 595658326957)) (.branch 1 (.data 5944331258541) (.data 31588488029734528))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 118763361979168) (.data 34599435495282870)) (.branch 1 (.data 15342176426794813) (.data 141642935828992))) (.branch 2 (.branch 1 (.data 29894592388137022) (.data 481083473920)) (.branch 1 (.data 19140369350481541) (.data 17874311708717)))) (.branch 4 (.branch 2 (.branch 1 (.data 16599163937216141) (.data 1140582257691)) (.branch 1 (.data 11997955539025960) (.data 25429513517498368))) (.branch 2 (.branch 1 (.data 9570750343108651) (.data 5066996276708096)) (.data 21392242944662835)))))
def t7p105 : Blob := (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 259562108847744) (.data 30399750631920384)) (.branch 1 (.data 97684853817344) (.data 24983007435933472))) (.branch 2 (.branch 1 (.data 29935098875337503) (.data 41170214542464)) (.branch 1 (.data 10797215727599642) (.data 211106279001116)))) (.branch 4 (.branch 2 (.branch 1 (.data 26108796958934797) (.data 927740789152)) (.branch 1 (.data 202310139518239) (.data 21622274220103562))) (.branch 2 (.branch 1 (.data 15271601614556556) (.data 17633597639442842)) (.branch 1 (.data 23055384446635) (.data 30964278163806976))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 14304215023644) (.data 34960078973438507)) (.branch 1 (.data 1342898198) (.data 17451448610766848))) (.branch 2 (.branch 1 (.data 153939949918111) (.data 18133643840982422)) (.branch 1 (.data 760602361877) (.data 119201755742208)))) (.branch 4 (.branch 2 (.branch 1 (.data 13511176906933946) (.data 29273407891707660)) (.branch 1 (.data 185336496227995) (.data 1808325945822230))) (.branch 2 (.branch 1 (.data 7357931884658736) (.data 25914885406137984)) (.data 448897482811)))))
def t7p106 : Blob := (.branch 31 t7p104 t7p105)
def t7p107 : Blob := (.branch 63 t7p103 t7p106)
def t7p108 : Blob := (.branch 125 t7p100 t7p107)
def t7p109 : Blob := (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 202322258955028) (.data 141527863967766)) (.branch 1 (.data 8453045501593245) (.data 6812577535367296))) (.branch 2 (.branch 1 (.data 18028904338775835) (.data 12949616592951355)) (.branch 1 (.data 6827327051060736) (.data 8445005256280064)))) (.branch 4 (.branch 2 (.branch 1 (.data 34376238290339365) (.data 261651349773846)) (.branch 1 (.data 169265483780773) (.data 61572768598823))) (.branch 2 (.branch 1 (.data 6192451405204118) (.data 33460411162951740)) (.branch 1 (.data 12384898975276472) (.data 15199648748896259))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 18077656455140656) (.data 7318360528258715)) (.branch 1 (.data 10133099275583488) (.data 29911123763724315))) (.branch 2 (.branch 1 (.data 24826979820199845) (.data 212321717112832)) (.branch 1 (.data 18015364196220930) (.data 4038589016969472)))) (.branch 4 (.branch 2 (.branch 1 (.data 7375531246884540) (.data 29957156483127691)) (.branch 1 (.data 237494629482534) (.data 24326708312801299))) (.branch 2 (.branch 1 (.data 25370010772426902) (.data 6192449487634443)) (.branch 1 (.data 5631601507975168) (.data 12417411926147094))))))
def t7p110 : Blob := (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 767782469638) (.data 22097644958515227)) (.branch 1 (.data 4505193887286912) (.data 19742876959539254))) (.branch 2 (.branch 1 (.data 19311822230576040) (.data 3646014964325888)) (.branch 1 (.data 79178555415693) (.data 31526756593172750)))) (.branch 4 (.branch 2 (.branch 1 (.data 24357485224139672) (.data 2816617836956288)) (.branch 1 (.data 323777724416) (.data 7587701826985398))) (.branch 2 (.branch 1 (.data 25376736959004712) (.data 27512832)) (.branch 1 (.data 1524003427894) (.data 7318776476254208))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 119193959783552) (.data 15839510286013326)) (.branch 1 (.data 20971122749526846) (.data 4090191878822701))) (.branch 2 (.branch 1 (.data 250761934405671) (.data 24312950993772211)) (.branch 1 (.data 15349196310282259) (.data 155904479592466)))) (.branch 4 (.branch 2 (.branch 1 (.data 206708293211312) (.data 96757128462349)) (.branch 1 (.data 9008959174429981) (.data 18073463000406020))) (.branch 2 (.branch 1 (.data 1126216170160128) (.data 30963759329574945)) (.data 20949899702961024)))))
def t7p111 : Blob := (.branch 32 t7p109 t7p110)
def t7p112 : Blob := (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 18266199020536636) (.data 33276653648953379)) (.branch 1 (.data 37295132688425) (.data 22219583809636224))) (.branch 2 (.branch 1 (.data 277777278992384) (.data 101167230043825)) (.branch 1 (.data 2179780005300) (.data 15784598055600132)))) (.branch 4 (.branch 2 (.branch 1 (.data 21392345526781568) (.data 119476864113536)) (.branch 1 (.data 18023336724402952) (.data 4503599627518749))) (.branch 2 (.branch 1 (.data 7445898716532155) (.data 10240681678192640)) (.branch 1 (.data 12384906224009236) (.data 996807923712))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 80504991645728) (.data 15883138073067811)) (.branch 1 (.data 25334916072707712) (.data 96757023244326))) (.branch 2 (.branch 1 (.data 12385350216288667) (.data 15763953791975424)) (.branch 1 (.data 1683627186688) (.data 61586878581550)))) (.branch 4 (.branch 2 (.branch 1 (.data 10253701856795165) (.data 15274422797602816)) (.branch 1 (.data 25332761353158806) (.data 930486307713))) (.branch 2 (.branch 1 (.data 33404539252294433) (.data 26463870491246640)) (.data 136339441846797)))))
def t7p113 : Blob := (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 33473841233839376) (.data 12494864730685462)) (.branch 1 (.data 34960979947701301) (.data 79164837219110))) (.branch 2 (.branch 1 (.data 4601490622645821) (.data 11347728529358848)) (.branch 1 (.data 194797225483547) (.data 62366429481622)))) (.branch 4 (.branch 2 (.branch 1 (.data 931296968704) (.data 171532404228096)) (.branch 1 (.data 25373265310515210) (.data 31525201741093645))) (.branch 2 (.branch 1 (.data 20323388765509526) (.data 18160678171118395)) (.branch 1 (.data 26555851585011774) (.data 28319953346168455))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 19140303800016256) (.data 57189492891264)) (.branch 1 (.data 71296491707405) (.data 33334823611432989))) (.branch 2 (.branch 1 (.data 24422361781356174) (.data 1125900018797999)) (.branch 1 (.data 57621309014016) (.data 24208340864076962)))) (.branch 4 (.branch 2 (.branch 1 (.data 909271437361) (.data 33426121572139057)) (.branch 1 (.data 59103045926912) (.data 15861384926363693))) (.branch 2 (.branch 1 (.data 23190902799339149) (.data 103079493681)) (.data 5682900745848456)))))
def t7p114 : Blob := (.branch 31 t7p112 t7p113)
def t7p115 : Blob := (.branch 63 t7p111 t7p114)
def t7p116 : Blob := (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 32875856426702892) (.data 27584551207714816)) (.branch 1 (.data 1416835892877) (.data 198018676594348))) (.branch 2 (.branch 1 (.data 9668156178257703) (.data 33381585336139776)) (.branch 1 (.data 259496824527886) (.data 124177981900471)))) (.branch 4 (.branch 2 (.branch 1 (.data 120881076505371) (.data 237506121547776)) (.branch 1 (.data 7319555502620699) (.data 16444300737826829))) (.branch 2 (.branch 1 (.data 9250902016) (.data 15318784254414851)) (.branch 1 (.data 7377413856034854) (.data 16000093220749372))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 1126355302221476) (.data 28149593720686470)) (.branch 1 (.data 18636384399607424) (.data 5265630010498432))) (.branch 2 (.branch 1 (.data 111819501263007) (.data 10815562005350187)) (.branch 1 (.data 97218202619960) (.data 21506962844745856)))) (.branch 4 (.branch 2 (.branch 1 (.data 15201679472285184) (.data 7577842841818776)) (.branch 1 (.data 22517998189502352) (.data 2874031990724277))) (.branch 2 (.branch 1 (.data 40591511521437) (.data 7410914597132800)) (.data 15477178254966784)))))
def t7p117 : Blob := (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 21955429630369174) (.data 7434568839728546)) (.branch 1 (.data 18251893048705801) (.data 127559482214032))) (.branch 2 (.branch 1 (.data 26459747350551817) (.data 7481082075827456)) (.branch 1 (.data 9747754696151088) (.data 12384915981274752)))) (.branch 4 (.branch 2 (.branch 1 (.data 6030049293) (.data 10697117867789584)) (.branch 1 (.data 1305724944384) (.data 96827890899488))) (.branch 2 (.branch 1 (.data 20468508462678912) (.data 20508106450567168)) (.branch 1 (.data 255086718620210) (.data 31614029989216277))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 142081135773446) (.data 16585514459076246)) (.branch 1 (.data 26547983158266643) (.data 15834137071979286))) (.branch 2 (.branch 1 (.data 18071744957630976) (.data 149543839268889)) (.branch 1 (.data 24793488721708699) (.data 35524406808367119)))) (.branch 4 (.branch 2 (.branch 1 (.data 1099568258454) (.data 17688943187410998)) (.branch 1 (.data 28734568161525790) (.data 20408035323270528))) (.branch 2 (.branch 1 (.data 8446422085207808) (.data 241898531051520)) (.data 57668815298456)))))
def t7p118 : Blob := (.branch 31 t7p116 t7p117)
def t7p119 : Blob := (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 1707377007591424) (.data 21990260474161)) (.branch 1 (.data 7376005092089229) (.data 10698014362435609))) (.branch 2 (.branch 1 (.data 33294998921283227) (.data 4082947959472132)) (.branch 1 (.data 11989074799877389) (.data 1732516429846)))) (.branch 4 (.branch 2 (.branch 1 (.data 10740585241837595) (.data 21075851309219873)) (.branch 1 (.data 15377124576511544) (.data 25453053723279414))) (.branch 2 (.branch 1 (.data 18040795915354118) (.data 15432747946790184)) (.branch 1 (.data 23780695493427213) (.data 8118798982846739))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 120056698966295) (.data 22725946495123481)) (.branch 1 (.data 2027329735430) (.data 18577417293531286))) (.branch 2 (.branch 1 (.data 9866705895457) (.data 15379968664016256)) (.branch 1 (.data 259911573310907) (.data 71686493835308)))) (.branch 4 (.branch 2 (.branch 1 (.data 7376460358620685) (.data 21005075238051503)) (.branch 1 (.data 12979047665500191) (.data 4178160560426927))) (.branch 2 (.branch 1 (.data 80691530455694) (.data 18020659229937792)) (.data 4165892827224090)))))
def t7p120 : Blob := (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 19316078827520) (.data 27584561945215295)) (.branch 1 (.data 102198835499021) (.data 18014404415755278))) (.branch 2 (.branch 1 (.data 12385517513807875) (.data 208580014540800)) (.branch 1 (.data 32770337939030950) (.data 2112587038747)))) (.branch 4 (.branch 2 (.branch 1 (.data 11822169770688525) (.data 11365548688415288)) (.branch 1 (.data 10135164235612160) (.data 30673321297826048))) (.branch 2 (.branch 1 (.data 15819773896329728) (.data 27144818050679053)) (.branch 1 (.data 16906709264191507) (.data 17508630272152255))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 9738237161774752) (.data 18577795140474395)) (.branch 1 (.data 1764099593604486) (.data 19832337906796827))) (.branch 2 (.branch 1 (.data 7345670853760437) (.data 18155320950817442)) (.branch 1 (.data 194167009449663) (.data 33215435388895268)))) (.branch 4 (.branch 2 (.branch 1 (.data 11821949078753206) (.data 35114462463656219)) (.branch 1 (.data 15271201612334863) (.data 28280813502289280))) (.branch 2 (.branch 1 (.data 7526741250064384) (.data 237941189054720)) (.data 20886328814605110)))))
def t7p121 : Blob := (.branch 31 t7p119 t7p120)
def t7p122 : Blob := (.branch 62 t7p118 t7p121)
def t7p123 : Blob := (.branch 125 t7p115 t7p122)
def t7p124 : Blob := (.branch 250 t7p108 t7p123)
def t7p125 : Blob := (.branch 500 t7p93 t7p124)
def tab7 : Blob := (.branch 999 t7p62 t7p125)
def hint7 (ws : List W) :=
  let h := bankHash ws
  tagTable.getD ((grab tab7 (0 + ((h*3448340192+1764587455)%4294967291)%5328)) ^^^ (grab tab7 (5328 + ((h*228112455+2176441202)%4294967291)%5328)) ^^^ (grab tab7 (10656 + ((h*1100489572+3867963966)%4294967291)%5328))) 0
def b7p0 : Cache := (.node [4, 16, 20, 186, 292, 448, 65031, 65097] 0 (.node [4, 12, 56, 146, 300, 448, 65031, 65097] 0 (.node [4, 12, 56, 146, 292, 448, 65031, 65097, 65145] 0 (.node [4, 12, 56, 146, 292, 448, 466, 65031, 65097] 0 .leaf .leaf) (.node [4, 12, 56, 146, 292, 448, 65031, 65145] 0 .leaf .leaf)) (.node [4, 12, 146, 292, 448, 65031, 65145] 0 (.node [4, 12, 56, 146, 448, 65097, 65319] 0 .leaf .leaf) .leaf)) (.node [4, 16, 56, 68, 146, 292, 448, 65031, 65097] 0 (.node [4, 16, 56, 64, 146, 292, 65031, 65097, 65481] 0 (.node [4, 16, 56, 64, 146, 292, 448, 65031, 65097] 0 .leaf .leaf) (.node [4, 16, 56, 64, 146, 292, 65031, 65481] 0 .leaf .leaf)) (.node [4, 16, 56, 146, 292, 452, 65031, 65097, 65481] 0 (.node [4, 16, 56, 146, 292, 448, 65031, 65097, 65481] 0 .leaf .leaf) .leaf)))
def b7p1 : Cache := (.node [4, 16, 186, 292, 448, 65031, 65087, 65097] 0 (.node [4, 16, 146, 186, 448, 65031, 65097, 65319] 0 (.node [4, 16, 56, 186, 448, 65031, 65097, 65319] 0 (.node [4, 16, 56, 146, 448, 65031, 65097, 65319, 65481] 0 .leaf .leaf) (.node [4, 16, 60, 186, 292, 448, 65031, 65097] 0 .leaf .leaf)) (.node [4, 16, 186, 292, 448, 65031, 65047, 65097] 0 (.node [4, 16, 186, 190, 292, 448, 65031, 65097] 0 .leaf .leaf) .leaf)) (.node [4, 16, 186, 292, 448, 65031, 65097, 65103] 0 (.node [4, 16, 186, 292, 448, 65031, 65097, 65101] 0 (.node [4, 16, 186, 292, 448, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [4, 16, 186, 292, 448, 65031, 65097, 65145] 0 (.node [4, 16, 186, 292, 448, 65031, 65097, 65113] 0 .leaf .leaf) .leaf)))
def b7p2 : Cache := (.node [4, 16, 56, 146, 292, 466, 65031, 65097, 65481] 0 b7p0 b7p1)
def b7p3 : Cache := (.node [4, 18, 56, 146, 448, 65097, 65319, 65343] 0 (.node [4, 16, 186, 448, 65097, 65319] 0 (.node [4, 16, 186, 292, 448, 65031, 65097, 65481] 0 (.node [4, 16, 186, 292, 448, 65031, 65097, 65215] 0 .leaf .leaf) (.node [4, 16, 186, 448, 65031, 65097, 65319] 0 .leaf .leaf)) (.node [4, 18, 56, 146, 448, 65097, 65319] 0 (.node [4, 18, 56, 146, 448, 65087, 65097, 65319] 0 .leaf .leaf) .leaf)) (.node [4, 20, 56, 186, 292, 448, 65031, 65097] 0 (.node [4, 20, 56, 146, 448, 65097, 65319] 0 (.node [4, 20, 56, 146, 292, 448, 65031, 65097, 65481] 0 .leaf .leaf) .leaf) (.node [4, 56, 60, 146, 186, 448, 65097, 65319] 0 (.node [4, 20, 186, 292, 448, 65031, 65097] 0 .leaf .leaf) .leaf)))
def b7p4 : Cache := (.node [4, 56, 60, 146, 448, 65097, 65145, 65319] 0 (.node [4, 56, 60, 146, 300, 448, 65031, 65097] 0 (.node [4, 56, 60, 146, 292, 448, 65031, 65149, 65481] 0 (.node [4, 56, 60, 146, 292, 448, 65031, 65145, 65481] 0 .leaf .leaf) (.node [4, 56, 60, 146, 292, 466, 65031, 65097, 65481] 0 .leaf .leaf)) (.node [4, 56, 60, 146, 448, 466, 65097, 65319] 0 (.node [4, 56, 60, 146, 420, 448, 65031, 65097] 0 .leaf .leaf) .leaf)) (.node [4, 56, 60, 186, 292, 448, 466, 65031, 65097] 0 (.node [4, 56, 60, 146, 448, 65097, 65319, 65481] 0 (.node [4, 56, 60, 146, 448, 65097, 65149, 65319] 0 .leaf .leaf) .leaf) (.node [4, 56, 80, 146, 292, 448, 65031, 65097, 65145] 0 (.node [4, 56, 80, 146, 292, 448, 65031, 65097] 0 .leaf .leaf) .leaf)))
def b7p5 : Cache := (.node [4, 56, 60, 146, 190, 448, 65097, 65319] 0 b7p3 b7p4)
def b7p6 : Cache := (.node [4, 16, 186, 292, 448, 65031, 65097, 65175] 0 b7p2 b7p5)
def b7p7 : Cache := (.node [4, 56, 146, 186, 448, 65031, 65097, 65319, 65481] 0 (.node [4, 56, 146, 186, 292, 466, 65031, 65097, 65481] 0 (.node [4, 56, 146, 186, 292, 448, 65031, 65097, 65481] 0 (.node [4, 56, 146, 186, 190, 448, 65097, 65319] 0 .leaf .leaf) (.node [4, 56, 146, 186, 292, 452, 65031, 65097, 65481] 0 .leaf .leaf)) (.node [4, 56, 146, 186, 448, 65031, 65097, 65145, 65319] 0 (.node [4, 56, 146, 186, 292, 484, 65031, 65097, 65481] 0 .leaf .leaf) .leaf)) (.node [4, 56, 146, 186, 448, 65097, 65215, 65319] 0 (.node [4, 56, 146, 186, 448, 65097, 65103, 65319] 0 (.node [4, 56, 146, 186, 448, 65087, 65097, 65319] 0 .leaf .leaf) (.node [4, 56, 146, 186, 448, 65097, 65145, 65319] 0 .leaf .leaf)) (.node [4, 56, 146, 186, 448, 65097, 65319, 65343] 0 (.node [4, 56, 146, 186, 448, 65097, 65319] 0 .leaf .leaf) .leaf)))
def b7p8 : Cache := (.node [4, 56, 146, 292, 448, 466, 65031, 65097, 65145] 0 (.node [4, 56, 146, 292, 448, 464, 65031, 65097, 65113] 0 (.node [4, 56, 146, 190, 448, 65097, 65319] 0 (.node [4, 56, 146, 186, 448, 65097, 65319, 65481] 0 .leaf .leaf) (.node [4, 56, 146, 210, 292, 65031, 65097, 65481] 0 .leaf .leaf)) (.node [4, 56, 146, 292, 448, 466, 65031, 65097, 65113] 0 (.node [4, 56, 146, 292, 448, 466, 65031, 65039, 65097] 0 .leaf .leaf) .leaf)) (.node [4, 56, 146, 292, 448, 65031, 65039, 65145] 0 (.node [4, 56, 146, 292, 448, 65031, 65039, 65097, 65145] 0 (.node [4, 56, 146, 292, 448, 470, 65031, 65097, 65145] 0 .leaf .leaf) .leaf) (.node [4, 56, 146, 292, 452, 466, 65031, 65097, 65145] 0 (.node [4, 56, 146, 292, 448, 65031, 65097, 65113, 65481] 0 .leaf .leaf) .leaf)))
def b7p9 : Cache := (.node [4, 56, 146, 186, 448, 65097, 65319, 65471] 0 b7p7 b7p8)
def b7p10 : Cache := (.node [4, 56, 146, 292, 466, 484, 65031, 65097, 65481] 0 (.node [4, 56, 146, 292, 464, 65031, 65097, 65481] 0 (.node [4, 56, 146, 292, 452, 65031, 65097, 65145, 65481] 0 (.node [4, 56, 146, 292, 452, 470, 65031, 65097, 65481] 0 .leaf .leaf) (.node [4, 56, 146, 292, 456, 466, 65031, 65097] 0 .leaf .leaf)) (.node [4, 56, 146, 292, 466, 484, 65031, 65097, 65145] 0 (.node [4, 56, 146, 292, 466, 470, 65031, 65097, 65481] 0 .leaf .leaf) .leaf)) (.node [4, 56, 146, 292, 466, 65031, 65097, 65175, 65481] 0 (.node [4, 56, 146, 292, 466, 65031, 65097, 65145, 65481] 0 (.node [4, 56, 146, 292, 466, 65031, 65097, 65103, 65481] 0 .leaf .leaf) .leaf) (.node [4, 56, 146, 292, 466, 65031, 65097, 65479, 65481] 0 (.node [4, 56, 146, 292, 466, 65031, 65097, 65225] 0 .leaf .leaf) .leaf)))
def b7p11 : Cache := (.node [4, 56, 146, 292, 466, 65031, 65145, 65481] 0 (.node [4, 56, 146, 292, 466, 65031, 65097, 65481, 65517] 0 (.node [4, 56, 146, 292, 466, 65031, 65097, 65481, 65487] 0 (.node [4, 56, 146, 292, 466, 65031, 65097, 65481, 65485] 0 .leaf .leaf) (.node [4, 56, 146, 292, 466, 65031, 65097, 65481, 65495] 0 .leaf .leaf)) (.node [4, 56, 146, 292, 466, 65031, 65103, 65481] 0 (.node [4, 56, 146, 292, 466, 65031, 65101, 65481] 0 .leaf .leaf) .leaf)) (.node [4, 56, 146, 300, 316, 448, 65031, 65097] 0 (.node [4, 56, 146, 292, 484, 65031, 65097, 65145, 65481] 0 (.node [4, 56, 146, 292, 470, 65031, 65097, 65481] 0 .leaf .leaf) .leaf) (.node [4, 56, 146, 300, 448, 492, 65031, 65097] 0 (.node [4, 56, 146, 300, 448, 484, 65031, 65097] 0 .leaf .leaf) .leaf)))
def b7p12 : Cache := (.node [4, 56, 146, 292, 466, 65031, 65097, 65481] 0 b7p10 b7p11)
def b7p13 : Cache := (.node [4, 56, 146, 292, 452, 466, 65031, 65097, 65481] 0 b7p9 b7p12)
def b7p14 : Cache := (.node [4, 56, 146, 154, 448, 65097, 65319] 0 b7p6 b7p13)
def b7p15 : Cache := (.node [4, 56, 146, 308, 448, 484, 65031, 65097] 0 (.node [4, 56, 146, 300, 448, 65031, 65097, 65145] 0 (.node [4, 56, 146, 300, 448, 65031, 65097, 65101] 0 (.node [4, 56, 146, 300, 448, 65031, 65097] 0 .leaf .leaf) (.node [4, 56, 146, 300, 448, 65031, 65097, 65103] 0 .leaf .leaf)) (.node [4, 56, 146, 300, 448, 65039, 65097] 0 (.node [4, 56, 146, 300, 448, 65031, 65097, 65327] 0 .leaf .leaf) .leaf)) (.node [4, 56, 146, 420, 448, 65031, 65097, 65101] 0 (.node [4, 56, 146, 316, 466, 484, 65031, 65097] 0 (.node [4, 56, 146, 316, 448, 484, 65031, 65097, 65145] 0 .leaf .leaf) (.node [4, 56, 146, 316, 484, 65031, 65097, 65481] 0 .leaf .leaf)) (.node [4, 56, 146, 420, 448, 65031, 65097, 65145] 0 (.node [4, 56, 146, 420, 448, 65031, 65097, 65103] 0 .leaf .leaf) .leaf)))
def b7p16 : Cache := (.node [4, 56, 146, 448, 65031, 65097, 65145, 65319, 65481] 0 (.node [4, 56, 146, 448, 466, 65097, 65103, 65319] 0 (.node [4, 56, 146, 448, 466, 65031, 65097, 65145, 65319] 0 (.node [4, 56, 146, 438, 466, 484, 65031, 65097] 0 .leaf .leaf) (.node [4, 56, 146, 448, 466, 65087, 65097, 65319] 0 .leaf .leaf)) (.node [4, 56, 146, 448, 65031, 65039, 65097, 65327] 0 (.node [4, 56, 146, 448, 466, 65097, 65145, 65319] 0 .leaf .leaf) .leaf)) (.node [4, 56, 146, 448, 65039, 65097, 65319] 0 (.node [4, 56, 146, 448, 65031, 65097, 65327] 0 (.node [4, 56, 146, 448, 65031, 65097, 65325] 0 .leaf .leaf) .leaf) (.node [4, 56, 146, 448, 65047, 65097, 65319] 0 (.node [4, 56, 146, 448, 65039, 65097, 65327] 0 .leaf .leaf) .leaf)))
def b7p17 : Cache := (.node [4, 56, 146, 420, 466, 65031, 65097] 0 b7p15 b7p16)
def b7p18 : Cache := (.node [4, 56, 146, 448, 65097, 65145, 65151, 65319] 0 (.node [4, 56, 146, 448, 65097, 65103, 65319, 65487] 0 (.node [4, 56, 146, 448, 65097, 65103, 65151, 65319] 0 (.node [4, 56, 146, 448, 65097, 65103, 65145, 65319] 0 .leaf .leaf) (.node [4, 56, 146, 448, 65097, 65103, 65319, 65481] 0 .leaf .leaf)) (.node [4, 56, 146, 448, 65097, 65145, 65149, 65319] 0 (.node [4, 56, 146, 448, 65097, 65113, 65319] 0 .leaf .leaf) .leaf)) (.node [4, 56, 146, 448, 65097, 65145, 65319, 65407] 0 (.node [4, 56, 146, 448, 65097, 65145, 65319, 65343] 0 (.node [4, 56, 146, 448, 65097, 65145, 65319] 0 .leaf .leaf) .leaf) (.node [4, 56, 146, 448, 65097, 65149, 65319] 0 (.node [4, 56, 146, 448, 65097, 65145, 65319, 65463] 0 .leaf .leaf) .leaf)))
def b7p19 : Cache := (.node [4, 56, 146, 448, 65097, 65343, 65391] 0 (.node [4, 56, 146, 448, 65097, 65319, 65407] 0 (.node [4, 56, 146, 448, 65097, 65319, 65327] 0 (.node [4, 56, 146, 448, 65097, 65215, 65319] 0 .leaf .leaf) (.node [4, 56, 146, 448, 65097, 65319, 65335] 0 .leaf .leaf)) (.node [4, 56, 146, 448, 65097, 65327] 0 (.node [4, 56, 146, 448, 65097, 65319, 65471] 0 .leaf .leaf) .leaf)) (.node [4, 56, 146, 452, 65097, 65319, 65481] 0 (.node [4, 56, 146, 452, 466, 65097, 65319] 0 (.node [4, 56, 146, 448, 65097, 65343, 65511] 0 .leaf .leaf) .leaf) (.node [4, 56, 146, 466, 65031, 65097, 65319, 65481] 0 (.node [4, 56, 146, 466, 484, 65097, 65319] 0 .leaf .leaf) .leaf)))
def b7p20 : Cache := (.node [4, 56, 146, 448, 65097, 65151, 65319] 0 b7p18 b7p19)
def b7p21 : Cache := (.node [4, 56, 146, 448, 65087, 65097, 65145, 65319] 0 b7p17 b7p20)
def b7p22 : Cache := (.node [4, 56, 186, 292, 448, 65031, 65047, 65097] 0 (.node [4, 56, 150, 292, 466, 65031, 65097, 65481] 0 (.node [4, 56, 146, 466, 65097, 65319, 65511] 0 (.node [4, 56, 146, 466, 65097, 65319, 65481] 0 .leaf .leaf) (.node [4, 56, 146, 484, 65097, 65319, 65481] 0 .leaf .leaf)) (.node [4, 56, 186, 292, 448, 466, 65031, 65097, 65103] 0 (.node [4, 56, 186, 292, 448, 466, 65031, 65087, 65097] 0 .leaf .leaf) .leaf)) (.node [4, 56, 292, 466, 65031, 65097, 65175, 65481] 0 (.node [4, 56, 186, 448, 466, 65031, 65097, 65319] 0 (.node [4, 56, 186, 292, 466, 65031, 65097, 65481] 0 .leaf .leaf) .leaf) (.node [4, 56, 420, 466, 65031, 65097] 0 (.node [4, 56, 420, 448, 466, 65031, 65097] 0 .leaf .leaf) .leaf)))
def b7p23 : Cache := (.node [10, 146, 292, 448, 65031, 65103, 65145] 0 (.node [10, 56, 146, 292, 448, 65025, 65103] 0 (.node [4, 146, 292, 448, 65031, 65039, 65145] 0 (.node [4, 146, 292, 448, 65031, 65039, 65097, 65145] 0 .leaf .leaf) (.node [10, 56, 146, 292, 448, 484, 65031, 65097, 65103] 0 .leaf .leaf)) (.node [10, 56, 292, 448, 65031, 65097, 65103, 65175] 0 (.node [10, 56, 146, 292, 448, 65031, 65103, 65481] 0 .leaf .leaf) .leaf)) (.node [12, 56, 60, 146, 292, 448, 65031, 65097, 65101] 0 (.node [12, 56, 60, 146, 292, 448, 65031, 65097] 0 (.node [12, 56, 60, 146, 292, 316, 448, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [12, 56, 146, 150, 292, 448, 65031, 65097] 0 (.node [12, 56, 60, 146, 292, 448, 65031, 65097, 65103] 0 .leaf .leaf) .leaf)))
def b7p24 : Cache := (.node [4, 56, 438, 466, 484, 65031, 65097] 0 b7p22 b7p23)
def b7p25 : Cache := (.node [12, 56, 146, 292, 316, 448, 65031, 65103, 65481] 0 (.node [12, 56, 146, 292, 316, 448, 65031, 65039, 65097] 0 (.node [12, 56, 146, 292, 300, 448, 65031, 65039, 65097] 0 (.node [12, 56, 146, 158, 292, 448, 65031, 65097, 65103] 0 .leaf .leaf) (.node [12, 56, 146, 292, 316, 448, 65025, 65103] 0 .leaf .leaf)) (.node [12, 56, 146, 292, 316, 448, 65031, 65103, 65145] 0 (.node [12, 56, 146, 292, 316, 448, 65031, 65097, 65103] 0 .leaf .leaf) .leaf)) (.node [12, 56, 146, 292, 448, 466, 65031, 65097] 0 (.node [12, 56, 146, 292, 448, 460, 65031, 65097, 65103] 0 (.node [12, 56, 146, 292, 316, 448, 65031, 65145] 0 .leaf .leaf) .leaf) (.node [12, 56, 146, 292, 448, 484, 65031, 65097, 65103] 0 (.node [12, 56, 146, 292, 448, 466, 65031, 65097, 65103] 0 .leaf .leaf) .leaf)))
def b7p26 : Cache := (.node [12, 56, 146, 292, 448, 65031, 65097, 65145] 0 (.node [12, 56, 146, 292, 448, 65031, 65097, 65103] 0 (.node [12, 56, 146, 292, 448, 65031, 65039, 65097, 65103] 0 (.node [12, 56, 146, 292, 448, 65031, 65039, 65097] 0 .leaf .leaf) (.node [12, 56, 146, 292, 448, 65031, 65097] 0 .leaf .leaf)) (.node [12, 56, 146, 292, 448, 65031, 65097, 65103, 65175] 0 (.node [12, 56, 146, 292, 448, 65031, 65097, 65103, 65145] 0 .leaf .leaf) .leaf)) (.node [12, 56, 146, 292, 448, 65031, 65103, 65481] 0 (.node [12, 56, 146, 292, 448, 65031, 65103, 65145] 0 (.node [12, 56, 146, 292, 448, 65031, 65097, 65175] 0 .leaf .leaf) .leaf) (.node [12, 56, 146, 300, 316, 448, 65031, 65097] 0 (.node [12, 56, 146, 292, 448, 65031, 65145] 0 .leaf .leaf) .leaf)))
def b7p27 : Cache := (.node [12, 56, 146, 292, 448, 65025, 65103] 0 b7p25 b7p26)
def b7p28 : Cache := (.node [12, 56, 146, 158, 292, 448, 65031, 65097] 0 b7p24 b7p27)
def b7p29 : Cache := (.node [4, 56, 146, 466, 65097, 65319, 65479] 0 b7p21 b7p28)
def b7p30 : Cache := (.node [4, 56, 146, 300, 448, 65031, 65039, 65097] 0 b7p14 b7p29)
def b7p31 : Cache := (.node [12, 56, 146, 316, 448, 65031, 65097, 65319] 0 (.node [12, 56, 146, 316, 448, 484, 65031, 65097] 0 (.node [12, 56, 146, 300, 448, 65031, 65097] 0 (.node [12, 56, 146, 300, 448, 65031, 65039, 65097] 0 .leaf .leaf) (.node [12, 56, 146, 300, 448, 65031, 65097, 65103] 0 .leaf .leaf)) (.node [12, 56, 146, 316, 448, 65031, 65097, 65103, 65319] 0 (.node [12, 56, 146, 316, 448, 484, 65031, 65097, 65103] 0 .leaf .leaf) .leaf)) (.node [12, 146, 292, 448, 65031, 65103, 65145] 0 (.node [12, 56, 146, 448, 65031, 65097, 65319] 0 (.node [12, 56, 146, 448, 65031, 65097, 65103, 65319] 0 .leaf .leaf) (.node [12, 146, 292, 316, 448, 65031, 65103, 65145] 0 .leaf .leaf)) (.node [14, 56, 146, 292, 316, 448, 65031, 65097] 0 (.node [12, 146, 292, 448, 65031, 65145] 0 .leaf .leaf) .leaf)))
def b7p32 : Cache := (.node [16, 56, 146, 292, 448, 65025, 65103, 65119] 0 (.node [16, 56, 146, 292, 448, 484, 65025, 65103] 0 (.node [16, 56, 146, 292, 308, 448, 65025, 65103] 0 (.node [16, 56, 64, 146, 292, 448, 65027, 65031, 65097] 0 .leaf .leaf) (.node [16, 56, 146, 292, 316, 448, 65025, 65103] 0 .leaf .leaf)) (.node [16, 56, 146, 292, 448, 65025, 65103] 0 (.node [16, 56, 146, 292, 448, 65025, 65047, 65103] 0 .leaf .leaf) .leaf)) (.node [16, 56, 146, 292, 448, 65027, 65103] 0 (.node [16, 56, 146, 292, 448, 65027, 65097, 65103] 0 (.node [16, 56, 146, 292, 448, 65025, 65103, 65145] 0 .leaf .leaf) .leaf) (.node [16, 56, 186, 292, 448, 65025, 65031, 65097, 65103] 0 (.node [16, 56, 186, 292, 448, 484, 65025, 65031, 65097] 0 .leaf .leaf) .leaf)))
def b7p33 : Cache := (.node [14, 56, 146, 292, 316, 448, 65031, 65097, 65103] 0 b7p31 b7p32)
def b7p34 : Cache := (.node [16, 186, 292, 308, 448, 65025, 65031, 65097] 0 (.node [16, 56, 292, 448, 65025, 65103, 65171] 0 (.node [16, 56, 292, 448, 65025, 65031, 65097, 65171, 65211] 0 (.node [16, 56, 186, 292, 448, 65025, 65103] 0 .leaf .leaf) (.node [16, 56, 292, 448, 65025, 65031, 65097, 65211] 0 .leaf .leaf)) (.node [16, 146, 186, 292, 448, 65025, 65031, 65103] 0 (.node [16, 56, 292, 448, 65027, 65097, 65175] 0 .leaf .leaf) .leaf)) (.node [16, 186, 292, 448, 65025, 65031, 65041, 65097] 0 (.node [16, 186, 292, 448, 484, 65025, 65031, 65097] 0 (.node [16, 186, 292, 316, 448, 65025, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [16, 186, 292, 448, 65025, 65031, 65081, 65097] 0 (.node [16, 186, 292, 448, 65025, 65031, 65047, 65097] 0 .leaf .leaf) .leaf)))
def b7p35 : Cache := (.node [16, 292, 448, 65025, 65031, 65081, 65097, 65211] 0 (.node [16, 186, 292, 448, 65025, 65031, 65103] 0 (.node [16, 186, 292, 448, 65025, 65031, 65097, 65145] 0 (.node [16, 186, 292, 448, 65025, 65031, 65097, 65103] 0 .leaf .leaf) (.node [16, 186, 292, 448, 65025, 65031, 65097, 65211] 0 .leaf .leaf)) (.node [16, 186, 292, 448, 65027, 65031, 65097] 0 (.node [16, 186, 292, 448, 65025, 65103] 0 .leaf .leaf) .leaf)) (.node [20, 56, 146, 292, 316, 448, 65031, 65047, 65097] 0 (.node [20, 56, 146, 292, 308, 448, 65031, 65047, 65097] 0 (.node [16, 292, 448, 65025, 65031, 65097, 65211] 0 .leaf .leaf) .leaf) (.node [20, 56, 146, 292, 316, 448, 65031, 65097, 65175] 0 (.node [20, 56, 146, 292, 316, 448, 65031, 65097, 65103] 0 .leaf .leaf) .leaf)))
def b7p36 : Cache := (.node [16, 186, 292, 448, 65025, 65031, 65097] 0 b7p34 b7p35)
def b7p37 : Cache := (.node [16, 56, 186, 292, 448, 65025, 65031, 65103] 0 b7p33 b7p36)
def b7p38 : Cache := (.node [20, 56, 146, 292, 448, 65031, 65097, 65103, 65175] 0 (.node [20, 56, 146, 292, 448, 65031, 65097] 0 (.node [20, 56, 146, 292, 448, 65031, 65087, 65097] 0 (.node [20, 56, 146, 292, 448, 65031, 65047, 65097, 65175] 0 .leaf .leaf) (.node [20, 56, 146, 292, 448, 65031, 65087, 65097, 65175] 0 .leaf .leaf)) (.node [20, 56, 146, 292, 448, 65031, 65097, 65103] 0 (.node [20, 56, 146, 292, 448, 65031, 65097, 65101] 0 .leaf .leaf) .leaf)) (.node [20, 56, 146, 292, 448, 65031, 65097, 65175, 65215] 0 (.node [20, 56, 146, 292, 448, 65031, 65097, 65117, 65175] 0 (.node [20, 56, 146, 292, 448, 65031, 65097, 65117] 0 .leaf .leaf) (.node [20, 56, 146, 292, 448, 65031, 65097, 65175] 0 .leaf .leaf)) (.node [20, 56, 146, 292, 448, 65031, 65097, 65175, 65471] 0 (.node [20, 56, 146, 292, 448, 65031, 65097, 65175, 65343] 0 .leaf .leaf) .leaf)))
def b7p39 : Cache := (.node [20, 56, 146, 316, 448, 65031, 65097, 65319] 0 (.node [20, 56, 146, 316, 448, 484, 65031, 65097] 0 (.node [20, 56, 146, 292, 448, 65031, 65097, 65471] 0 (.node [20, 56, 146, 292, 448, 65031, 65097, 65215] 0 .leaf .leaf) (.node [20, 56, 146, 292, 448, 65031, 65097, 65481] 0 .leaf .leaf)) (.node [20, 56, 146, 316, 448, 65031, 65097, 65175, 65319] 0 (.node [20, 56, 146, 316, 448, 484, 65031, 65097, 65175] 0 .leaf .leaf) .leaf)) (.node [20, 186, 292, 316, 448, 65031, 65097, 65175] 0 (.node [20, 56, 146, 448, 65031, 65097, 65319] 0 (.node [20, 56, 146, 448, 65031, 65097, 65175, 65319] 0 .leaf .leaf) .leaf) (.node [20, 186, 292, 448, 65031, 65097, 65175] 0 (.node [20, 186, 292, 448, 65031, 65097] 0 .leaf .leaf) .leaf)))
def b7p40 : Cache := (.node [20, 56, 146, 292, 448, 65031, 65097, 65175, 65481] 0 b7p38 b7p39)
def b7p41 : Cache := (.node [56, 68, 146, 292, 448, 484, 65025, 65103] 0 (.node [40, 146, 316, 448, 65025, 65031, 65097] 0 (.node [40, 56, 146, 292, 448, 65025, 65103] 0 (.node [22, 56, 146, 292, 448, 65031, 65097] 0 .leaf .leaf) (.node [40, 146, 292, 448, 65025, 65031, 65145] 0 .leaf .leaf)) (.node [56, 60, 146, 292, 448, 65031, 65047, 65097] 0 (.node [56, 60, 146, 292, 448, 65031, 65039, 65097] 0 .leaf .leaf) .leaf)) (.node [56, 122, 146, 292, 448, 466, 65031, 65097, 65103] 0 (.node [56, 120, 146, 292, 448, 65031, 65047, 65097] 0 (.node [56, 68, 146, 292, 448, 65025, 65103] 0 .leaf .leaf) .leaf) (.node [56, 124, 146, 292, 448, 484, 65031, 65097, 65103] 0 (.node [56, 122, 146, 292, 448, 65031, 65097, 65103] 0 .leaf .leaf) .leaf)))
def b7p42 : Cache := (.node [56, 146, 186, 292, 448, 484, 65025, 65103] 0 (.node [56, 146, 186, 292, 442, 448, 65031, 65097, 65103] 0 (.node [56, 146, 150, 292, 448, 65031, 65047, 65097] 0 (.node [56, 146, 150, 292, 448, 65031, 65039, 65097] 0 .leaf .leaf) (.node [56, 146, 186, 292, 316, 448, 65025, 65103] 0 .leaf .leaf)) (.node [56, 146, 186, 292, 448, 466, 65025, 65031, 65103] 0 (.node [56, 146, 186, 292, 442, 484, 65031, 65097] 0 .leaf .leaf) .leaf)) (.node [56, 146, 186, 292, 448, 65025, 65103] 0 (.node [56, 146, 186, 292, 448, 65025, 65081, 65103] 0 (.node [56, 146, 186, 292, 448, 65025, 65031, 65103, 65145] 0 .leaf .leaf) .leaf) (.node [56, 146, 186, 292, 448, 65025, 65103, 65211] 0 (.node [56, 146, 186, 292, 448, 65025, 65103, 65145] 0 .leaf .leaf) .leaf)))
def b7p43 : Cache := (.node [56, 124, 146, 292, 448, 65031, 65097, 65103] 0 b7p41 b7p42)
def b7p44 : Cache := (.node [22, 56, 146, 292, 448, 65031, 65047, 65097] 0 b7p40 b7p43)
def b7p45 : Cache := (.node [20, 56, 146, 292, 448, 65031, 65047, 65097] 0 b7p37 b7p44)
def b7p46 : Cache := (.node [56, 146, 186, 292, 466, 484, 65031, 65097, 65481] 0 (.node [56, 146, 186, 292, 466, 484, 65025, 65031, 65097] 0 (.node [56, 146, 186, 292, 448, 65031, 65097, 65151, 65319] 0 (.node [56, 146, 186, 292, 448, 65031, 65097, 65103, 65211] 0 .leaf .leaf) (.node [56, 146, 186, 292, 452, 65031, 65097, 65481] 0 .leaf .leaf)) (.node [56, 146, 186, 292, 466, 484, 65031, 65097, 65319] 0 (.node [56, 146, 186, 292, 466, 484, 65031, 65097, 65103] 0 .leaf .leaf) .leaf)) (.node [56, 146, 186, 292, 466, 65031, 65103, 65481] 0 (.node [56, 146, 186, 292, 466, 65031, 65097, 65103, 65481] 0 (.node [56, 146, 186, 292, 466, 484, 65031, 65097, 65499] 0 .leaf .leaf) (.node [56, 146, 186, 292, 466, 65031, 65097, 65319, 65481] 0 .leaf .leaf)) (.node [56, 146, 186, 292, 484, 506, 65031, 65097, 65481] 0 (.node [56, 146, 186, 292, 484, 504, 65031, 65097, 65481] 0 .leaf .leaf) .leaf)))
def b7p47 : Cache := (.node [56, 146, 186, 442, 484, 65031, 65097] 0 (.node [56, 146, 186, 292, 484, 65031, 65097, 65481, 65529] 0 (.node [56, 146, 186, 292, 484, 65031, 65097, 65473] 0 (.node [56, 146, 186, 292, 484, 65031, 65097, 65103, 65481] 0 .leaf .leaf) (.node [56, 146, 186, 292, 484, 65031, 65097, 65481, 65499] 0 .leaf .leaf)) (.node [56, 146, 186, 292, 484, 65031, 65103, 65481] 0 (.node [56, 146, 186, 292, 484, 65031, 65097, 65481, 65531] 0 .leaf .leaf) .leaf)) (.node [56, 146, 186, 466, 484, 65031, 65097, 65319] 0 (.node [56, 146, 186, 448, 484, 65031, 65097, 65215, 65319] 0 (.node [56, 146, 186, 448, 484, 65031, 65087, 65097, 65319] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 300, 448, 65031, 65039, 65097, 65327] 0 (.node [56, 146, 186, 484, 65031, 65097, 65319, 65481] 0 .leaf .leaf) .leaf)))
def b7p48 : Cache := (.node [56, 146, 186, 292, 484, 508, 65031, 65097, 65481] 0 b7p46 b7p47)
def b7p49 : Cache := (.node [56, 146, 292, 316, 448, 484, 65031, 65039, 65097] 0 (.node [56, 146, 292, 308, 448, 65031, 65047, 65097, 65335] 0 (.node [56, 146, 292, 308, 448, 65031, 65047, 65097, 65103] 0 (.node [56, 146, 292, 308, 448, 65025, 65103] 0 .leaf .leaf) (.node [56, 146, 292, 308, 448, 65031, 65047, 65097, 65119] 0 .leaf .leaf)) (.node [56, 146, 292, 316, 448, 466, 65025, 65103] 0 (.node [56, 146, 292, 308, 448, 65031, 65047, 65097, 65481] 0 .leaf .leaf) .leaf)) (.node [56, 146, 292, 316, 448, 65025, 65103, 65487] 0 (.node [56, 146, 292, 316, 448, 65025, 65103, 65145] 0 (.node [56, 146, 292, 316, 448, 484, 65031, 65047, 65097] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 316, 448, 65031, 65039, 65097, 65327] 0 (.node [56, 146, 292, 316, 448, 65031, 65039, 65097, 65103] 0 .leaf .leaf) .leaf)))
def b7p50 : Cache := (.node [56, 146, 292, 316, 466, 65031, 65097, 65103, 65481] 0 (.node [56, 146, 292, 316, 448, 65031, 65047, 65097, 65481] 0 (.node [56, 146, 292, 316, 448, 65031, 65047, 65097, 65335] 0 (.node [56, 146, 292, 316, 448, 65031, 65047, 65097, 65119] 0 .leaf .leaf) (.node [56, 146, 292, 316, 448, 65031, 65047, 65097, 65343] 0 .leaf .leaf)) (.node [56, 146, 292, 316, 466, 484, 65031, 65097, 65103] 0 (.node [56, 146, 292, 316, 448, 65031, 65097, 65103, 65119] 0 .leaf .leaf) .leaf)) (.node [56, 146, 292, 356, 448, 65031, 65047, 65097] 0 (.node [56, 146, 292, 316, 484, 65031, 65097, 65103, 65481] 0 (.node [56, 146, 292, 316, 466, 65031, 65103, 65481] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 380, 448, 65031, 65097, 65103] 0 (.node [56, 146, 292, 358, 448, 65031, 65097, 65103] 0 .leaf .leaf) .leaf)))
def b7p51 : Cache := (.node [56, 146, 292, 316, 448, 65031, 65047, 65097, 65103] 0 b7p49 b7p50)
def b7p52 : Cache := (.node [56, 146, 292, 302, 448, 65031, 65097, 65103] 0 b7p48 b7p51)
def b7p53 : Cache := (.node [56, 146, 292, 448, 466, 65027, 65097, 65103] 0 (.node [56, 146, 292, 448, 464, 65031, 65047, 65097, 65119] 0 (.node [56, 146, 292, 448, 452, 65031, 65039, 65097] 0 (.node [56, 146, 292, 444, 448, 65031, 65097, 65103] 0 .leaf .leaf) (.node [56, 146, 292, 448, 464, 65031, 65047, 65097, 65103] 0 .leaf .leaf)) (.node [56, 146, 292, 448, 466, 65027, 65031, 65097, 65145] 0 (.node [56, 146, 292, 448, 466, 484, 65031, 65047, 65097] 0 .leaf .leaf) .leaf)) (.node [56, 146, 292, 448, 466, 65031, 65039, 65097, 65327] 0 (.node [56, 146, 292, 448, 466, 65031, 65039, 65097, 65319] 0 (.node [56, 146, 292, 448, 466, 65029, 65097, 65103] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 466, 65031, 65047, 65097, 65119] 0 (.node [56, 146, 292, 448, 466, 65031, 65047, 65097, 65103] 0 .leaf .leaf) .leaf)))
def b7p54 : Cache := (.node [56, 146, 292, 448, 484, 65031, 65039, 65145] 0 (.node [56, 146, 292, 448, 484, 65031, 65039, 65097, 65175] 0 (.node [56, 146, 292, 448, 484, 65025, 65103, 65519] 0 (.node [56, 146, 292, 448, 484, 500, 65031, 65047, 65097] 0 .leaf .leaf) (.node [56, 146, 292, 448, 484, 65029, 65097, 65103, 65517] 0 .leaf .leaf)) (.node [56, 146, 292, 448, 484, 65031, 65039, 65097, 65327] 0 (.node [56, 146, 292, 448, 484, 65031, 65039, 65097, 65183] 0 .leaf .leaf) .leaf)) (.node [56, 146, 292, 448, 484, 65031, 65047, 65097, 65113] 0 (.node [56, 146, 292, 448, 484, 65031, 65047, 65097, 65103] 0 (.node [56, 146, 292, 448, 484, 65031, 65047, 65097] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 484, 65031, 65047, 65097, 65145] 0 (.node [56, 146, 292, 448, 484, 65031, 65047, 65097, 65119] 0 .leaf .leaf) .leaf)))
def b7p55 : Cache := (.node [56, 146, 292, 448, 466, 65031, 65097, 65103, 65135] 0 b7p53 b7p54)
def b7p56 : Cache := (.node [56, 146, 292, 448, 65025, 65041, 65103] 0 (.node [56, 146, 292, 448, 484, 65031, 65097, 65103, 65519] 0 (.node [56, 146, 292, 448, 484, 65031, 65097, 65103, 65119] 0 (.node [56, 146, 292, 448, 484, 65031, 65071, 65097] 0 .leaf .leaf) (.node [56, 146, 292, 448, 484, 65031, 65097, 65103, 65405] 0 .leaf .leaf)) (.node [56, 146, 292, 448, 500, 65031, 65097, 65103] 0 (.node [56, 146, 292, 448, 500, 65031, 65047, 65097] 0 .leaf .leaf) .leaf)) (.node [56, 146, 292, 448, 65025, 65103, 65119] 0 (.node [56, 146, 292, 448, 65025, 65081, 65103, 65211] 0 (.node [56, 146, 292, 448, 65025, 65047, 65103] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65025, 65103, 65145, 65391] 0 (.node [56, 146, 292, 448, 65025, 65103, 65145, 65175] 0 .leaf .leaf) .leaf)))
def b7p57 : Cache := (.node [56, 146, 292, 448, 65027, 65097, 65103, 65487] 0 (.node [56, 146, 292, 448, 65027, 65039, 65097] 0 (.node [56, 146, 292, 448, 65025, 65103, 65405] 0 (.node [56, 146, 292, 448, 65025, 65103, 65211] 0 .leaf .leaf) (.node [56, 146, 292, 448, 65025, 65103, 65519] 0 .leaf .leaf)) (.node [56, 146, 292, 448, 65027, 65097, 65103, 65145] 0 (.node [56, 146, 292, 448, 65027, 65047, 65097] 0 .leaf .leaf) .leaf)) (.node [56, 146, 292, 448, 65029, 65097, 65103, 65145] 0 (.node [56, 146, 292, 448, 65029, 65095, 65097] 0 (.node [56, 146, 292, 448, 65029, 65031, 65145, 65481] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65029, 65103, 65389, 65481] 0 (.node [56, 146, 292, 448, 65029, 65103, 65145] 0 .leaf .leaf) .leaf)))
def b7p58 : Cache := (.node [56, 146, 292, 448, 65025, 65103, 65145, 65405] 0 b7p56 b7p57)
def b7p59 : Cache := (.node [56, 146, 292, 448, 484, 65031, 65047, 65097, 65175] 0 b7p55 b7p58)
def b7p60 : Cache := (.node [56, 146, 292, 442, 448, 65031, 65097, 65103] 0 b7p52 b7p59)
def b7p61 : Cache := (.node [56, 146, 186, 292, 448, 65027, 65097, 65103] 0 b7p45 b7p60)
def b7p62 : Cache := (.node [12, 56, 146, 300, 316, 448, 65031, 65097, 65103] 0 b7p30 b7p61)
def b7p63 : Cache := (.node [56, 146, 292, 448, 65031, 65039, 65097, 65101] 0 (.node [56, 146, 292, 448, 65031, 65035, 65097] 0 (.node [56, 146, 292, 448, 65031, 65035, 65039, 65097] 0 (.node [56, 146, 292, 448, 65029, 65103, 65481, 65517] 0 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65035, 65087, 65099] 0 .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65037, 65097, 65101] 0 (.node [56, 146, 292, 448, 65031, 65035, 65099] 0 .leaf .leaf) .leaf)) (.node [56, 146, 292, 448, 65031, 65039, 65097, 65145, 65319] 0 (.node [56, 146, 292, 448, 65031, 65039, 65097, 65103, 65183] 0 (.node [56, 146, 292, 448, 65031, 65039, 65097, 65103, 65175] 0 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65039, 65097, 65103, 65327] 0 .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65039, 65097, 65175, 65327] 0 (.node [56, 146, 292, 448, 65031, 65039, 65097, 65145, 65327] 0 .leaf .leaf) .leaf)))
def b7p64 : Cache := (.node [56, 146, 292, 448, 65031, 65047, 65097, 65101] 0 (.node [56, 146, 292, 448, 65031, 65039, 65145, 65327] 0 (.node [56, 146, 292, 448, 65031, 65039, 65103, 65145] 0 (.node [56, 146, 292, 448, 65031, 65039, 65097, 65327] 0 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65039, 65145, 65319] 0 .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65047, 65095, 65097] 0 (.node [56, 146, 292, 448, 65031, 65039, 65145, 65529] 0 .leaf .leaf) .leaf)) (.node [56, 146, 292, 448, 65031, 65047, 65097, 65103, 65119] 0 (.node [56, 146, 292, 448, 65031, 65047, 65097, 65103, 65113] 0 (.node [56, 146, 292, 448, 65031, 65047, 65097, 65103] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65047, 65097, 65103, 65175] 0 (.node [56, 146, 292, 448, 65031, 65047, 65097, 65103, 65145] 0 .leaf .leaf) .leaf)))
def b7p65 : Cache := (.node [56, 146, 292, 448, 65031, 65039, 65097, 65183, 65327] 0 b7p63 b7p64)
def b7p66 : Cache := (.node [56, 146, 292, 448, 65031, 65047, 65103, 65113] 0 (.node [56, 146, 292, 448, 65031, 65047, 65097, 65119, 65175] 0 (.node [56, 146, 292, 448, 65031, 65047, 65097, 65119] 0 (.node [56, 146, 292, 448, 65031, 65047, 65097, 65113, 65119] 0 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65047, 65097, 65119, 65145] 0 .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65047, 65097, 65319, 65481] 0 (.node [56, 146, 292, 448, 65031, 65047, 65097, 65303] 0 .leaf .leaf) .leaf)) (.node [56, 146, 292, 448, 65031, 65047, 65113, 65481] 0 (.node [56, 146, 292, 448, 65031, 65047, 65103, 65481] 0 (.node [56, 146, 292, 448, 65031, 65047, 65103, 65145] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65047, 65145, 65481] 0 (.node [56, 146, 292, 448, 65031, 65047, 65119, 65481] 0 .leaf .leaf) .leaf)))
def b7p67 : Cache := (.node [56, 146, 292, 448, 65031, 65087, 65103, 65145, 65175] 0 (.node [56, 146, 292, 448, 65031, 65071, 65097, 65327] 0 (.node [56, 146, 292, 448, 65031, 65071, 65097, 65103] 0 (.node [56, 146, 292, 448, 65031, 65063, 65145, 65481] 0 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65071, 65097, 65135] 0 .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65087, 65101, 65145] 0 (.node [56, 146, 292, 448, 65031, 65087, 65099, 65483] 0 .leaf .leaf) .leaf)) (.node [56, 146, 292, 448, 65031, 65097, 65103, 65135, 65145] 0 (.node [56, 146, 292, 448, 65031, 65097, 65103, 65119, 65145] 0 (.node [56, 146, 292, 448, 65031, 65097, 65103, 65119] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65103, 65147] 0 (.node [56, 146, 292, 448, 65031, 65097, 65103, 65145, 65175] 0 .leaf .leaf) .leaf)))
def b7p68 : Cache := (.node [56, 146, 292, 448, 65031, 65055, 65097, 65119] 0 b7p66 b7p67)
def b7p69 : Cache := (.node [56, 146, 292, 448, 65031, 65047, 65097, 65111] 0 b7p65 b7p68)
def b7p70 : Cache := (.node [56, 146, 292, 448, 65031, 65097, 65135, 65513] 0 (.node [56, 146, 292, 448, 65031, 65097, 65111] 0 (.node [56, 146, 292, 448, 65031, 65097, 65103, 65327] 0 (.node [56, 146, 292, 448, 65031, 65097, 65103, 65211] 0 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65103, 65447] 0 .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65097, 65127] 0 (.node [56, 146, 292, 448, 65031, 65097, 65119] 0 .leaf .leaf) .leaf)) (.node [56, 146, 292, 450, 466, 502, 65031, 65097] 0 (.node [56, 146, 292, 450, 466, 484, 65031, 65097] 0 (.node [56, 146, 292, 448, 65031, 65097, 65211] 0 .leaf .leaf) (.node [56, 146, 292, 450, 466, 486, 65031, 65097] 0 .leaf .leaf)) (.node [56, 146, 292, 450, 466, 65031, 65097, 65481] 0 (.node [56, 146, 292, 450, 466, 65031, 65097, 65103] 0 .leaf .leaf) .leaf)))
def b7p71 : Cache := (.node [56, 146, 292, 450, 502, 65031, 65097] 0 (.node [56, 146, 292, 450, 486, 502, 65031, 65097] 0 (.node [56, 146, 292, 450, 484, 65031, 65097, 65481] 0 (.node [56, 146, 292, 450, 484, 502, 65031, 65097] 0 .leaf .leaf) (.node [56, 146, 292, 450, 484, 65031, 65097, 65483] 0 .leaf .leaf)) (.node [56, 146, 292, 450, 486, 65031, 65097, 65483] 0 (.node [56, 146, 292, 450, 486, 65031, 65097, 65481] 0 .leaf .leaf) .leaf)) (.node [56, 146, 292, 450, 65031, 65097, 65103, 65151] 0 (.node [56, 146, 292, 450, 65031, 65097, 65103, 65145] 0 (.node [56, 146, 292, 450, 65031, 65087, 65097, 65483] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 450, 65031, 65097, 65103, 65483] 0 (.node [56, 146, 292, 450, 65031, 65097, 65103, 65481] 0 .leaf .leaf) .leaf)))
def b7p72 : Cache := (.node [56, 146, 292, 450, 466, 65031, 65097, 65483] 0 b7p70 b7p71)
def b7p73 : Cache := (.node [56, 146, 292, 452, 466, 484, 65031, 65097] 0 (.node [56, 146, 292, 450, 65031, 65099, 65481] 0 (.node [56, 146, 292, 450, 65031, 65097, 65481, 65483] 0 (.node [56, 146, 292, 450, 65031, 65097, 65481] 0 .leaf .leaf) (.node [56, 146, 292, 450, 65031, 65097, 65483] 0 .leaf .leaf)) (.node [56, 146, 292, 452, 466, 470, 65031, 65097] 0 (.node [56, 146, 292, 452, 464, 65031, 65097] 0 .leaf .leaf) .leaf)) (.node [56, 146, 292, 452, 466, 65031, 65097] 0 (.node [56, 146, 292, 452, 466, 65031, 65087, 65097] 0 (.node [56, 146, 292, 452, 466, 502, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 452, 466, 65031, 65097, 65481] 0 (.node [56, 146, 292, 452, 466, 65031, 65097, 65103] 0 .leaf .leaf) .leaf)))
def b7p74 : Cache := (.node [56, 146, 292, 452, 65031, 65097, 65481, 65485] 0 (.node [56, 146, 292, 452, 65031, 65097, 65103, 65481] 0 (.node [56, 146, 292, 452, 484, 65031, 65097, 65481] 0 (.node [56, 146, 292, 452, 484, 65031, 65097, 65479, 65481] 0 .leaf .leaf) (.node [56, 146, 292, 452, 484, 65031, 65097, 65481, 65487] 0 .leaf .leaf)) (.node [56, 146, 292, 452, 65031, 65097, 65481] 0 (.node [56, 146, 292, 452, 65031, 65097, 65479, 65481] 0 .leaf .leaf) .leaf)) (.node [56, 146, 292, 452, 65031, 65101, 65481] 0 (.node [56, 146, 292, 452, 65031, 65097, 65481, 65517] 0 (.node [56, 146, 292, 452, 65031, 65097, 65481, 65487] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 464, 484, 65031, 65047, 65097] 0 (.node [56, 146, 292, 454, 466, 65031, 65097] 0 .leaf .leaf) .leaf)))
def b7p75 : Cache := (.node [56, 146, 292, 452, 470, 65031, 65097, 65481] 0 b7p73 b7p74)
def b7p76 : Cache := (.node [56, 146, 292, 450, 65031, 65097, 65151] 0 b7p72 b7p75)
def b7p77 : Cache := (.node [56, 146, 292, 448, 65031, 65097, 65103, 65149] 0 b7p69 b7p76)
def b7p78 : Cache := (.node [56, 146, 292, 466, 484, 486, 65031, 65097] 0 (.node [56, 146, 292, 466, 470, 484, 65031, 65097] 0 (.node [56, 146, 292, 464, 65031, 65097, 65103, 65481] 0 (.node [56, 146, 292, 464, 65031, 65047, 65097, 65481] 0 .leaf .leaf) (.node [56, 146, 292, 464, 65031, 65097, 65473] 0 .leaf .leaf)) (.node [56, 146, 292, 466, 480, 65031, 65097, 65103] 0 (.node [56, 146, 292, 466, 470, 65031, 65097, 65481] 0 .leaf .leaf) .leaf)) (.node [56, 146, 292, 466, 484, 65031, 65087, 65097, 65175] 0 (.node [56, 146, 292, 466, 484, 65031, 65039, 65097] 0 (.node [56, 146, 292, 466, 484, 65025, 65103] 0 .leaf .leaf) (.node [56, 146, 292, 466, 484, 65031, 65047, 65097] 0 .leaf .leaf)) (.node [56, 146, 292, 466, 484, 65031, 65097, 65103, 65145] 0 (.node [56, 146, 292, 466, 484, 65031, 65097] 0 .leaf .leaf) .leaf)))
def b7p79 : Cache := (.node [56, 146, 292, 466, 484, 65031, 65097, 65481, 65495] 0 (.node [56, 146, 292, 466, 484, 65031, 65097, 65103, 65511] 0 (.node [56, 146, 292, 466, 484, 65031, 65097, 65103, 65487] 0 (.node [56, 146, 292, 466, 484, 65031, 65097, 65103, 65479] 0 .leaf .leaf) (.node [56, 146, 292, 466, 484, 65031, 65097, 65103, 65495] 0 .leaf .leaf)) (.node [56, 146, 292, 466, 484, 65031, 65097, 65103, 65519] 0 (.node [56, 146, 292, 466, 484, 65031, 65097, 65103, 65517] 0 .leaf .leaf) .leaf)) (.node [56, 146, 292, 466, 484, 65031, 65097, 65499, 65517] 0 (.node [56, 146, 292, 466, 484, 65031, 65097, 65491] 0 (.node [56, 146, 292, 466, 484, 65031, 65097, 65481, 65511] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 466, 484, 65031, 65103, 65145] 0 (.node [56, 146, 292, 466, 484, 65031, 65099] 0 .leaf .leaf) .leaf)))
def b7p80 : Cache := (.node [56, 146, 292, 466, 484, 65031, 65097, 65103, 65391] 0 b7p78 b7p79)
def b7p81 : Cache := (.node [56, 146, 292, 466, 65029, 65031, 65097, 65481] 0 (.node [56, 146, 292, 466, 506, 65031, 65097, 65481] 0 (.node [56, 146, 292, 466, 498, 65031, 65097, 65481] 0 (.node [56, 146, 292, 466, 492, 65031, 65097] 0 .leaf .leaf) (.node [56, 146, 292, 466, 506, 65031, 65097, 65103, 65481] 0 .leaf .leaf)) (.node [56, 146, 292, 466, 65027, 65031, 65097, 65481] 0 (.node [56, 146, 292, 466, 508, 65031, 65097, 65481] 0 .leaf .leaf) .leaf)) (.node [56, 146, 292, 466, 65031, 65097, 65103, 65319, 65481] 0 (.node [56, 146, 292, 466, 65031, 65063, 65097, 65481] 0 (.node [56, 146, 292, 466, 65031, 65047, 65097, 65481] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 466, 65031, 65097, 65103, 65391, 65481] 0 (.node [56, 146, 292, 466, 65031, 65097, 65103, 65319, 65487] 0 .leaf .leaf) .leaf)))
def b7p82 : Cache := (.node [56, 146, 292, 466, 65031, 65097, 65483] 0 (.node [56, 146, 292, 466, 65031, 65097, 65475] 0 (.node [56, 146, 292, 466, 65031, 65097, 65103, 65487, 65499] 0 (.node [56, 146, 292, 466, 65031, 65097, 65103, 65481, 65503] 0 .leaf .leaf) (.node [56, 146, 292, 466, 65031, 65097, 65447] 0 .leaf .leaf)) (.node [56, 146, 292, 466, 65031, 65097, 65481, 65531] 0 (.node [56, 146, 292, 466, 65031, 65097, 65481, 65483] 0 .leaf .leaf) .leaf)) (.node [56, 146, 292, 466, 65031, 65103, 65145, 65481] 0 (.node [56, 146, 292, 466, 65031, 65101, 65481] 0 (.node [56, 146, 292, 466, 65031, 65099, 65481] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 466, 65031, 65103, 65225] 0 (.node [56, 146, 292, 466, 65031, 65103, 65175, 65481] 0 .leaf .leaf) .leaf)))
def b7p83 : Cache := (.node [56, 146, 292, 466, 65031, 65097, 65103, 65481, 65495] 0 b7p81 b7p82)
def b7p84 : Cache := (.node [56, 146, 292, 466, 486, 65031, 65097] 0 b7p80 b7p83)
def b7p85 : Cache := (.node [56, 146, 292, 470, 65031, 65097, 65481] 0 (.node [56, 146, 292, 466, 65031, 65103, 65481, 65487] 0 (.node [56, 146, 292, 466, 65031, 65103, 65389, 65481] 0 (.node [56, 146, 292, 466, 65031, 65103, 65247, 65481] 0 .leaf .leaf) (.node [56, 146, 292, 466, 65031, 65103, 65391, 65481] 0 .leaf .leaf)) (.node [56, 146, 292, 466, 65031, 65103, 65481, 65517] 0 (.node [56, 146, 292, 466, 65031, 65103, 65481, 65503] 0 .leaf .leaf) .leaf)) (.node [56, 146, 292, 480, 65031, 65097, 65103, 65481] 0 (.node [56, 146, 292, 480, 65031, 65097, 65103, 65151] 0 (.node [56, 146, 292, 480, 498, 65031, 65097, 65103] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 484, 65031, 65047, 65097, 65481] 0 (.node [56, 146, 292, 480, 65031, 65097, 65103, 65513] 0 .leaf .leaf) .leaf)))
def b7p86 : Cache := (.node [56, 146, 292, 484, 65031, 65099, 65483] 0 (.node [56, 146, 292, 484, 65031, 65097, 65481, 65485] 0 (.node [56, 146, 292, 484, 65031, 65097, 65103, 65481, 65519] 0 (.node [56, 146, 292, 484, 65031, 65097, 65103, 65481, 65511] 0 .leaf .leaf) (.node [56, 146, 292, 484, 65031, 65097, 65481, 65483] 0 .leaf .leaf)) (.node [56, 146, 292, 484, 65031, 65099, 65481] 0 (.node [56, 146, 292, 484, 65031, 65097, 65483] 0 .leaf .leaf) .leaf)) (.node [56, 146, 292, 484, 65031, 65103, 65389, 65481] 0 (.node [56, 146, 292, 484, 65031, 65103, 65175, 65481] 0 (.node [56, 146, 292, 484, 65031, 65101, 65481] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 484, 65031, 65103, 65481, 65487] 0 (.node [56, 146, 292, 484, 65031, 65103, 65391, 65481] 0 .leaf .leaf) .leaf)))
def b7p87 : Cache := (.node [56, 146, 292, 484, 65031, 65097, 65103, 65391, 65481] 0 b7p85 b7p86)
def b7p88 : Cache := (.node [56, 146, 300, 448, 65031, 65039, 65097, 65327] 0 (.node [56, 146, 294, 484, 65031, 65097, 65481] 0 (.node [56, 146, 292, 486, 65031, 65097, 65483] 0 (.node [56, 146, 292, 486, 65031, 65097, 65481] 0 .leaf .leaf) (.node [56, 146, 294, 466, 484, 65031, 65097] 0 .leaf .leaf)) (.node [56, 146, 300, 448, 65031, 65039, 65097, 65319] 0 (.node [56, 146, 300, 448, 65027, 65031, 65097] 0 .leaf .leaf) .leaf)) (.node [56, 146, 300, 484, 504, 65031, 65097] 0 (.node [56, 146, 300, 466, 492, 65031, 65097] 0 (.node [56, 146, 300, 466, 484, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [56, 146, 308, 448, 65031, 65047, 65097, 65319] 0 (.node [56, 146, 308, 448, 484, 65031, 65047, 65097] 0 .leaf .leaf) .leaf)))
def b7p89 : Cache := (.node [56, 146, 316, 448, 466, 65031, 65087, 65097, 65319] 0 (.node [56, 146, 316, 438, 466, 484, 65031, 65097] 0 (.node [56, 146, 308, 466, 484, 65031, 65097] 0 (.node [56, 146, 308, 464, 484, 65031, 65097] 0 .leaf .leaf) (.node [56, 146, 308, 484, 504, 65031, 65097] 0 .leaf .leaf)) (.node [56, 146, 316, 446, 484, 504, 65031, 65097] 0 (.node [56, 146, 316, 446, 466, 484, 65031, 65097] 0 .leaf .leaf) .leaf)) (.node [56, 146, 316, 448, 484, 65031, 65087, 65097, 65175] 0 (.node [56, 146, 316, 448, 484, 65031, 65047, 65097] 0 (.node [56, 146, 316, 448, 484, 65031, 65039, 65097] 0 .leaf .leaf) .leaf) (.node [56, 146, 316, 448, 65031, 65039, 65097, 65319] 0 (.node [56, 146, 316, 448, 484, 65031, 65097, 65103, 65145] 0 .leaf .leaf) .leaf)))
def b7p90 : Cache := (.node [56, 146, 308, 448, 65031, 65087, 65097, 65319] 0 b7p88 b7p89)
def b7p91 : Cache := (.node [56, 146, 292, 484, 65031, 65103, 65481, 65519] 0 b7p87 b7p90)
def b7p92 : Cache := (.node [56, 146, 292, 466, 65031, 65103, 65243, 65481] 0 b7p84 b7p91)
def b7p93 : Cache := (.node [56, 146, 292, 464, 484, 65031, 65097, 65103] 0 b7p77 b7p92)
def b7p94 : Cache := (.node [56, 146, 316, 448, 65031, 65097, 65151, 65319] 0 (.node [56, 146, 316, 448, 65031, 65097, 65103, 65145, 65319] 0 (.node [56, 146, 316, 448, 65031, 65063, 65097, 65481] 0 (.node [56, 146, 316, 448, 65031, 65047, 65097, 65319] 0 .leaf .leaf) (.node [56, 146, 316, 448, 65031, 65097, 65103, 65135] 0 .leaf .leaf)) (.node [56, 146, 316, 448, 65031, 65097, 65135] 0 (.node [56, 146, 316, 448, 65031, 65097, 65103, 65151, 65319] 0 .leaf .leaf) .leaf)) (.node [56, 146, 316, 466, 484, 65025, 65031, 65097] 0 (.node [56, 146, 316, 466, 484, 502, 65031, 65097] 0 (.node [56, 146, 316, 448, 65031, 65097, 65215, 65319] 0 .leaf .leaf) (.node [56, 146, 316, 466, 484, 510, 65031, 65097] 0 .leaf .leaf)) (.node [56, 146, 316, 466, 484, 65031, 65097, 65103] 0 (.node [56, 146, 316, 466, 484, 65031, 65087, 65097] 0 .leaf .leaf) .leaf)))
def b7p95 : Cache := (.node [56, 146, 316, 484, 502, 504, 65031, 65097] 0 (.node [56, 146, 316, 480, 65031, 65097, 65103] 0 (.node [56, 146, 316, 466, 65031, 65097, 65319, 65481] 0 (.node [56, 146, 316, 466, 484, 65031, 65097, 65343] 0 .leaf .leaf) (.node [56, 146, 316, 480, 484, 65031, 65097] 0 .leaf .leaf)) (.node [56, 146, 316, 480, 65031, 65097, 65513] 0 (.node [56, 146, 316, 480, 65031, 65097, 65343] 0 .leaf .leaf) .leaf)) (.node [56, 146, 356, 65031, 65097, 65319, 65481] 0 (.node [56, 146, 316, 484, 65031, 65103, 65481] 0 (.node [56, 146, 316, 484, 65031, 65097, 65319, 65481] 0 .leaf .leaf) .leaf) (.node [56, 146, 420, 484, 504, 65031, 65097] 0 (.node [56, 146, 420, 466, 65031, 65097, 65319] 0 .leaf .leaf) .leaf)))
def b7p96 : Cache := (.node [56, 146, 316, 466, 484, 65031, 65097, 65319] 0 b7p94 b7p95)
def b7p97 : Cache := (.node [56, 146, 448, 484, 65031, 65097, 65103, 65145, 65319] 0 (.node [56, 146, 448, 484, 65031, 65039, 65097, 65319] 0 (.node [56, 146, 446, 484, 506, 65031, 65097] 0 (.node [56, 146, 442, 484, 65031, 65097] 0 .leaf .leaf) (.node [56, 146, 448, 484, 65029, 65097, 65319, 65517] 0 .leaf .leaf)) (.node [56, 146, 448, 484, 65031, 65047, 65097, 65319] 0 (.node [56, 146, 448, 484, 65031, 65039, 65097, 65327] 0 .leaf .leaf) .leaf)) (.node [56, 146, 466, 484, 502, 65031, 65097, 65319] 0 (.node [56, 146, 464, 484, 65031, 65097, 65319] 0 (.node [56, 146, 452, 466, 65031, 65097, 65319] 0 .leaf .leaf) .leaf) (.node [56, 146, 466, 484, 65031, 65097, 65103, 65319] 0 (.node [56, 146, 466, 484, 65031, 65087, 65097, 65319] 0 .leaf .leaf) .leaf)))
def b7p98 : Cache := (.node [56, 146, 466, 484, 65031, 65097, 65319, 65511] 0 (.node [56, 146, 466, 484, 65031, 65097, 65319, 65463] 0 (.node [56, 146, 466, 484, 65031, 65097, 65319, 65389] 0 (.node [56, 146, 466, 484, 65031, 65097, 65319, 65343] 0 .leaf .leaf) (.node [56, 146, 466, 484, 65031, 65097, 65319, 65391] 0 .leaf .leaf)) (.node [56, 146, 466, 484, 65031, 65097, 65319, 65495] 0 (.node [56, 146, 466, 484, 65031, 65097, 65319, 65479] 0 .leaf .leaf) .leaf)) (.node [56, 146, 484, 65031, 65097, 65103, 65319, 65481] 0 (.node [56, 146, 466, 484, 65031, 65097, 65319, 65527] 0 (.node [56, 146, 466, 484, 65031, 65097, 65319, 65517] 0 .leaf .leaf) .leaf) (.node [56, 146, 484, 65031, 65097, 65319, 65391, 65481] 0 (.node [56, 146, 484, 65031, 65097, 65319, 65389, 65481] 0 .leaf .leaf) .leaf)))
def b7p99 : Cache := (.node [56, 146, 466, 484, 65031, 65097, 65317] 0 b7p97 b7p98)
def b7p100 : Cache := (.node [56, 146, 438, 466, 484, 65031, 65097, 65319] 0 b7p96 b7p99)
def b7p101 : Cache := (.node [56, 186, 210, 292, 448, 65031, 65097, 65103] 0 (.node [56, 150, 292, 448, 466, 65031, 65097, 65103] 0 (.node [56, 146, 484, 65031, 65103, 65319, 65481] 0 (.node [56, 146, 484, 65031, 65097, 65319, 65481, 65519] 0 .leaf .leaf) (.node [56, 150, 186, 292, 448, 65031, 65097, 65103] 0 .leaf .leaf)) (.node [56, 178, 292, 448, 466, 65031, 65097, 65103] 0 (.node [56, 154, 292, 448, 65031, 65097, 65103, 65175] 0 .leaf .leaf) .leaf)) (.node [56, 186, 292, 446, 448, 65031, 65097, 65103, 65175] 0 (.node [56, 186, 292, 402, 448, 65031, 65097, 65103] 0 (.node [56, 186, 292, 316, 448, 466, 65025, 65031, 65097] 0 .leaf .leaf) (.node [56, 186, 292, 438, 448, 65031, 65097, 65103, 65175] 0 .leaf .leaf)) (.node [56, 186, 292, 448, 466, 506, 65031, 65097, 65103] 0 (.node [56, 186, 292, 448, 464, 65025, 65031, 65097] 0 .leaf .leaf) .leaf)))
def b7p102 : Cache := (.node [56, 186, 292, 448, 466, 65031, 65097, 65103, 65275] 0 (.node [56, 186, 292, 448, 466, 65031, 65097, 65103, 65175] 0 (.node [56, 186, 292, 448, 466, 65025, 65103] 0 (.node [56, 186, 292, 448, 466, 65025, 65031, 65103] 0 .leaf .leaf) (.node [56, 186, 292, 448, 466, 65027, 65031, 65097] 0 .leaf .leaf)) (.node [56, 186, 292, 448, 466, 65031, 65097, 65103, 65247] 0 (.node [56, 186, 292, 448, 466, 65031, 65097, 65103, 65243] 0 .leaf .leaf) .leaf)) (.node [56, 186, 292, 448, 484, 65031, 65047, 65097] 0 (.node [56, 186, 292, 448, 466, 65031, 65097, 65103, 65499] 0 (.node [56, 186, 292, 448, 466, 65031, 65097, 65103, 65319] 0 .leaf .leaf) .leaf) (.node [56, 186, 292, 448, 65025, 65031, 65041, 65097] 0 (.node [56, 186, 292, 448, 484, 65031, 65097, 65103, 65175] 0 .leaf .leaf) .leaf)))
def b7p103 : Cache := (.node [56, 186, 292, 448, 466, 65025, 65031, 65097, 65175] 0 b7p101 b7p102)
def b7p104 : Cache := (.node [56, 186, 292, 448, 65031, 65047, 65097, 65319] 0 (.node [56, 186, 292, 448, 65027, 65097, 65175] 0 (.node [56, 186, 292, 448, 65025, 65103, 65171] 0 (.node [56, 186, 292, 448, 65025, 65031, 65097, 65145, 65175] 0 .leaf .leaf) (.node [56, 186, 292, 448, 65025, 65103, 65175] 0 .leaf .leaf)) (.node [56, 186, 292, 448, 65031, 65047, 65097, 65119] 0 (.node [56, 186, 292, 448, 65031, 65047, 65097, 65103] 0 .leaf .leaf) .leaf)) (.node [56, 186, 292, 448, 65031, 65087, 65097, 65103, 65175] 0 (.node [56, 186, 292, 448, 65031, 65047, 65097, 65481] 0 (.node [56, 186, 292, 448, 65031, 65047, 65097, 65335] 0 .leaf .leaf) .leaf) (.node [56, 186, 292, 448, 65031, 65097, 65103, 65171] 0 (.node [56, 186, 292, 448, 65031, 65097, 65103, 65151, 65175] 0 .leaf .leaf) .leaf)))
def b7p105 : Cache := (.node [56, 186, 292, 466, 65031, 65103, 65481] 0 (.node [56, 186, 292, 466, 484, 65025, 65031, 65097] 0 (.node [56, 186, 292, 448, 65031, 65097, 65103, 65175, 65463] 0 (.node [56, 186, 292, 448, 65031, 65097, 65103, 65175, 65215] 0 .leaf .leaf) (.node [56, 186, 292, 448, 65031, 65097, 65103, 65175, 65481] 0 .leaf .leaf)) (.node [56, 186, 292, 466, 65031, 65097, 65103, 65481] 0 (.node [56, 186, 292, 466, 484, 65031, 65097, 65103] 0 .leaf .leaf) .leaf)) (.node [56, 186, 402, 448, 484, 65031, 65097] 0 (.node [56, 186, 316, 448, 65031, 65097, 65175, 65319] 0 (.node [56, 186, 316, 448, 484, 65031, 65097, 65175] 0 .leaf .leaf) .leaf) (.node [56, 186, 438, 448, 484, 65031, 65097, 65175] 0 (.node [56, 186, 402, 484, 65031, 65097] 0 .leaf .leaf) .leaf)))
def b7p106 : Cache := (.node [56, 186, 292, 448, 65031, 65097, 65103, 65175] 0 b7p104 b7p105)
def b7p107 : Cache := (.node [56, 186, 292, 448, 65025, 65031, 65047, 65097] 0 b7p103 b7p106)
def b7p108 : Cache := (.node [56, 146, 484, 65031, 65097, 65319, 65481, 65511] 0 b7p100 b7p107)
def b7p109 : Cache := (.node [56, 210, 292, 448, 65031, 65097, 65103, 65175] 0 (.node [56, 186, 448, 484, 65031, 65097, 65175, 65319] 0 (.node [56, 186, 446, 466, 484, 65031, 65097] 0 (.node [56, 186, 446, 448, 484, 65031, 65097, 65175] 0 .leaf .leaf) (.node [56, 186, 448, 466, 484, 65031, 65097, 65319] 0 .leaf .leaf)) (.node [56, 186, 466, 484, 65031, 65097, 65319] 0 (.node [56, 186, 448, 484, 65031, 65097, 65175, 65463] 0 .leaf .leaf) .leaf)) (.node [56, 292, 448, 466, 65025, 65103, 65175] 0 (.node [56, 292, 402, 448, 65031, 65047, 65097] 0 (.node [56, 292, 402, 442, 448, 65031, 65097, 65103] 0 .leaf .leaf) (.node [56, 292, 448, 466, 484, 65031, 65097, 65103, 65175] 0 .leaf .leaf)) (.node [56, 292, 448, 466, 65031, 65039, 65097, 65175] 0 (.node [56, 292, 448, 466, 65027, 65097, 65175] 0 .leaf .leaf) .leaf)))
def b7p110 : Cache := (.node [56, 292, 448, 65027, 65097, 65145, 65175] 0 (.node [56, 292, 448, 466, 65031, 65097, 65103, 65175, 65487] 0 (.node [56, 292, 448, 466, 65031, 65097, 65103, 65175] 0 (.node [56, 292, 448, 466, 65031, 65047, 65097, 65175] 0 .leaf .leaf) (.node [56, 292, 448, 466, 65031, 65097, 65103, 65175, 65391] 0 .leaf .leaf)) (.node [56, 292, 448, 65025, 65103, 65171, 65211] 0 (.node [56, 292, 448, 466, 65031, 65097, 65103, 65175, 65495] 0 .leaf .leaf) .leaf)) (.node [56, 292, 448, 65027, 65097, 65175, 65495] 0 (.node [56, 292, 448, 65027, 65097, 65175, 65481] 0 (.node [56, 292, 448, 65027, 65097, 65175, 65215] 0 .leaf .leaf) .leaf) (.node [56, 292, 448, 65031, 65097, 65103, 65171, 65211] 0 (.node [56, 292, 448, 65031, 65047, 65097, 65171] 0 .leaf .leaf) .leaf)))
def b7p111 : Cache := (.node [56, 292, 448, 466, 65031, 65039, 65097, 65183] 0 b7p109 b7p110)
def b7p112 : Cache := (.node [56, 316, 448, 65031, 65097, 65171, 65389] 0 (.node [56, 292, 466, 65031, 65103, 65175, 65481] 0 (.node [56, 292, 466, 65031, 65097, 65103, 65175, 65481] 0 (.node [56, 292, 466, 65031, 65097, 65103, 65175, 65479] 0 .leaf .leaf) (.node [56, 292, 466, 65031, 65097, 65103, 65175, 65487] 0 .leaf .leaf)) (.node [56, 316, 448, 484, 65031, 65097, 65171] 0 (.node [56, 316, 448, 466, 484, 65031, 65097, 65175] 0 .leaf .leaf) .leaf)) (.node [56, 402, 442, 484, 65031, 65097] 0 (.node [56, 402, 442, 448, 484, 65031, 65097] 0 (.node [56, 316, 466, 484, 65031, 65097, 65175] 0 .leaf .leaf) .leaf) (.node [56, 402, 448, 484, 65031, 65097, 65431] 0 (.node [56, 402, 448, 484, 65031, 65097, 65175] 0 .leaf .leaf) .leaf)))
def b7p113 : Cache := (.node [56, 402, 484, 65031, 65097, 65511] 0 (.node [56, 402, 484, 65031, 65097, 65175] 0 (.node [56, 402, 484, 65031, 65097] 0 (.node [56, 402, 466, 484, 65031, 65097] 0 .leaf .leaf) (.node [56, 402, 484, 65031, 65097, 65103] 0 .leaf .leaf)) (.node [56, 402, 484, 65031, 65097, 65479] 0 (.node [56, 402, 484, 65031, 65097, 65431] 0 .leaf .leaf) .leaf)) (.node [56, 420, 448, 65031, 65097, 65175, 65243] 0 (.node [56, 420, 448, 466, 65031, 65097, 65175] 0 (.node [56, 402, 484, 65031, 65097, 65517] 0 .leaf .leaf) .leaf) (.node [56, 420, 466, 65031, 65097, 65175] 0 (.node [56, 420, 466, 65031, 65097, 65103] 0 .leaf .leaf) .leaf)))
def b7p114 : Cache := (.node [56, 402, 448, 484, 65031, 65097, 65511] 0 b7p112 b7p113)
def b7p115 : Cache := (.node [56, 292, 466, 484, 65031, 65097, 65103, 65175] 0 b7p111 b7p114)
def b7p116 : Cache := (.node [146, 186, 292, 448, 65025, 65031, 65103, 65145] 0 (.node [56, 448, 466, 484, 65031, 65097, 65175, 65319] 0 (.node [56, 438, 466, 484, 65031, 65097, 65495] 0 (.node [56, 438, 466, 484, 65031, 65097, 65175] 0 .leaf .leaf) (.node [56, 438, 466, 484, 65031, 65097, 65511] 0 .leaf .leaf)) (.node [56, 466, 484, 65031, 65097, 65175, 65463] 0 (.node [56, 466, 484, 65031, 65097, 65175, 65319] 0 .leaf .leaf) .leaf)) (.node [146, 292, 316, 448, 65031, 65039, 65097, 65145] 0 (.node [146, 292, 312, 448, 65031, 65047, 65097] 0 (.node [146, 292, 300, 448, 65031, 65039, 65145] 0 .leaf .leaf) .leaf) (.node [146, 292, 316, 448, 65031, 65047, 65097, 65145] 0 (.node [146, 292, 316, 448, 65031, 65039, 65145] 0 .leaf .leaf) .leaf)))
def b7p117 : Cache := (.node [146, 292, 448, 65031, 65039, 65097, 65145, 65327] 0 (.node [146, 292, 448, 65031, 65039, 65097, 65145, 65183] 0 (.node [146, 292, 448, 504, 65031, 65039, 65145] 0 (.node [146, 292, 448, 484, 65031, 65039, 65145] 0 .leaf .leaf) (.node [146, 292, 448, 65031, 65039, 65097, 65145, 65175] 0 .leaf .leaf)) (.node [146, 292, 448, 65031, 65039, 65097, 65145, 65319] 0 (.node [146, 292, 448, 65031, 65039, 65097, 65145, 65275] 0 .leaf .leaf) .leaf)) (.node [146, 292, 448, 65031, 65039, 65145, 65175] 0 (.node [146, 292, 448, 65031, 65039, 65145] 0 (.node [146, 292, 448, 65031, 65039, 65103, 65145] 0 .leaf .leaf) .leaf) (.node [146, 292, 448, 65031, 65039, 65145, 65243] 0 (.node [146, 292, 448, 65031, 65039, 65145, 65183] 0 .leaf .leaf) .leaf)))
def b7p118 : Cache := (.node [146, 292, 448, 466, 65031, 65039, 65145] 0 b7p116 b7p117)
def b7p119 : Cache := (.node [146, 292, 448, 65031, 65071, 65097, 65145] 0 (.node [146, 292, 448, 65031, 65047, 65081, 65097] 0 (.node [146, 292, 448, 65031, 65039, 65145, 65327] 0 (.node [146, 292, 448, 65031, 65039, 65145, 65319] 0 .leaf .leaf) (.node [146, 292, 448, 65031, 65039, 65145, 65529] 0 .leaf .leaf)) (.node [146, 292, 448, 65031, 65069, 65145] 0 (.node [146, 292, 448, 65031, 65055, 65097, 65145] 0 .leaf .leaf) .leaf)) (.node [146, 316, 448, 65025, 65031, 65145, 65389] 0 (.node [146, 300, 448, 65031, 65039, 65145] 0 (.node [146, 292, 448, 65031, 65071, 65145] 0 .leaf .leaf) .leaf) (.node [186, 292, 308, 448, 65031, 65047, 65097] 0 (.node [146, 316, 448, 65031, 65063, 65097, 65145] 0 .leaf .leaf) .leaf)))
def b7p120 : Cache := (.node [186, 292, 448, 65031, 65041, 65097, 65145] 0 (.node [186, 292, 448, 65025, 65031, 65041, 65097] 0 (.node [186, 292, 448, 464, 65031, 65047, 65097] 0 (.node [186, 292, 316, 448, 65031, 65047, 65097] 0 .leaf .leaf) (.node [186, 292, 448, 504, 65031, 65047, 65097] 0 .leaf .leaf)) (.node [186, 292, 448, 65031, 65041, 65097] 0 (.node [186, 292, 448, 65025, 65031, 65097, 65145, 65175] 0 .leaf .leaf) .leaf)) (.node [186, 292, 448, 65031, 65047, 65097, 65145] 0 (.node [186, 292, 448, 65031, 65047, 65097, 65113] 0 (.node [186, 292, 448, 65031, 65041, 65097, 65145, 65175] 0 .leaf .leaf) .leaf) (.node [186, 316, 466, 484, 65031, 65097] 0 (.node [186, 292, 466, 65031, 65145, 65481] 0 .leaf .leaf) .leaf)))
def b7p121 : Cache := (.node [186, 292, 316, 448, 466, 65025, 65031, 65097] 0 b7p119 b7p120)
def b7p122 : Cache := (.node [146, 292, 448, 65031, 65039, 65145, 65275] 0 b7p118 b7p121)
def b7p123 : Cache := (.node [56, 420, 466, 65031, 65097, 65243] 0 b7p115 b7p122)
def b7p124 : Cache := (.node [56, 186, 438, 466, 484, 65031, 65097] 0 b7p108 b7p123)
def b7p125 : Cache := (.node [56, 146, 316, 448, 65031, 65039, 65097, 65327] 0 b7p93 b7p124)
def bank7 : Cache := (.node [56, 146, 292, 448, 65029, 65103, 65481] 0 b7p62 b7p125)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
abbrev a7 := pricedAudit minorT minorPairs 6 bank6 hint6
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p0 : b7p0.inspect a7=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p1 : b7p1.inspect a7=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p2 : b7p2.inspect a7=true := by
  simp only [b7p2, Cache.inspect, checkb7p0, checkb7p1, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p3 : b7p3.inspect a7=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p4 : b7p4.inspect a7=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p5 : b7p5.inspect a7=true := by
  simp only [b7p5, Cache.inspect, checkb7p3, checkb7p4, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p6 : b7p6.inspect a7=true := by
  simp only [b7p6, Cache.inspect, checkb7p2, checkb7p5, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p7 : b7p7.inspect a7=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p8 : b7p8.inspect a7=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p9 : b7p9.inspect a7=true := by
  simp only [b7p9, Cache.inspect, checkb7p7, checkb7p8, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p10 : b7p10.inspect a7=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p11 : b7p11.inspect a7=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p12 : b7p12.inspect a7=true := by
  simp only [b7p12, Cache.inspect, checkb7p10, checkb7p11, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p13 : b7p13.inspect a7=true := by
  simp only [b7p13, Cache.inspect, checkb7p9, checkb7p12, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p14 : b7p14.inspect a7=true := by
  simp only [b7p14, Cache.inspect, checkb7p6, checkb7p13, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p15 : b7p15.inspect a7=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p16 : b7p16.inspect a7=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p17 : b7p17.inspect a7=true := by
  simp only [b7p17, Cache.inspect, checkb7p15, checkb7p16, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p18 : b7p18.inspect a7=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p19 : b7p19.inspect a7=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p20 : b7p20.inspect a7=true := by
  simp only [b7p20, Cache.inspect, checkb7p18, checkb7p19, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p21 : b7p21.inspect a7=true := by
  simp only [b7p21, Cache.inspect, checkb7p17, checkb7p20, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p22 : b7p22.inspect a7=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p23 : b7p23.inspect a7=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p24 : b7p24.inspect a7=true := by
  simp only [b7p24, Cache.inspect, checkb7p22, checkb7p23, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p25 : b7p25.inspect a7=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p26 : b7p26.inspect a7=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p27 : b7p27.inspect a7=true := by
  simp only [b7p27, Cache.inspect, checkb7p25, checkb7p26, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p28 : b7p28.inspect a7=true := by
  simp only [b7p28, Cache.inspect, checkb7p24, checkb7p27, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p29 : b7p29.inspect a7=true := by
  simp only [b7p29, Cache.inspect, checkb7p21, checkb7p28, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p30 : b7p30.inspect a7=true := by
  simp only [b7p30, Cache.inspect, checkb7p14, checkb7p29, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p31 : b7p31.inspect a7=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p32 : b7p32.inspect a7=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p33 : b7p33.inspect a7=true := by
  simp only [b7p33, Cache.inspect, checkb7p31, checkb7p32, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p34 : b7p34.inspect a7=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p35 : b7p35.inspect a7=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p36 : b7p36.inspect a7=true := by
  simp only [b7p36, Cache.inspect, checkb7p34, checkb7p35, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p37 : b7p37.inspect a7=true := by
  simp only [b7p37, Cache.inspect, checkb7p33, checkb7p36, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p38 : b7p38.inspect a7=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p39 : b7p39.inspect a7=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p40 : b7p40.inspect a7=true := by
  simp only [b7p40, Cache.inspect, checkb7p38, checkb7p39, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p41 : b7p41.inspect a7=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p42 : b7p42.inspect a7=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p43 : b7p43.inspect a7=true := by
  simp only [b7p43, Cache.inspect, checkb7p41, checkb7p42, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p44 : b7p44.inspect a7=true := by
  simp only [b7p44, Cache.inspect, checkb7p40, checkb7p43, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p45 : b7p45.inspect a7=true := by
  simp only [b7p45, Cache.inspect, checkb7p37, checkb7p44, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p46 : b7p46.inspect a7=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p47 : b7p47.inspect a7=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p48 : b7p48.inspect a7=true := by
  simp only [b7p48, Cache.inspect, checkb7p46, checkb7p47, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p49 : b7p49.inspect a7=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p50 : b7p50.inspect a7=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p51 : b7p51.inspect a7=true := by
  simp only [b7p51, Cache.inspect, checkb7p49, checkb7p50, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p52 : b7p52.inspect a7=true := by
  simp only [b7p52, Cache.inspect, checkb7p48, checkb7p51, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p53 : b7p53.inspect a7=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p54 : b7p54.inspect a7=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p55 : b7p55.inspect a7=true := by
  simp only [b7p55, Cache.inspect, checkb7p53, checkb7p54, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p56 : b7p56.inspect a7=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p57 : b7p57.inspect a7=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p58 : b7p58.inspect a7=true := by
  simp only [b7p58, Cache.inspect, checkb7p56, checkb7p57, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p59 : b7p59.inspect a7=true := by
  simp only [b7p59, Cache.inspect, checkb7p55, checkb7p58, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p60 : b7p60.inspect a7=true := by
  simp only [b7p60, Cache.inspect, checkb7p52, checkb7p59, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p61 : b7p61.inspect a7=true := by
  simp only [b7p61, Cache.inspect, checkb7p45, checkb7p60, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p62 : b7p62.inspect a7=true := by
  simp only [b7p62, Cache.inspect, checkb7p30, checkb7p61, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p63 : b7p63.inspect a7=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p64 : b7p64.inspect a7=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p65 : b7p65.inspect a7=true := by
  simp only [b7p65, Cache.inspect, checkb7p63, checkb7p64, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p66 : b7p66.inspect a7=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p67 : b7p67.inspect a7=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p68 : b7p68.inspect a7=true := by
  simp only [b7p68, Cache.inspect, checkb7p66, checkb7p67, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p69 : b7p69.inspect a7=true := by
  simp only [b7p69, Cache.inspect, checkb7p65, checkb7p68, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p70 : b7p70.inspect a7=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p71 : b7p71.inspect a7=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p72 : b7p72.inspect a7=true := by
  simp only [b7p72, Cache.inspect, checkb7p70, checkb7p71, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p73 : b7p73.inspect a7=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p74 : b7p74.inspect a7=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p75 : b7p75.inspect a7=true := by
  simp only [b7p75, Cache.inspect, checkb7p73, checkb7p74, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p76 : b7p76.inspect a7=true := by
  simp only [b7p76, Cache.inspect, checkb7p72, checkb7p75, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p77 : b7p77.inspect a7=true := by
  simp only [b7p77, Cache.inspect, checkb7p69, checkb7p76, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p78 : b7p78.inspect a7=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p79 : b7p79.inspect a7=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p80 : b7p80.inspect a7=true := by
  simp only [b7p80, Cache.inspect, checkb7p78, checkb7p79, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p81 : b7p81.inspect a7=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p82 : b7p82.inspect a7=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p83 : b7p83.inspect a7=true := by
  simp only [b7p83, Cache.inspect, checkb7p81, checkb7p82, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p84 : b7p84.inspect a7=true := by
  simp only [b7p84, Cache.inspect, checkb7p80, checkb7p83, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p85 : b7p85.inspect a7=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p86 : b7p86.inspect a7=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p87 : b7p87.inspect a7=true := by
  simp only [b7p87, Cache.inspect, checkb7p85, checkb7p86, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p88 : b7p88.inspect a7=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p89 : b7p89.inspect a7=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p90 : b7p90.inspect a7=true := by
  simp only [b7p90, Cache.inspect, checkb7p88, checkb7p89, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p91 : b7p91.inspect a7=true := by
  simp only [b7p91, Cache.inspect, checkb7p87, checkb7p90, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p92 : b7p92.inspect a7=true := by
  simp only [b7p92, Cache.inspect, checkb7p84, checkb7p91, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p93 : b7p93.inspect a7=true := by
  simp only [b7p93, Cache.inspect, checkb7p77, checkb7p92, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p94 : b7p94.inspect a7=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p95 : b7p95.inspect a7=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p96 : b7p96.inspect a7=true := by
  simp only [b7p96, Cache.inspect, checkb7p94, checkb7p95, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p97 : b7p97.inspect a7=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p98 : b7p98.inspect a7=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p99 : b7p99.inspect a7=true := by
  simp only [b7p99, Cache.inspect, checkb7p97, checkb7p98, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p100 : b7p100.inspect a7=true := by
  simp only [b7p100, Cache.inspect, checkb7p96, checkb7p99, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p101 : b7p101.inspect a7=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p102 : b7p102.inspect a7=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p103 : b7p103.inspect a7=true := by
  simp only [b7p103, Cache.inspect, checkb7p101, checkb7p102, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p104 : b7p104.inspect a7=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p105 : b7p105.inspect a7=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p106 : b7p106.inspect a7=true := by
  simp only [b7p106, Cache.inspect, checkb7p104, checkb7p105, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p107 : b7p107.inspect a7=true := by
  simp only [b7p107, Cache.inspect, checkb7p103, checkb7p106, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p108 : b7p108.inspect a7=true := by
  simp only [b7p108, Cache.inspect, checkb7p100, checkb7p107, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p109 : b7p109.inspect a7=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p110 : b7p110.inspect a7=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p111 : b7p111.inspect a7=true := by
  simp only [b7p111, Cache.inspect, checkb7p109, checkb7p110, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p112 : b7p112.inspect a7=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p113 : b7p113.inspect a7=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p114 : b7p114.inspect a7=true := by
  simp only [b7p114, Cache.inspect, checkb7p112, checkb7p113, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p115 : b7p115.inspect a7=true := by
  simp only [b7p115, Cache.inspect, checkb7p111, checkb7p114, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p116 : b7p116.inspect a7=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p117 : b7p117.inspect a7=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p118 : b7p118.inspect a7=true := by
  simp only [b7p118, Cache.inspect, checkb7p116, checkb7p117, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p119 : b7p119.inspect a7=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p120 : b7p120.inspect a7=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p121 : b7p121.inspect a7=true := by
  simp only [b7p121, Cache.inspect, checkb7p119, checkb7p120, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p122 : b7p122.inspect a7=true := by
  simp only [b7p122, Cache.inspect, checkb7p118, checkb7p121, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p123 : b7p123.inspect a7=true := by
  simp only [b7p123, Cache.inspect, checkb7p115, checkb7p122, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p124 : b7p124.inspect a7=true := by
  simp only [b7p124, Cache.inspect, checkb7p108, checkb7p123, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb7p125 : b7p125.inspect a7=true := by
  simp only [b7p125, Cache.inspect, checkb7p93, checkb7p124, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkbank7 : bank7.inspect a7=true := by
  simp only [bank7, Cache.inspect, checkb7p62, checkb7p125, Bool.and_true] <;> decide +kernel
theorem audit7 : bank7.inspect (pricedAudit minorT minorPairs 6 bank6 hint6)=true := checkbank7
theorem safe7 : knownSafe minorT 7 bank7 :=
  safe_prices minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 6 _ _ _ safe6 audit7
def t8p0 : Blob := (.branch 19 (.branch 10 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 12468463778201644) (.data 33471126823602084)) (.data 30597210930940682)) (.branch 1 (.data 23080949187665152) (.data 4755050098360371))) (.branch 3 (.branch 2 (.branch 1 (.data 33273256889287825) (.data 7319936767352240)) (.data 27022800392815504)) (.branch 1 (.data 4012737747437117) (.data 5269313107790080)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 32186396601108096) (.data 8120452328038147)) (.data 27584756024134784)) (.branch 1 (.data 247332671064895) (.data 30610419025100812))) (.branch 2 (.branch 1 (.data 109951163056158) (.data 19815129157737382)) (.branch 1 (.data 24215695156121116) (.data 656419721230))))) (.branch 10 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 6289222885441554) (.data 163807492378396)) (.data 5711321712301)) (.branch 1 (.data 7881309582888448) (.data 265513267665712))) (.branch 3 (.branch 2 (.branch 1 (.data 29836347531610913) (.data 8541629743848859)) (.data 25895852063506432)) (.branch 1 (.data 1657159469952) (.data 5102562077083776)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 22541540574806021) (.data 22074462632395395)) (.data 260996572880128)) (.branch 1 (.data 6193384490277376) (.data 29838313614001188))) (.branch 2 (.branch 1 (.data 26621377143361595) (.data 451630930205)) (.branch 1 (.data 30571927576386487) (.data 16965292617898278))))))
def t8p1 : Blob := (.branch 19 (.branch 10 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 34553161807052800) (.data 237498001543999)) (.data 242354636587008)) (.branch 1 (.data 25486683133041557) (.data 1271069801513242))) (.branch 3 (.branch 2 (.branch 1 (.data 141647300003328) (.data 16488655994491819)) (.data 30566815804145664)) (.branch 1 (.data 27224426888041216) (.data 28970394390102070)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 3604008634588672) (.data 14207181413012621)) (.data 34037418107602688)) (.branch 1 (.data 27703295061524499) (.data 20266203427996983))) (.branch 2 (.branch 1 (.data 10867574540048384) (.data 28862088812613155)) (.branch 1 (.data 21956846432559022) (.data 29394188210536448))))) (.branch 9 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 34965305671964559) (.data 22760584728543616)) (.data 840026984498688)) (.branch 1 (.data 10924962860764546) (.data 212109927386794))) (.branch 2 (.branch 1 (.data 5629950774215296) (.data 13639305734144000)) (.branch 1 (.data 129098127809945) (.data 12461254904732331)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 8120595923976192) (.data 9570887405673508)) (.data 27022153989750794)) (.branch 1 (.data 18059665177321088) (.data 12099038585295360))) (.branch 2 (.branch 1 (.data 9025873004986390) (.data 2814749865678848)) (.branch 1 (.data 3377710291091456) (.data 10753239624457891))))))
def t8p2 : Blob := (.branch 38 t8p0 t8p1)
def t8p3 : Blob := (.branch 19 (.branch 10 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 114361020669568) (.data 189736689863344)) (.data 2815368317896704)) (.branch 1 (.data 27176664146959488) (.data 24260555758061229))) (.branch 3 (.branch 2 (.branch 1 (.data 7015345948824214) (.data 3527243605966848)) (.data 1688889897798784)) (.branch 1 (.data 26126334242064792) (.data 7556638207266199)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 17544258034958397) (.data 1747884188846881)) (.data 6435277274873883)) (.branch 1 (.data 1900311560239) (.data 19243074375470208))) (.branch 2 (.branch 1 (.data 2477199697379341) (.data 7459097092298240)) (.branch 1 (.data 446713184278) (.data 2251803081054993))))) (.branch 9 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 265650297634944) (.data 16533269466061980)) (.data 27067742893345333)) (.branch 1 (.data 7359031364763648) (.data 7485800347292174))) (.branch 2 (.branch 1 (.data 610770315) (.data 11981379619687730)) (.branch 1 (.data 8585476477599744) (.data 9225684120)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 265398672955688) (.data 2300188049801244)) (.data 24291624213810185)) (.branch 1 (.data 37295977758771) (.data 25473485448937492))) (.branch 2 (.branch 1 (.data 30456930309410317) (.data 5631568482519851)) (.branch 1 (.data 22540004860075168) (.data 14637255845609517))))))
def t8p4 : Blob := (.branch 19 (.branch 10 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 14241535323669281) (.data 3012661860974637)) (.data 30399297520600224)) (.branch 1 (.data 2253655901131008) (.data 4368583742))) (.branch 3 (.branch 2 (.branch 1 (.data 30458164675614872) (.data 21990233245484)) (.data 26002006911159936)) (.branch 1 (.data 26150796366203925) (.data 25334744545761923)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 31199754948676880) (.data 26711379793516166)) (.data 33779093174550557)) (.branch 1 (.data 14284855084845867) (.data 251801914236059))) (.branch 2 (.branch 1 (.data 142902265254846) (.data 15341598754553916)) (.branch 1 (.data 30484690329164553) (.data 31622404682661888))))) (.branch 9 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 10907327785865998) (.data 31099583312429491)) (.data 181974650148736)) (.branch 1 (.data 15199662015252098) (.data 805166571847721))) (.branch 2 (.branch 1 (.data 15319323789690112) (.data 256049657961231)) (.branch 1 (.data 2477553763752845) (.data 59183576236059)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 75220186565504) (.data 16888503210131456)) (.data 30491659951473024)) (.branch 1 (.data 1595043577984) (.data 8445018103074342))) (.branch 2 (.branch 1 (.data 33214184791953548) (.data 27586164364070325)) (.branch 1 (.data 10135267432958107) (.data 21956744221774101))))))
def t8p5 : Blob := (.branch 37 t8p3 t8p4)
def t8p6 : Blob := (.branch 75 t8p2 t8p5)
def t8p7 : Blob := (.branch 19 (.branch 10 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 1858945892352) (.data 14779051241642509)) (.data 12491900592488468)) (.branch 1 (.data 30963156897778176) (.data 8445348910436248))) (.branch 3 (.branch 2 (.branch 1 (.data 1416533909303) (.data 3489792038)) (.data 721674731559)) (.branch 1 (.data 120028766814208) (.data 26036815033931789)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 21393617038557719) (.data 7397967669709440)) (.data 5203348899151878)) (.branch 1 (.data 17848032739344) (.data 29378965466513973))) (.branch 2 (.branch 1 (.data 12069313208997286) (.data 23806625862063106)) (.branch 1 (.data 26846521923201) (.data 11259324259753485))))) (.branch 9 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 25451509923708949) (.data 7918043116440352)) (.data 9056954599608367)) (.branch 1 (.data 36564488945696) (.data 1126258060644992))) (.branch 2 (.branch 1 (.data 75152603749684) (.data 33214047251860747)) (.branch 1 (.data 3378468083682688) (.data 14870250634567321)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 16523461010660526) (.data 24353159843629875)) (.data 24450596029808702)) (.branch 1 (.data 6289523011356338) (.data 260549965676587))) (.branch 2 (.branch 1 (.data 87961054235571) (.data 19140302564643478)) (.branch 1 (.data 17452244054055318) (.data 23762957536611232))))))
def t8p8 : Blob := (.branch 19 (.branch 10 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 6779329925088944) (.data 1125904824966663)) (.data 457511143730)) (.branch 1 (.data 1559169600283) (.data 26504006516477696))) (.branch 3 (.branch 2 (.branch 1 (.data 21956190712516911) (.data 15320423269078412)) (.data 25896151046266144)) (.branch 1 (.data 33272155246955008) (.data 49317536599949)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 18036388822372736) (.data 24347760004170161)) (.data 25350869554517504)) (.branch 1 (.data 19247542804781446) (.data 14673952268473230))) (.branch 2 (.branch 1 (.data 11942173746398512) (.data 274918443008)) (.branch 1 (.data 15934330078184503) (.data 29955541480505406))))) (.branch 9 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 27023144801914412) (.data 12615421681682688)) (.data 7319731300696091)) (.branch 1 (.data 12622393830802304) (.data 33398777562499072))) (.branch 2 (.branch 1 (.data 34507073017093032) (.data 5748251638628375)) (.branch 1 (.data 30399300975214624) (.data 4144514715359104)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 26546715322931723) (.data 16325964474880896)) (.data 33779058789974686)) (.branch 1 (.data 190816073471872) (.data 181701601384448))) (.branch 2 (.branch 1 (.data 858993464832) (.data 19166686696341777)) (.branch 1 (.data 6849613871874072) (.data 12947848929116987))))))
def t8p9 : Blob := (.branch 37 t8p7 t8p8)
def t8p10 : Blob := (.branch 19 (.branch 10 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 14693885473199001) (.data 6383317834272128)) (.data 32652552319275784)) (.branch 1 (.data 29836348068249610) (.data 20270596716254356))) (.branch 3 (.branch 2 (.branch 1 (.data 19744975895928119) (.data 29463819248504192)) (.data 98903165634569)) (.branch 1 (.data 79661760200728) (.data 239178223386662)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 1546205005480) (.data 6409993876144128)) (.data 141332152586752)) (.branch 1 (.data 19883782056968226) (.data 44292716369841))) (.branch 2 (.branch 1 (.data 12948833408) (.data 21028572198602368)) (.branch 1 (.data 654446188800) (.data 24770419406329518))))) (.branch 9 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 120638476520241) (.data 34388921612174641)) (.data 202595348774912)) (.branch 1 (.data 248458278289462) (.data 156104894857256))) (.branch 2 (.branch 1 (.data 2251799938383872) (.data 27184545390395402)) (.branch 1 (.data 17086934234961542) (.data 13981848722)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 15903336184154882) (.data 35475336528350605)) (.data 57189419188270)) (.branch 1 (.data 25391778051920128) (.data 12055801464700977))) (.branch 2 (.branch 1 (.data 29282205482370843) (.data 2108069779200)) (.branch 1 (.data 229145172770843) (.data 50165273009720))))))
def t8p11 : Blob := (.branch 19 (.branch 10 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 14289265591129764) (.data 194112658194870)) (.data 25482283459548935)) (.branch 1 (.data 15318411968807040) (.data 25550180629610496))) (.branch 3 (.branch 2 (.branch 1 (.data 256495464272657) (.data 6462523035457971)) (.data 6861502326423963)) (.branch 1 (.data 6236429953239052) (.data 28736841272678704)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 25334637689574017) (.data 29330709668563111)) (.data 25574652609532288)) (.branch 1 (.data 7319792560396947) (.data 31082884534648862))) (.branch 2 (.branch 1 (.data 30060664277962245) (.data 21455804786791324)) (.branch 1 (.data 4082695785153446) (.data 7320048712556194))))) (.branch 9 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 33214048438845440) (.data 18163932183776008)) (.data 5858197985091205)) (.branch 1 (.data 40044500878854) (.data 7573887690736402))) (.branch 2 (.branch 1 (.data 31525652778553020) (.data 3980232093468949)) (.branch 1 (.data 193617153905425) (.data 96932580035365)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 1154056424970032) (.data 58008218950033)) (.data 59173131784219)) (.branch 1 (.data 6966995399360527) (.data 18119951921878912))) (.branch 2 (.branch 1 (.data 34420159458725053) (.data 261421238262328)) (.branch 1 (.data 8721339384880015) (.data 33891358762780089))))))
def t8p12 : Blob := (.branch 37 t8p10 t8p11)
def t8p13 : Blob := (.branch 74 t8p9 t8p12)
def tab8 : Blob := (.branch 149 t8p6 t8p13)
def hint8 (ws : List W) :=
  let h := bankHash ws
  tagTable.getD ((grab tab8 (0 + ((h*1598555368+2314565849)%4294967291)%792)) ^^^ (grab tab8 (792 + ((h*612482196+27919628)%4294967291)%792)) ^^^ (grab tab8 (1584 + ((h*475819196+3161566098)%4294967291)%792))) 0
def b8p0 : Cache := (.node [4, 16, 56, 146, 292, 448, 65031, 65097, 65481] 0 (.node [4, 16, 56, 146, 292, 448, 65031, 65087, 65097] 0 (.node [4, 16, 56, 64, 146, 292, 448, 65031, 65097] 0 (.node [4, 16, 20, 56, 146, 292, 448, 65031, 65097] 0 (.node [4, 12, 56, 146, 292, 448, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [4, 16, 56, 146, 292, 448, 65031, 65047, 65097] 0 .leaf .leaf)) (.node [4, 16, 56, 146, 292, 448, 65031, 65097, 65103] 0 (.node [4, 16, 56, 146, 292, 448, 65031, 65097, 65101] 0 (.node [4, 16, 56, 146, 292, 448, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [4, 16, 56, 146, 292, 448, 65031, 65097, 65175] 0 .leaf .leaf))) (.node [4, 20, 56, 146, 292, 448, 65031, 65097] 0 (.node [4, 18, 56, 146, 292, 448, 65031, 65087, 65097] 0 (.node [4, 16, 186, 292, 448, 65031, 65097] 0 (.node [4, 16, 56, 146, 448, 65031, 65097, 65319] 0 .leaf .leaf) .leaf) (.node [4, 18, 56, 146, 292, 448, 65031, 65097] 0 .leaf .leaf)) (.node [4, 56, 60, 146, 292, 448, 466, 65031, 65097] 0 (.node [4, 56, 60, 146, 190, 292, 448, 65031, 65097] 0 (.node [4, 56, 60, 146, 186, 292, 448, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [4, 56, 60, 146, 292, 448, 65031, 65097, 65145] 0 .leaf .leaf))))
def b8p1 : Cache := (.node [4, 56, 146, 186, 292, 448, 65031, 65097, 65481] 0 (.node [4, 56, 146, 186, 292, 448, 65031, 65087, 65097] 0 (.node [4, 56, 146, 154, 292, 448, 65031, 65097] 0 (.node [4, 56, 60, 146, 448, 65097, 65319] 0 (.node [4, 56, 60, 146, 292, 448, 65031, 65097, 65481] 0 .leaf .leaf) .leaf) (.node [4, 56, 146, 186, 190, 292, 448, 65031, 65097] 0 .leaf .leaf)) (.node [4, 56, 146, 186, 292, 448, 65031, 65097, 65145] 0 (.node [4, 56, 146, 186, 292, 448, 65031, 65097, 65103] 0 (.node [4, 56, 146, 186, 292, 448, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [4, 56, 146, 186, 292, 448, 65031, 65097, 65215] 0 .leaf .leaf))) (.node [4, 56, 146, 292, 448, 466, 65031, 65097, 65103] 0 (.node [4, 56, 146, 190, 292, 448, 65031, 65097] 0 (.node [4, 56, 146, 186, 448, 65097, 65319] 0 (.node [4, 56, 146, 186, 448, 65031, 65097, 65319] 0 .leaf .leaf) .leaf) (.node [4, 56, 146, 292, 448, 466, 65031, 65087, 65097] 0 .leaf .leaf)) (.node [4, 56, 146, 292, 448, 65031, 65039, 65097] 0 (.node [4, 56, 146, 292, 448, 466, 65031, 65097, 65145] 0 .leaf .leaf) (.node [4, 56, 146, 292, 448, 65031, 65047, 65097] 0 .leaf .leaf))))
def b8p2 : Cache := (.node [4, 56, 60, 146, 292, 448, 65031, 65097, 65149] 0 b8p0 b8p1)
def b8p3 : Cache := (.node [4, 56, 146, 292, 448, 65031, 65097, 65151] 0 (.node [4, 56, 146, 292, 448, 65031, 65097, 65113] 0 (.node [4, 56, 146, 292, 448, 65031, 65097, 65103, 65481] 0 (.node [4, 56, 146, 292, 448, 65031, 65097, 65103, 65151] 0 (.node [4, 56, 146, 292, 448, 65031, 65097, 65103, 65145] 0 .leaf .leaf) .leaf) (.node [4, 56, 146, 292, 448, 65031, 65097, 65103, 65487] 0 .leaf .leaf)) (.node [4, 56, 146, 292, 448, 65031, 65097, 65145, 65151] 0 (.node [4, 56, 146, 292, 448, 65031, 65097, 65145, 65149] 0 (.node [4, 56, 146, 292, 448, 65031, 65097, 65145] 0 .leaf .leaf) .leaf) (.node [4, 56, 146, 292, 448, 65031, 65097, 65149] 0 .leaf .leaf))) (.node [4, 56, 146, 292, 466, 65031, 65097, 65479] 0 (.node [4, 56, 146, 292, 452, 65031, 65097, 65481] 0 (.node [4, 56, 146, 292, 452, 466, 65031, 65097] 0 (.node [4, 56, 146, 292, 448, 65031, 65097, 65215] 0 .leaf .leaf) .leaf) (.node [4, 56, 146, 292, 466, 484, 65031, 65097] 0 .leaf .leaf)) (.node [4, 56, 146, 300, 448, 65031, 65097] 0 (.node [4, 56, 146, 292, 484, 65031, 65097, 65481] 0 (.node [4, 56, 146, 292, 466, 65031, 65097, 65481] 0 .leaf .leaf) .leaf) (.node [4, 56, 146, 316, 448, 484, 65031, 65097] 0 .leaf .leaf))))
def b8p4 : Cache := (.node [12, 56, 146, 292, 448, 65031, 65097] 0 (.node [4, 56, 146, 448, 65097, 65145, 65319] 0 (.node [4, 56, 146, 448, 65087, 65097, 65319] 0 (.node [4, 56, 146, 448, 65031, 65097, 65145, 65319] 0 (.node [4, 56, 146, 438, 448, 65031, 65097, 65389] 0 .leaf .leaf) .leaf) (.node [4, 56, 146, 448, 65097, 65103, 65319] 0 .leaf .leaf)) (.node [10, 56, 146, 292, 448, 65031, 65097, 65103] 0 (.node [4, 56, 146, 448, 65097, 65319, 65343] 0 (.node [4, 56, 146, 448, 65097, 65319] 0 .leaf .leaf) .leaf) (.node [12, 56, 146, 292, 316, 448, 65031, 65097, 65103] 0 .leaf .leaf))) (.node [16, 56, 146, 292, 448, 65025, 65031, 65041, 65097] 0 (.node [16, 56, 146, 292, 316, 448, 65025, 65031, 65097] 0 (.node [16, 56, 146, 292, 308, 448, 65025, 65031, 65097] 0 (.node [12, 56, 146, 292, 448, 65031, 65097, 65103] 0 .leaf .leaf) .leaf) (.node [16, 56, 146, 292, 448, 484, 65025, 65031, 65097] 0 .leaf .leaf)) (.node [16, 56, 146, 292, 448, 65025, 65031, 65081, 65097] 0 (.node [16, 56, 146, 292, 448, 65025, 65031, 65047, 65097] 0 .leaf .leaf) (.node [16, 56, 146, 292, 448, 65025, 65031, 65097] 0 .leaf .leaf))))
def b8p5 : Cache := (.node [4, 56, 146, 316, 448, 65031, 65097, 65389] 0 b8p3 b8p4)
def b8p6 : Cache := (.node [4, 56, 146, 292, 448, 65031, 65087, 65097, 65145] 0 b8p2 b8p5)
def b8p7 : Cache := (.node [20, 56, 146, 292, 448, 65031, 65097, 65175] 0 (.node [16, 56, 186, 292, 448, 65025, 65031, 65097] 0 (.node [16, 56, 146, 292, 448, 65025, 65103] 0 (.node [16, 56, 146, 292, 448, 65025, 65031, 65103] 0 (.node [16, 56, 146, 292, 448, 65025, 65031, 65097, 65145] 0 .leaf .leaf) .leaf) (.node [16, 56, 146, 292, 448, 65027, 65031, 65097] 0 .leaf .leaf)) (.node [20, 56, 146, 292, 316, 448, 65031, 65097, 65175] 0 (.node [16, 186, 292, 448, 65025, 65031, 65097] 0 (.node [16, 56, 292, 448, 65025, 65031, 65097, 65171] 0 .leaf .leaf) .leaf) (.node [20, 56, 146, 292, 448, 65031, 65097] 0 .leaf .leaf))) (.node [56, 146, 186, 292, 446, 448, 65031, 65097, 65103] 0 (.node [56, 146, 186, 292, 316, 448, 65025, 65031, 65097] 0 (.node [56, 146, 186, 190, 292, 448, 65031, 65097] 0 (.node [40, 56, 146, 292, 448, 65025, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [56, 146, 186, 292, 316, 448, 65031, 65097, 65103] 0 .leaf .leaf)) (.node [56, 146, 186, 292, 448, 484, 65031, 65097, 65103] 0 (.node [56, 146, 186, 292, 448, 484, 65031, 65087, 65097] 0 (.node [56, 146, 186, 292, 448, 484, 65025, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [56, 146, 186, 292, 448, 65025, 65031, 65081, 65097] 0 .leaf .leaf))))
def b8p8 : Cache := (.node [56, 146, 186, 292, 448, 65031, 65097, 65103, 65151] 0 (.node [56, 146, 186, 292, 448, 65025, 65103] 0 (.node [56, 146, 186, 292, 448, 65025, 65031, 65097, 65211] 0 (.node [56, 146, 186, 292, 448, 65025, 65031, 65097, 65145] 0 (.node [56, 146, 186, 292, 448, 65025, 65031, 65097, 65103] 0 .leaf .leaf) .leaf) (.node [56, 146, 186, 292, 448, 65025, 65031, 65103] 0 .leaf .leaf)) (.node [56, 146, 186, 292, 448, 65031, 65087, 65097, 65319] 0 (.node [56, 146, 186, 292, 448, 65031, 65087, 65097, 65103] 0 (.node [56, 146, 186, 292, 448, 65027, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [56, 146, 186, 292, 448, 65031, 65097, 65103, 65145] 0 .leaf .leaf))) (.node [56, 146, 186, 292, 448, 65031, 65097, 65211] 0 (.node [56, 146, 186, 292, 448, 65031, 65097, 65103, 65319] 0 (.node [56, 146, 186, 292, 448, 65031, 65097, 65103, 65279] 0 (.node [56, 146, 186, 292, 448, 65031, 65097, 65103, 65215] 0 .leaf .leaf) .leaf) (.node [56, 146, 186, 292, 448, 65031, 65097, 65151] 0 .leaf .leaf)) (.node [56, 146, 186, 292, 448, 65031, 65097, 65279] 0 (.node [56, 146, 186, 292, 448, 65031, 65097, 65215, 65319] 0 .leaf .leaf) (.node [56, 146, 186, 292, 448, 65031, 65097, 65319, 65471] 0 .leaf .leaf))))
def b8p9 : Cache := (.node [56, 146, 186, 292, 448, 65025, 65031, 65097] 0 b8p7 b8p8)
def b8p10 : Cache := (.node [56, 146, 292, 308, 448, 65031, 65047, 65097] 0 (.node [56, 146, 186, 292, 484, 504, 65031, 65097] 0 (.node [56, 146, 186, 292, 466, 484, 65031, 65097] 0 (.node [56, 146, 186, 292, 448, 65031, 65097, 65471] 0 (.node [56, 146, 186, 292, 448, 65031, 65097, 65343] 0 .leaf .leaf) .leaf) (.node [56, 146, 186, 292, 466, 65031, 65097, 65481] 0 .leaf .leaf)) (.node [56, 146, 292, 300, 448, 65031, 65039, 65097] 0 (.node [56, 146, 186, 292, 484, 65031, 65097, 65481] 0 (.node [56, 146, 186, 292, 484, 506, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 308, 448, 65025, 65031, 65097] 0 .leaf .leaf))) (.node [56, 146, 292, 316, 448, 65025, 65031, 65097, 65405] 0 (.node [56, 146, 292, 316, 448, 466, 65031, 65097, 65103] 0 (.node [56, 146, 292, 316, 448, 466, 65025, 65031, 65097] 0 (.node [56, 146, 292, 316, 446, 448, 65031, 65097, 65103] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 316, 448, 65025, 65031, 65097, 65145] 0 .leaf .leaf)) (.node [56, 146, 292, 316, 448, 65031, 65039, 65097] 0 (.node [56, 146, 292, 316, 448, 65025, 65103] 0 .leaf .leaf) (.node [56, 146, 292, 316, 448, 65031, 65047, 65097] 0 .leaf .leaf))))
def b8p11 : Cache := (.node [56, 146, 292, 448, 466, 65029, 65031, 65097] 0 (.node [56, 146, 292, 320, 448, 65029, 65031, 65097] 0 (.node [56, 146, 292, 316, 448, 65031, 65097, 65103, 65343] 0 (.node [56, 146, 292, 316, 448, 65031, 65097, 65103, 65151] 0 (.node [56, 146, 292, 316, 448, 65031, 65087, 65097, 65175] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 316, 448, 65031, 65097, 65103, 65407] 0 .leaf .leaf)) (.node [56, 146, 292, 448, 466, 506, 65031, 65087, 65097] 0 (.node [56, 146, 292, 448, 464, 65031, 65047, 65097] 0 (.node [56, 146, 292, 438, 448, 65031, 65047, 65097] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 466, 65025, 65031, 65103] 0 .leaf .leaf))) (.node [56, 146, 292, 448, 466, 65031, 65097, 65103, 65145] 0 (.node [56, 146, 292, 448, 466, 65031, 65063, 65097] 0 (.node [56, 146, 292, 448, 466, 65031, 65047, 65097] 0 (.node [56, 146, 292, 448, 466, 65031, 65039, 65097] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 466, 65031, 65087, 65097, 65175] 0 .leaf .leaf)) (.node [56, 146, 292, 448, 484, 65029, 65031, 65097, 65517] 0 (.node [56, 146, 292, 448, 484, 65025, 65103] 0 .leaf .leaf) (.node [56, 146, 292, 448, 484, 65031, 65039, 65097] 0 .leaf .leaf))))
def b8p12 : Cache := (.node [56, 146, 292, 316, 448, 65031, 65087, 65097, 65103] 0 b8p10 b8p11)
def b8p13 : Cache := (.node [56, 146, 186, 292, 448, 65031, 65097, 65319, 65481] 0 b8p9 b8p12)
def b8p14 : Cache := (.node [16, 56, 146, 292, 448, 65025, 65031, 65097, 65103] 0 b8p6 b8p13)
def b8p15 : Cache := (.node [56, 146, 292, 448, 65025, 65031, 65097, 65145, 65175] 0 (.node [56, 146, 292, 448, 504, 65031, 65047, 65097] 0 (.node [56, 146, 292, 448, 484, 65031, 65097, 65103, 65519] 0 (.node [56, 146, 292, 448, 484, 65031, 65097, 65103, 65391] 0 (.node [56, 146, 292, 448, 484, 65031, 65087, 65097, 65175] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 504, 65031, 65039, 65097] 0 .leaf .leaf)) (.node [56, 146, 292, 448, 65025, 65031, 65047, 65097] 0 (.node [56, 146, 292, 448, 65025, 65031, 65041, 65097] 0 (.node [56, 146, 292, 448, 506, 65031, 65097, 65215] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65025, 65031, 65081, 65097, 65211] 0 .leaf .leaf))) (.node [56, 146, 292, 448, 65025, 65031, 65103, 65487] 0 (.node [56, 146, 292, 448, 65025, 65031, 65097, 65405] 0 (.node [56, 146, 292, 448, 65025, 65031, 65097, 65211] 0 (.node [56, 146, 292, 448, 65025, 65031, 65097, 65145, 65405] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65025, 65031, 65103, 65145] 0 .leaf .leaf)) (.node [56, 146, 292, 448, 65025, 65103] 0 (.node [56, 146, 292, 448, 65025, 65081, 65103] 0 (.node [56, 146, 292, 448, 65025, 65031, 65145, 65389] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65025, 65103, 65145] 0 .leaf .leaf))))
def b8p16 : Cache := (.node [56, 146, 292, 448, 65031, 65039, 65097] 0 (.node [56, 146, 292, 448, 65029, 65031, 65097, 65389, 65481] 0 (.node [56, 146, 292, 448, 65027, 65097, 65103] 0 (.node [56, 146, 292, 448, 65027, 65031, 65097, 65145] 0 (.node [56, 146, 292, 448, 65025, 65103, 65391] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65029, 65031, 65097, 65145] 0 .leaf .leaf)) (.node [56, 146, 292, 448, 65029, 65097, 65103] 0 (.node [56, 146, 292, 448, 65029, 65031, 65097, 65481, 65517] 0 (.node [56, 146, 292, 448, 65029, 65031, 65097, 65481] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65029, 65097, 65103, 65389] 0 .leaf .leaf))) (.node [56, 146, 292, 448, 65031, 65039, 65097, 65243] 0 (.node [56, 146, 292, 448, 65031, 65039, 65097, 65175] 0 (.node [56, 146, 292, 448, 65031, 65039, 65097, 65145] 0 (.node [56, 146, 292, 448, 65031, 65039, 65097, 65103] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65039, 65097, 65183] 0 .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65039, 65097, 65327] 0 (.node [56, 146, 292, 448, 65031, 65039, 65097, 65319] 0 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65039, 65145] 0 .leaf .leaf))))
def b8p17 : Cache := (.node [56, 146, 292, 448, 65025, 65103, 65389] 0 b8p15 b8p16)
def b8p18 : Cache := (.node [56, 146, 292, 448, 65031, 65047, 65097, 65335] 0 (.node [56, 146, 292, 448, 65031, 65047, 65097, 65119] 0 (.node [56, 146, 292, 448, 65031, 65047, 65097, 65103] 0 (.node [56, 146, 292, 448, 65031, 65047, 65097] 0 (.node [56, 146, 292, 448, 65031, 65047, 65087, 65097, 65175] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65047, 65097, 65113] 0 .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65047, 65097, 65243] 0 (.node [56, 146, 292, 448, 65031, 65047, 65097, 65175] 0 (.node [56, 146, 292, 448, 65031, 65047, 65097, 65145] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65047, 65097, 65319] 0 .leaf .leaf))) (.node [56, 146, 292, 448, 65031, 65063, 65097, 65481] 0 (.node [56, 146, 292, 448, 65031, 65055, 65097] 0 (.node [56, 146, 292, 448, 65031, 65051, 65097] 0 (.node [56, 146, 292, 448, 65031, 65047, 65097, 65481] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65063, 65097, 65145] 0 .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65087, 65097, 65103, 65391] 0 (.node [56, 146, 292, 448, 65031, 65087, 65097, 65103, 65175] 0 (.node [56, 146, 292, 448, 65031, 65071, 65097] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65087, 65099] 0 .leaf .leaf))))
def b8p19 : Cache := (.node [56, 146, 292, 448, 65031, 65097, 65103, 65151, 65247] 0 (.node [56, 146, 292, 448, 65031, 65097, 65103, 65145] 0 (.node [56, 146, 292, 448, 65031, 65097, 65103, 65119] 0 (.node [56, 146, 292, 448, 65031, 65097, 65103] 0 (.node [56, 146, 292, 448, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65103, 65135] 0 .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65097, 65103, 65145, 65275] 0 (.node [56, 146, 292, 448, 65031, 65097, 65103, 65145, 65247] 0 (.node [56, 146, 292, 448, 65031, 65097, 65103, 65145, 65175] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65103, 65145, 65487] 0 .leaf .leaf))) (.node [56, 146, 292, 448, 65031, 65097, 65103, 65359] 0 (.node [56, 146, 292, 448, 65031, 65097, 65103, 65319, 65481] 0 (.node [56, 146, 292, 448, 65031, 65097, 65103, 65151, 65391] 0 (.node [56, 146, 292, 448, 65031, 65097, 65103, 65151, 65319] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65103, 65319, 65487] 0 .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65097, 65103, 65405] 0 (.node [56, 146, 292, 448, 65031, 65097, 65103, 65391] 0 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65103, 65511] 0 .leaf .leaf))))
def b8p20 : Cache := (.node [56, 146, 292, 448, 65031, 65087, 65103, 65145] 0 b8p18 b8p19)
def b8p21 : Cache := (.node [56, 146, 292, 448, 65031, 65047, 65087, 65097] 0 b8p17 b8p20)
def b8p22 : Cache := (.node [56, 146, 292, 450, 65031, 65087, 65097] 0 (.node [56, 146, 292, 448, 65031, 65097, 65211] 0 (.node [56, 146, 292, 448, 65031, 65097, 65151, 65247] 0 (.node [56, 146, 292, 448, 65031, 65097, 65135] 0 (.node [56, 146, 292, 448, 65031, 65097, 65119] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65151, 65275] 0 .leaf .leaf)) (.node [56, 146, 292, 450, 484, 65031, 65097] 0 (.node [56, 146, 292, 450, 466, 65031, 65097] 0 (.node [56, 146, 292, 448, 65031, 65097, 65215, 65275] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 450, 486, 65031, 65097] 0 .leaf .leaf))) (.node [56, 146, 292, 452, 466, 65031, 65097] 0 (.node [56, 146, 292, 450, 65031, 65097, 65481] 0 (.node [56, 146, 292, 450, 65031, 65097, 65103] 0 (.node [56, 146, 292, 450, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 450, 65031, 65097, 65483] 0 .leaf .leaf)) (.node [56, 146, 292, 466, 484, 65025, 65031, 65097] 0 (.node [56, 146, 292, 466, 484, 502, 65031, 65097] 0 (.node [56, 146, 292, 452, 65031, 65097, 65481] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 466, 484, 65031, 65087, 65097] 0 .leaf .leaf))))
def b8p23 : Cache := (.node [56, 146, 292, 466, 65031, 65097, 65103, 65481] 0 (.node [56, 146, 292, 466, 484, 65031, 65097, 65511] 0 (.node [56, 146, 292, 466, 484, 65031, 65097, 65495] 0 (.node [56, 146, 292, 466, 484, 65031, 65097, 65481] 0 (.node [56, 146, 292, 466, 484, 65031, 65097, 65479] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 466, 484, 65031, 65097, 65499] 0 .leaf .leaf)) (.node [56, 146, 292, 466, 65025, 65031, 65097, 65479] 0 (.node [56, 146, 292, 466, 506, 65031, 65097, 65481] 0 (.node [56, 146, 292, 466, 502, 65031, 65097, 65479] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 466, 65031, 65097, 65103, 65479] 0 .leaf .leaf))) (.node [56, 146, 292, 466, 65031, 65097, 65481, 65487] 0 (.node [56, 146, 292, 466, 65031, 65097, 65479, 65481] 0 (.node [56, 146, 292, 466, 65031, 65097, 65473] 0 (.node [56, 146, 292, 466, 65031, 65097, 65103, 65487] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 466, 65031, 65097, 65479, 65499] 0 .leaf .leaf)) (.node [56, 146, 292, 466, 65031, 65097, 65481, 65499] 0 (.node [56, 146, 292, 466, 65031, 65097, 65481, 65495] 0 .leaf .leaf) (.node [56, 146, 292, 466, 65031, 65097, 65481, 65517] 0 .leaf .leaf))))
def b8p24 : Cache := (.node [56, 146, 292, 466, 484, 65031, 65097, 65103] 0 b8p22 b8p23)
def b8p25 : Cache := (.node [56, 146, 316, 448, 65031, 65063, 65097] 0 (.node [56, 146, 292, 484, 65031, 65097, 65481, 65487] 0 (.node [56, 146, 292, 484, 65031, 65097, 65473] 0 (.node [56, 146, 292, 484, 65031, 65097, 65103, 65481] 0 (.node [56, 146, 292, 480, 65031, 65097, 65103] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 484, 65031, 65097, 65479, 65481] 0 .leaf .leaf)) (.node [56, 146, 300, 448, 65031, 65039, 65097] 0 (.node [56, 146, 292, 504, 65031, 65097, 65479, 65481] 0 (.node [56, 146, 292, 484, 65031, 65103, 65481] 0 .leaf .leaf) .leaf) (.node [56, 146, 316, 448, 484, 65031, 65087, 65097] 0 .leaf .leaf))) (.node [56, 146, 438, 484, 504, 65031, 65097] 0 (.node [56, 146, 316, 480, 65031, 65097] 0 (.node [56, 146, 316, 466, 484, 65031, 65097] 0 (.node [56, 146, 316, 448, 65031, 65087, 65097, 65319] 0 .leaf .leaf) .leaf) (.node [56, 146, 316, 484, 504, 65031, 65097] 0 .leaf .leaf)) (.node [56, 146, 466, 484, 65031, 65097, 65319] 0 (.node [56, 146, 448, 484, 65031, 65087, 65097, 65319] 0 .leaf .leaf) (.node [56, 146, 484, 65031, 65097, 65319, 65481] 0 .leaf .leaf))))
def b8p26 : Cache := (.node [56, 292, 448, 65025, 65103, 65171] 0 (.node [56, 186, 292, 448, 65031, 65097, 65103, 65175] 0 (.node [56, 186, 292, 448, 65025, 65031, 65097, 65175] 0 (.node [56, 186, 292, 448, 65025, 65031, 65097, 65171] 0 (.node [56, 186, 292, 448, 466, 65031, 65097, 65103] 0 .leaf .leaf) .leaf) (.node [56, 186, 292, 448, 65031, 65047, 65097] 0 .leaf .leaf)) (.node [56, 292, 448, 466, 65031, 65097, 65103, 65175] 0 (.node [56, 292, 448, 466, 65025, 65031, 65097, 65175] 0 (.node [56, 292, 402, 448, 65031, 65097, 65103] 0 .leaf .leaf) .leaf) (.node [56, 292, 448, 65025, 65031, 65097, 65171, 65211] 0 .leaf .leaf))) (.node [56, 438, 448, 65031, 65243, 65389] 0 (.node [56, 402, 448, 484, 65031, 65097] 0 (.node [56, 292, 448, 65031, 65097, 65103, 65171] 0 (.node [56, 292, 448, 65027, 65097, 65175] 0 .leaf .leaf) .leaf) (.node [56, 402, 484, 65031, 65097] 0 .leaf .leaf)) (.node [146, 292, 448, 65031, 65039, 65097, 65145] 0 (.node [56, 438, 466, 484, 65031, 65097] 0 .leaf .leaf) (.node [146, 292, 448, 65031, 65039, 65145] 0 .leaf .leaf))))
def b8p27 : Cache := (.node [56, 186, 292, 448, 466, 65025, 65031, 65097] 0 b8p25 b8p26)
def b8p28 : Cache := (.node [56, 146, 292, 466, 65031, 65103, 65481] 0 b8p24 b8p27)
def b8p29 : Cache := (.node [56, 146, 292, 448, 65031, 65097, 65103, 65519] 0 b8p21 b8p28)
def bank8 : Cache := (.node [56, 146, 292, 448, 484, 65031, 65047, 65097] 0 b8p14 b8p29)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
abbrev a8 := pricedAudit minorT minorPairs 7 bank7 hint7
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb8p0 : b8p0.inspect a8=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb8p1 : b8p1.inspect a8=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb8p2 : b8p2.inspect a8=true := by
  simp only [b8p2, Cache.inspect, checkb8p0, checkb8p1, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb8p3 : b8p3.inspect a8=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb8p4 : b8p4.inspect a8=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb8p5 : b8p5.inspect a8=true := by
  simp only [b8p5, Cache.inspect, checkb8p3, checkb8p4, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb8p6 : b8p6.inspect a8=true := by
  simp only [b8p6, Cache.inspect, checkb8p2, checkb8p5, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb8p7 : b8p7.inspect a8=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb8p8 : b8p8.inspect a8=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb8p9 : b8p9.inspect a8=true := by
  simp only [b8p9, Cache.inspect, checkb8p7, checkb8p8, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb8p10 : b8p10.inspect a8=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb8p11 : b8p11.inspect a8=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb8p12 : b8p12.inspect a8=true := by
  simp only [b8p12, Cache.inspect, checkb8p10, checkb8p11, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb8p13 : b8p13.inspect a8=true := by
  simp only [b8p13, Cache.inspect, checkb8p9, checkb8p12, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb8p14 : b8p14.inspect a8=true := by
  simp only [b8p14, Cache.inspect, checkb8p6, checkb8p13, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb8p15 : b8p15.inspect a8=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb8p16 : b8p16.inspect a8=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb8p17 : b8p17.inspect a8=true := by
  simp only [b8p17, Cache.inspect, checkb8p15, checkb8p16, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb8p18 : b8p18.inspect a8=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb8p19 : b8p19.inspect a8=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb8p20 : b8p20.inspect a8=true := by
  simp only [b8p20, Cache.inspect, checkb8p18, checkb8p19, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb8p21 : b8p21.inspect a8=true := by
  simp only [b8p21, Cache.inspect, checkb8p17, checkb8p20, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb8p22 : b8p22.inspect a8=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb8p23 : b8p23.inspect a8=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb8p24 : b8p24.inspect a8=true := by
  simp only [b8p24, Cache.inspect, checkb8p22, checkb8p23, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb8p25 : b8p25.inspect a8=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb8p26 : b8p26.inspect a8=true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb8p27 : b8p27.inspect a8=true := by
  simp only [b8p27, Cache.inspect, checkb8p25, checkb8p26, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb8p28 : b8p28.inspect a8=true := by
  simp only [b8p28, Cache.inspect, checkb8p24, checkb8p27, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkb8p29 : b8p29.inspect a8=true := by
  simp only [b8p29, Cache.inspect, checkb8p21, checkb8p28, Bool.and_true] <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkbank8 : bank8.inspect a8=true := by
  simp only [bank8, Cache.inspect, checkb8p14, checkb8p29, Bool.and_true] <;> decide +kernel
theorem audit8 : bank8.inspect (pricedAudit minorT minorPairs 7 bank7 hint7)=true := checkbank8
theorem safe8 : knownSafe minorT 8 bank8 :=
  safe_prices minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 7 _ _ _ safe7 audit8
def tab9 : Blob := (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 26542212641554484) (.data 24402186700999168)) (.data 15399176049328128)) (.branch 2 (.branch 1 (.data 233967807365889) (.data 234756523213749)) (.data 32181884228328192))) (.branch 3 (.branch 2 (.branch 1 (.data 28148603089064624) (.data 115804228224256)) (.data 25488068163164456)) (.branch 2 (.branch 1 (.data 27263506696900993) (.data 7886089394754353)) (.data 28151903885989561)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 26143433754148864) (.data 32088402116329517)) (.data 29847118831173684)) (.branch 2 (.branch 1 (.data 4398109523976) (.data 17776985496859)) (.data 15301559736864256))) (.branch 3 (.branch 2 (.branch 1 (.data 48146648503) (.data 21392755469074432)) (.data 12384903001800735)) (.branch 2 (.branch 1 (.data 29836347619415702) (.data 12956645022580795)) (.data 595593088)))))
def hint9 (ws : List W) :=
  let h := bankHash ws
  tagTable.getD ((grab tab9 (0 + ((h*858592090+1558853856)%4294967291)%63)) ^^^ (grab tab9 (63 + ((h*2070051003+2282239685)%4294967291)%63)) ^^^ (grab tab9 (126 + ((h*4083917502+1311234912)%4294967291)%63))) 0
def bank9 : Cache := (.node [56, 146, 292, 448, 65025, 65031, 65097, 65389] 0 (.node [56, 146, 186, 292, 448, 65031, 65097, 65103] 0 (.node [4, 56, 146, 292, 448, 65031, 65097, 65145] 0 (.node [4, 56, 146, 292, 448, 65031, 65087, 65097] 0 (.node [4, 56, 60, 146, 292, 448, 65031, 65097] 0 (.node [4, 16, 56, 146, 292, 448, 65031, 65097] 0 .leaf .leaf) (.node [4, 56, 146, 186, 292, 448, 65031, 65097] 0 .leaf .leaf)) (.node [4, 56, 146, 292, 448, 65031, 65097, 65103] 0 (.node [4, 56, 146, 292, 448, 65031, 65097] 0 .leaf .leaf) .leaf)) (.node [16, 56, 146, 292, 448, 65025, 65031, 65097] 0 (.node [4, 56, 146, 448, 65097, 65319] 0 (.node [4, 56, 146, 448, 65031, 65097, 65319] 0 .leaf .leaf) .leaf) (.node [56, 146, 186, 292, 448, 65031, 65087, 65097] 0 (.node [56, 146, 186, 292, 448, 65025, 65031, 65097] 0 .leaf .leaf) .leaf))) (.node [56, 146, 292, 448, 484, 65025, 65031, 65097] 0 (.node [56, 146, 292, 316, 448, 65025, 65031, 65097] 0 (.node [56, 146, 186, 292, 448, 65031, 65097, 65319] 0 (.node [56, 146, 186, 292, 448, 65031, 65097, 65215] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 466, 65031, 65087, 65097] 0 (.node [56, 146, 292, 316, 448, 65031, 65097, 65103] 0 .leaf .leaf) .leaf)) (.node [56, 146, 292, 448, 65025, 65031, 65097] 0 (.node [56, 146, 292, 448, 65025, 65031, 65081, 65097] 0 (.node [56, 146, 292, 448, 484, 65031, 65097, 65103] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65025, 65031, 65097, 65145] 0 (.node [56, 146, 292, 448, 65025, 65031, 65097, 65103] 0 .leaf .leaf) .leaf)))) (.node [56, 146, 292, 448, 65031, 65097, 65103, 65145] 0 (.node [56, 146, 292, 448, 65031, 65047, 65097] 0 (.node [56, 146, 292, 448, 65029, 65031, 65097] 0 (.node [56, 146, 292, 448, 65025, 65103] 0 (.node [56, 146, 292, 448, 65025, 65031, 65103] 0 .leaf .leaf) (.node [56, 146, 292, 448, 65027, 65031, 65097] 0 .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65039, 65097] 0 (.node [56, 146, 292, 448, 65029, 65031, 65097, 65389] 0 .leaf .leaf) .leaf)) (.node [56, 146, 292, 448, 65031, 65087, 65097, 65175] 0 (.node [56, 146, 292, 448, 65031, 65087, 65097, 65103] 0 (.node [56, 146, 292, 448, 65031, 65063, 65097] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65087, 65097, 65479] 0 (.node [56, 146, 292, 448, 65031, 65087, 65097, 65243] 0 .leaf .leaf) .leaf))) (.node [56, 146, 292, 450, 65031, 65097] 0 (.node [56, 146, 292, 448, 65031, 65097, 65103, 65391] 0 (.node [56, 146, 292, 448, 65031, 65097, 65103, 65319] 0 (.node [56, 146, 292, 448, 65031, 65097, 65103, 65151] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65215] 0 (.node [56, 146, 292, 448, 65031, 65097, 65151] 0 .leaf .leaf) .leaf)) (.node [56, 146, 292, 466, 65031, 65097, 65481] 0 (.node [56, 146, 292, 466, 65031, 65097, 65479] 0 (.node [56, 146, 292, 466, 484, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [56, 292, 448, 65025, 65031, 65097, 65171] 0 (.node [56, 146, 292, 504, 65031, 65097, 65479] 0 .leaf .leaf) .leaf)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit9 : bank9.inspect (pricedAudit minorT minorPairs 8 bank8 hint8)=true := by decide +kernel
theorem safe9 : knownSafe minorT 9 bank9 :=
  safe_prices minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 8 _ _ _ safe8 audit9
def tab10 : Blob := (.branch 2 (.branch 1 (.data 212973738066604) (.data 29506747178374400)) (.branch 1 (.data 6824138549) (.data 741175)))
def hint10 (ws : List W) :=
  let h := bankHash ws
  tagTable.getD ((grab tab10 (0 + ((h*1692413218+678849731)%4294967291)%9)) ^^^ (grab tab10 (9 + ((h*4192623069+3982447036)%4294967291)%9)) ^^^ (grab tab10 (18 + ((h*3190262152+761680006)%4294967291)%9))) 0
def bank10 : Cache := (.node [56, 146, 292, 448, 65025, 65031, 65097] 0 (.node [56, 146, 186, 292, 448, 65031, 65097] 0 (.node [4, 56, 146, 292, 448, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65103] 0 (.node [56, 146, 292, 448, 65031, 65087, 65097] 0 .leaf .leaf) .leaf))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit10 : bank10.inspect (pricedAudit minorT minorPairs 9 bank9 hint9)=true := by decide +kernel
theorem safe10 : knownSafe minorT 10 bank10 :=
  safe_prices minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 9 _ _ _ safe9 audit10
def hint11 (_ : List W) := 0
def bank11 : Cache := (.node [56, 146, 292, 448, 65031, 65097] 0 .leaf .leaf)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit11 : bank11.inspect (pricedAudit minorT minorPairs 10 bank10 hint10)=true := by decide +kernel
theorem safe11 : knownSafe minorT 11 bank11 :=
  safe_prices minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 10 _ _ _ safe10 audit11
theorem lower : ¬ build basicOps minorT.toFinset 11 minorRaw.toFinset := by
  intro h
  obtain ⟨S,sub,hrun⟩ := compress h
  let ws := minorRaw.filter (fun w => decide (w ∈ S))
  have he : ws.toFinset=S := by
    ext v; simp only [ws,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => h.2, fun hv => ⟨List.mem_toFinset.mp (sub hv),hv⟩⟩
  have hnd : ws.Nodup := (by decide : minorRaw.Nodup).filter _
  have hr : live basicOps minorT.toFinset 11 ws.toFinset := he.symm ▸ hrun
  have go := candidate_live minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 11 bank11 safe11 hnd hr
  have yes : minorRaw.sublists.any (candidate minorT minorPairs 11 bank11)=true :=
    List.any_eq_true.mpr ⟨ws,List.mem_sublists.mpr List.filter_sublist,go⟩
  have no : minorRaw.sublists.any (candidate minorT minorPairs 11 bank11)=false := by decide +kernel
  exact Bool.noConfusion (yes.symm.trans no)
end Minor0

namespace Wide
abbrev allBits : W := BitVec.allOnes 16
def constant (w : W) : Prop := w = 0 ∨ w = allBits
instance (w : W) : Decidable (constant w) := inferInstanceAs (Decidable (_ ∨ _))
def weight (φ : W → W) (x : W) : ℕ := if constant (φ x) then 1 else 0
def mass (φ : W → W) (s : Finset W) := ∑ x ∈ s, weight φ x
def stock (φ : W → W) (s : Finset W) := insert 0 (insert allBits (s.image φ))

theorem build_lift {T S U : Finset W} {d : ℕ} (h : build basicOps T d U) (hu : U ⊆ S) :
    build basicOps T d S := by
  induction d generalizing S U with
  | zero => exact Finset.Subset.trans h hu
  | succ d ih =>
    rcases h with skip | ⟨a,ha,b,hb,hn,z,hz,tail⟩
    · exact Or.inl (ih skip hu)
    · exact Or.inr ⟨a,hu ha,b,hu hb,hn,z,hz,ih tail (Finset.insert_subset_insert _ hu)⟩

theorem weight_le (φ : W → W) (x : W) : weight φ x ≤ 1 := by
  unfold weight; split <;> omega

theorem mass_insert_le (φ : W → W) (r : Finset W) (a : W) :
    mass φ (insert a r) ≤ weight φ a + mass φ r := by
  by_cases h : a ∈ r
  · simp [Finset.insert_eq_of_mem h]
  · simp [mass,Finset.sum_insert h]

theorem stock_closed (φ : W → W) {a b z : W} (hz : φ z ∈ basicOps (φ a) (φ b))
    (ha : constant (φ a) ∨ constant (φ b)) :
    constant (φ z) ∨ φ z = φ a ∨ φ z = φ b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  have la (x : W) : allBits &&& x = x := BitVec.allOnes_and
  have ra (x : W) : x &&& allBits = x := BitVec.and_allOnes
  have lo (x : W) : allBits ||| x = allBits := BitVec.allOnes_or
  have ro (x : W) : x ||| allBits = allBits := BitVec.or_allOnes
  rcases hz with h|h <;> rw [h] <;>
    rcases ha with (ca|ca)|(cb|cb) <;> first | rw [ca] | rw [cb]
  all_goals (try simp only [la,ra,lo,ro]) <;> simp [constant]

theorem contract_aux (φ : W → W) (hom : ∀ a b z, z ∈ basicOps a b → φ z ∈ basicOps (φ a) (φ b))
    {T : Finset W} (nc : ∀ t ∈ T, ¬constant (φ t)) {n : ℕ} {s : Finset W}
    (h : live basicOps T n s) :
    ∃ q, build basicOps (T.image φ) q (stock φ s) ∧ q + mass φ s ≤ n := by
  induction n generalizing s with
  | zero =>
    change s = T at h
    subst s
    have zero : mass φ T = 0 := Finset.sum_eq_zero fun i hi => by simp [weight,nc i hi]
    exact ⟨0,fun _ hu => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),by simp [zero]⟩
  | succ n ih =>
    rcases h with skip|⟨a,ha,b,hb,hn,z,hz,hout,r,eq,tail⟩
    · obtain ⟨q,hb,le⟩ := ih skip
      exact ⟨q,hb,by omega⟩
    · subst s
      have nz : z ∉ r := fun hr => hout (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr))
      have hz' := hom a b z hz
      obtain ⟨q,hb,le⟩ := ih tail
      have m1 := mass_insert_le φ (insert b r) a
      have m2 := mass_insert_le φ r b
      have mz : mass φ (insert z r) = weight φ z + mass φ r := by simp [mass,nz]
      rw [mz] at le
      let S := stock φ (insert a (insert b r))
      have ha' : φ a ∈ S := by simp [S,stock]
      have hb' : φ b ∈ S := by simp [S,stock]
      have lift (V : Finset W) (hV : S ⊆ V) (hZ : φ z ∈ V) : stock φ (insert z r) ⊆ V := by
        intro x hx
        simp only [stock,Finset.image_insert,Finset.mem_insert] at hx
        rcases hx with rfl|rfl|rfl|hm
        · exact hV (by simp [S,stock])
        · exact hV (by simp [S,stock])
        · exact hZ
        · exact hV (by simp [S,stock,hm])
      by_cases c : constant (φ a) ∨ constant (φ b)
      · have got : φ z ∈ S := by
          rcases stock_closed φ hz' c with (eq|eq)|eq|eq
          · simp [S,stock,eq]
          · simp [S,stock,eq]
          · exact eq ▸ ha'
          · exact eq ▸ hb'
        refine ⟨q,build_lift hb (lift S (fun _ h => h) got),?_⟩
        by_cases ca : constant (φ a) <;> by_cases cb : constant (φ b)
        · have cz : constant (φ z) := by
            rcases stock_closed φ hz' c with h|h|h
            · exact h
            · exact h ▸ ca
            · exact h ▸ cb
          simp only [weight,if_pos ca,if_pos cb,if_pos cz] at m1 m2 le
          omega
        · simp only [weight,if_pos ca,if_neg cb] at m1 m2; omega
        · simp only [weight,if_neg ca,if_pos cb] at m1 m2; omega
        · exact False.elim (c.elim ca cb)
      · have ca : ¬constant (φ a) := fun t => c (.inl t)
        have cb : ¬constant (φ b) := fun t => c (.inr t)
        simp only [weight,if_neg ca,if_neg cb] at m1 m2
        by_cases same : φ a = φ b
        · have eq : φ z = φ a := by
            rw [← same] at hz'
            simpa [basicOps,ops] using hz'
          exact ⟨q,build_lift hb (lift S (fun _ h => h) (eq ▸ ha')),by omega⟩
        · exact ⟨q+1,Or.inr ⟨_,ha',_,hb',same,_,hz',build_lift hb (lift (insert (φ z) S)
             (fun _ h => Finset.mem_insert_of_mem h) (Finset.mem_insert_self _ _))⟩,by omega⟩


def coord (i : Fin 16) (m code : Nat) :=
  (code >>> (4*(if i.val<m then i.val else 0))) % 16
def rectangle (m code : Nat) (w : W) : W :=
  (BitVec.ofBoolListLE (List.ofFn fun i : Fin 16 => w.getLsbD (coord i m code))).cast List.length_ofFn
theorem rectangle_bit (m code : Nat) (w : W) (i : Fin 16) :
    (rectangle m code w).getLsbD i.val = w.getLsbD (coord i m code) := by
  simp only [rectangle,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  simp [i.isLt]
theorem rectangle_hom (m code : Nat) (a b z : W) (hz : z∈basicOps a b) :
    rectangle m code z ∈ basicOps (rectangle m code a) (rectangle m code b) := by
  simp only [basicOps,ops,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hz ⊢
  rcases hz with rfl|rfl
  · left; apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [rectangle_bit m code _ ⟨i,hi⟩,BitVec.getLsbD_and,BitVec.getLsbD_and,
      rectangle_bit m code a ⟨i,hi⟩,rectangle_bit m code b ⟨i,hi⟩]
  · right; apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [rectangle_bit m code _ ⟨i,hi⟩,BitVec.getLsbD_or,BitVec.getLsbD_or,
      rectangle_bit m code a ⟨i,hi⟩,rectangle_bit m code b ⟨i,hi⟩]

def rawPlus (R : List W) := 0 :: (BitVec.allOnes 16) :: R
def onceBank (R : List W) := R ++ (R.flatMap fun a => R.flatMap fun b => ops a b)
def expense (R V : List W) := V.countP fun v => !(R.contains v)
theorem makeBank (T : Finset W) (R V : List W)
    (hv : ∀ w∈V, w∈onceBank R) {U : Finset W} (hr : R.toFinset ⊆ U) (q : Nat)
    (tail : build basicOps T q (V.toFinset ∪ U)) :
    build basicOps T (q + expense R V) U := by
  induction V generalizing U with
  | nil => simpa [expense] using tail
  | cons z zs ih =>
    have cut : build basicOps T q (zs.toFinset ∪ insert z U) := by
      have eq : zs.toFinset ∪ insert z U = (z::zs).toFinset ∪ U := by
        ext w
        simp only [Finset.mem_union,Finset.mem_insert,List.toFinset_cons]
        tauto
      rw [eq]; exact tail
    have after := ih (fun w hw => hv w (List.mem_cons_of_mem _ hw))
      (U:=insert z U) (fun u hu => Finset.mem_insert_of_mem (hr hu)) cut
    by_cases h : z ∈ R
    · have zz := hr (List.mem_toFinset.mpr h)
      rw [Finset.insert_eq_of_mem zz] at after
      simpa [expense,List.countP_cons,h] using after
    · have got := hv z (by simp)
      simp only [onceBank,List.mem_append,List.mem_flatMap] at got
      rcases got with e|⟨a,ha,b,hb,hop⟩
      · exact False.elim (h e)
      · have ne : a ≠ b := by
          intro same; subst b
          have eq : z=a := by simpa [ops] using hop
          exact h (eq ▸ ha)
        have use : build basicOps T ((q+expense R zs)+1) U :=
          Or.inr ⟨a,hr (List.mem_toFinset.mpr ha),b,hr (List.mem_toFinset.mpr hb),ne,z,List.mem_toFinset.mpr hop,after⟩
        simpa [expense,List.countP_cons,h,Nat.add_assoc] using use

theorem baseWithoutConstants (T R : List W) (k : Nat) (nc : ∀ w∈T.toFinset,w≠0 ∧ w≠BitVec.allOnes 16)
    (h : build basicOps T.toFinset k (rawPlus R).toFinset) :
    build basicOps T.toFinset k R.toFinset := by
  obtain ⟨S,sub,hr⟩ := compress h
  have small : S ⊆ R.toFinset := by
    intro w hw
    have nn := blockedConst nc hr w hw
    have hm := List.mem_toFinset.mp (sub hw)
    simp only [rawPlus,List.mem_cons] at hm
    exact List.mem_toFinset.mpr ((hm.resolve_left nn.1).resolve_left nn.2)
  have bridge {d : Nat} {Z : Finset W} (run : live basicOps T.toFinset d Z) :
      build basicOps T.toFinset d Z := by
    induction d generalizing Z with
    | zero => change Z=T.toFinset at run; exact run ▸ Finset.Subset.rfl
    | succ d ih =>
      rcases run with skip|⟨a,ha,b,hb,ne,z,hz,hnc,rest,eq,tail⟩
      · exact Or.inl (ih skip)
      · refine Or.inr ⟨a,ha,b,hb,ne,z,hz,build_lift (ih tail) ?_⟩
        apply Finset.insert_subset_insert
        intro x hx; rw [eq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
  exact build_lift (bridge hr) small

theorem extend_budget_build {T B : Finset W} {d k : Nat} (h : build basicOps T d B) (le : d≤k) : build basicOps T k B := by
  induction le with
  | refl => exact h
  | step _ ih => exact Or.inl ih

def chartCheck (T A R : List W) (k p m code : Nat) (ws : List W) :=
  let V := ws.map (rectangle m code)
  let U := rawPlus R
  decide (V.length ≤ 16) && decide ((T.map (rectangle m code)).toFinset=A.toFinset) &&
    decide (k + expense U V < p + mass (rectangle m code) ws.toFinset) &&
      V.all fun v => (onceBank U).contains v

theorem chartCheck_sound (T A R : List W) (k p m code : Nat) (ws : List W)
    (hbase : ¬ build basicOps A.toFinset (p-1) R.toFinset)
    (nn : ∀ w∈A.toFinset,w≠0 ∧ w≠BitVec.allOnes 16) (h : chartCheck T A R k p m code ws=true) :
    ¬live basicOps T.toFinset k ws.toFinset := by
  intro held
  simp only [chartCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  let φ := rectangle m code
  have im : T.toFinset.image φ=A.toFinset := by
    rw [←h.1.1.2]; ext w; simp [φ]
  have nc : ∀ w∈T.toFinset, ¬constant (φ w) := by
    intro w hw cw
    have n := nn _ (im ▸ Finset.mem_image_of_mem φ hw)
    exact cw.elim n.1 n.2
  obtain ⟨q,hb,le⟩ := contract_aux φ (rectangle_hom m code) nc held
  rw [im] at hb
  let V := ws.map φ
  let R' := rawPlus R
  have sub : stock φ ws.toFinset ⊆ V.toFinset ∪ R'.toFinset := by
    intro w hw; simp only [stock,Finset.mem_insert] at hw
    rcases hw with rfl|rfl|hm
    · simp [R',rawPlus]
    · simp [R',rawPlus,allBits]
    · exact Finset.mem_union_left _ (by simpa [V] using hm)
  have gen := makeBank A.toFinset R' V (fun w hw => List.contains_iff_mem.mp (List.all_eq_true.mp h.2 w hw))
    (U:=R'.toFinset) (fun _ hh => hh) q (build_lift hb sub)
  have rel : q+expense R' V ≤ p-1 := by
    have hh := h.1.2
    change k + expense R' V < p + mass φ ws.toFinset at hh
    omega
  apply hbase
  apply baseWithoutConstants A R (p-1) nn
  exact extend_budget_build gen rel


end Wide

set_option maxRecDepth 2000 in
set_option maxHeartbeats 0 in
theorem under10 : inputs.sublists.all (fun ws => !(cover flags ws) ||
  Wide.chartCheck targets Minor0.minorT Minor0.minorRaw 13 12 9 50070962976 ws)=true := by decide +kernel
theorem no_thirteen (C : Circuit) (j : Nat) (hm : Monotone2 C) (hs : C.size ≤ 13)
    (hf : PEqualNP.Represents.Represents A C)
    (hc : PEqualNP.Represents.Represents (fun u v => !(A u v)) {C with output:=j}) : False := by
  obtain ⟨S,sub,liveC⟩ := joint_live C j hm hf hc
  let ws := inputs.filter (fun w => decide (w∈S))
  have he : ws.toFinset=S := by
    ext v; simp only [ws,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => h.2, fun hv => ⟨List.mem_toFinset.mp (sub hv),hv⟩⟩
  have alive : live basicOps targets.toFinset 13 ws.toFinset := by
    rw [he]; simpa [targets,goals] using lift_live_budget liveC hs
  have sep := cover_live valid_flags alive
  have checked := List.all_eq_true.mp under10 ws (List.mem_sublists.mpr List.filter_sublist)
  have branch : Wide.chartCheck targets Minor0.minorT Minor0.minorRaw 13 12 9 50070962976 ws=true := by
    simpa [sep] using checked
  exact Wide.chartCheck_sound _ _ _ _ _ _ _ _ Minor0.lower (nonconstantList _ (by decide +kernel)) branch alive
end PEqualNP.Outside.L_clb_149Lower
