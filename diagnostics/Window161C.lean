import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_161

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


def goals : Finset W := {855, 64680}
def inputs : List W := [15,240,3840,61440,4369,8738,17476,34952]
def samp (k : Fin 16) : Fin 4 × Fin 4 := (⟨k.val / 4, by omega⟩,⟨k.val % 4, by omega⟩)
def A (u v : Fin 4) := (855 : ℕ).testBit (4 * u.val + v.val)
theorem input_rows : ∀ k : Fin 16,
  inputs.map (bit k) = PEqualNP.Represents.oneEach (samp k).1 (samp k).2 := by decide +kernel
theorem goal_rows : ∀ k : Fin 16, bit k 855 = A (samp k).1 (samp k).2 ∧
    bit k 64680 = !(A (samp k).1 (samp k).2) := by decide +kernel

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
  apply compile C.gates (fun t => if t = 855 then C.output else j) hg inputs _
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

def targets : List W := [855,64680]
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
def minorT := ([65053, 482] : List W)
def minorRaw := ([65031, 56, 448, 65097, 146, 292] : List W)
def minorPairs := pairList minorT 9
def bank0 : Cache := .leaf
theorem safe0 : knownSafe minorT 0 bank0 := by intro w h; simp [bank0, Cache.contains] at h
def bank1 : Cache := .leaf
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit1 : bank1.inspect (audit minorT minorPairs 0 bank0)=true := by decide +kernel
theorem safe1 : knownSafe minorT 1 bank1 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 0 _ _ safe0 audit1
def bank2 : Cache := (.node [316, 482, 65097, 65175] 0 .leaf .leaf)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit2 : bank2.inspect (audit minorT minorPairs 1 bank1)=true := by decide +kernel
theorem safe2 : knownSafe minorT 2 bank2 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 1 _ _ safe1 audit2
def bank3 : Cache := (.node [34, 316, 448, 65097, 65175] 0 (.node [20, 186, 448, 65097, 65319] 90417 (.node [2, 316, 480, 65097, 65175] 0 .leaf .leaf) (.node [32, 316, 450, 65097, 65175] 0 .leaf .leaf)) (.node [146, 316, 482, 65031, 65097] 0 (.node [56, 292, 482, 65097, 65175] 0 .leaf .leaf) .leaf))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit3 : bank3.inspect (audit minorT minorPairs 2 bank2)=true := by decide +kernel
theorem safe3 : knownSafe minorT 3 bank3 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 2 _ _ safe2 audit3
def bank4 : Cache := (.node [56, 146, 480, 65031, 65097, 65405] 86339 (.node [32, 146, 316, 480, 65031, 65097] 86339 (.node [8, 56, 292, 450, 65097, 65175] 86339 (.node [2, 186, 292, 448, 65031, 65113] 86323 (.node [2, 56, 292, 450, 65097, 65175] 86339 (.node [2, 56, 292, 448, 65031, 65113] 86323 (.node [2, 56, 146, 448, 65101, 65319] 86337 (.node [2, 32, 316, 448, 65097, 65175] 0 .leaf .leaf) .leaf) (.node [2, 56, 292, 450, 65031, 65113] 91443 (.node [2, 56, 292, 448, 65031, 65497] 86323 .leaf .leaf) .leaf)) (.node [2, 58, 292, 448, 65031, 65113] 86323 (.node [2, 56, 448, 484, 65031, 65113] 86323 (.node [2, 56, 292, 480, 65097, 65175] 0 .leaf .leaf) .leaf) (.node [2, 146, 316, 480, 65031, 65097] 0 .leaf .leaf))) (.node [4, 56, 292, 450, 65097, 65175] 86339 (.node [4, 56, 146, 450, 65097, 65319] 86337 (.node [4, 56, 146, 448, 65113, 65319] 90433 (.node [4, 56, 146, 448, 65101, 65319] 86337 .leaf .leaf) .leaf) (.node [4, 56, 146, 480, 65031, 65101] 86337 (.node [4, 56, 146, 480, 65031, 65097] 86337 .leaf .leaf) .leaf)) (.node [4, 186, 292, 448, 65031, 65113] 90417 (.node [4, 146, 316, 480, 65031, 65097] 86337 (.node [4, 60, 146, 480, 65031, 65097] 86337 .leaf .leaf) .leaf) (.node [8, 56, 146, 448, 65101, 65319] 86337 .leaf .leaf)))) (.node [20, 56, 146, 448, 65097, 65319] 91441 (.node [16, 56, 292, 450, 65097, 65175] 86323 (.node [16, 56, 292, 450, 65031, 65097] 86323 (.node [16, 56, 146, 448, 65101, 65319] 91441 (.node [8, 146, 316, 480, 65031, 65097] 86337 .leaf .leaf) .leaf) (.node [16, 56, 292, 450, 65047, 65097] 86323 (.node [16, 56, 292, 450, 65031, 65113] 86323 .leaf .leaf) .leaf)) (.node [16, 186, 292, 448, 65031, 65113] 86323 (.node [16, 186, 292, 448, 65031, 65101] 90417 (.node [16, 146, 316, 480, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [16, 186, 292, 480, 65031, 65097] 86323 .leaf .leaf))) (.node [32, 56, 146, 448, 65101, 65319] 86337 (.node [32, 56, 146, 448, 65031, 65101] 86337 (.node [24, 186, 292, 448, 65031, 65113] 86323 (.node [20, 186, 292, 448, 65031, 65097] 90417 .leaf .leaf) .leaf) (.node [32, 56, 146, 448, 65063, 65101] 86337 (.node [32, 56, 146, 448, 65031, 65485] 86337 .leaf .leaf) .leaf)) (.node [32, 56, 448, 466, 65031, 65101] 86337 (.node [32, 56, 292, 450, 65097, 65175] 0 (.node [32, 56, 146, 480, 65031, 65101] 90433 .leaf .leaf) .leaf) (.node [32, 146, 316, 450, 65031, 65097] 0 .leaf .leaf))))) (.node [56, 146, 448, 504, 65101, 65319] 86337 (.node [56, 146, 256, 448, 65101, 65319] 86337 (.node [56, 64, 146, 448, 65101, 65319] 86337 (.node [34, 146, 316, 448, 65031, 65097] 0 (.node [34, 56, 292, 448, 65097, 65175] 0 (.node [32, 186, 292, 448, 65031, 65113] 86323 .leaf .leaf) .leaf) (.node [56, 60, 146, 480, 65031, 65097] 86339 (.node [56, 58, 292, 448, 65031, 65113] 86323 .leaf .leaf) .leaf)) (.node [56, 130, 292, 450, 65097, 65175] 86339 (.node [56, 128, 146, 448, 65101, 65319] 86337 (.node [56, 64, 292, 450, 65097, 65175] 86323 .leaf .leaf) .leaf) (.node [56, 146, 186, 448, 65101, 65319] 91441 .leaf .leaf))) (.node [56, 146, 316, 448, 65101, 65319] 86337 (.node [56, 146, 292, 480, 65031, 65113] 90433 (.node [56, 146, 292, 450, 65031, 65101] 91443 (.node [56, 146, 292, 448, 65031, 65117] 90433 .leaf .leaf) .leaf) (.node [56, 146, 308, 480, 65031, 65097] 86339 (.node [56, 146, 292, 482, 65031, 65097] 0 .leaf .leaf) .leaf)) (.node [56, 146, 448, 480, 65031, 65101] 86337 (.node [56, 146, 448, 466, 65101, 65319] 86337 (.node [56, 146, 438, 448, 65101, 65319] 86339 .leaf .leaf) .leaf) (.node [56, 146, 448, 484, 65101, 65319] 86337 .leaf .leaf)))) (.node [56, 146, 448, 65101, 65319, 65343] 86337 (.node [56, 146, 448, 65087, 65101, 65319] 86337 (.node [56, 146, 448, 65031, 65101, 65511] 86337 (.node [56, 146, 448, 65031, 65063, 65101] 86337 (.node [56, 146, 448, 65029, 65101, 65319] 86337 .leaf .leaf) .leaf) (.node [56, 146, 448, 65063, 65101] 86337 (.node [56, 146, 448, 65031, 65319, 65485] 86337 .leaf .leaf) .leaf)) (.node [56, 146, 448, 65101, 65175, 65319] 86337 (.node [56, 146, 448, 65101, 65149, 65319] 86337 (.node [56, 146, 448, 65101, 65103, 65319] 86337 .leaf .leaf) .leaf) (.node [56, 146, 448, 65101, 65247, 65319] 86337 .leaf .leaf))) (.node [56, 146, 448, 65101, 65319, 65485] 86337 (.node [56, 146, 448, 65101, 65319, 65463] 86337 (.node [56, 146, 448, 65101, 65319, 65391] 86337 (.node [56, 146, 448, 65101, 65319, 65389] 86337 .leaf .leaf) .leaf) (.node [56, 146, 448, 65101, 65319, 65479] 86337 .leaf .leaf)) (.node [56, 146, 480, 508, 65031, 65097] 86339 (.node [56, 146, 480, 484, 65031, 65097] 86339 (.node [56, 146, 448, 65101, 65319, 65511] 86337 .leaf .leaf) .leaf) (.node [56, 146, 480, 65031, 65097, 65101] 86339 .leaf .leaf)))))) (.node [146, 186, 316, 480, 65031, 65097] 86339 (.node [56, 292, 450, 65047, 65097] 86339 (.node [56, 292, 448, 506, 65031, 65113] 86323 (.node [56, 256, 292, 450, 65097, 65175] 86323 (.node [56, 186, 292, 448, 65031, 65497] 86323 (.node [56, 150, 292, 450, 65031, 65097] 86339 (.node [56, 146, 480, 65031, 65101] 0 .leaf .leaf) .leaf) (.node [56, 186, 448, 484, 65031, 65113] 86323 (.node [56, 186, 292, 450, 65097, 65175] 86339 .leaf .leaf) .leaf)) (.node [56, 292, 448, 450, 65031, 65113] 86323 (.node [56, 292, 438, 450, 65097, 65175] 86339 (.node [56, 292, 316, 450, 65097, 65175] 0 .leaf .leaf) .leaf) (.node [56, 292, 448, 466, 65101, 65319] 86337 .leaf .leaf))) (.node [56, 292, 450, 65031, 65047, 65097] 86339 (.node [56, 292, 450, 486, 65097, 65175] 86339 (.node [56, 292, 450, 466, 65097, 65175] 86339 (.node [56, 292, 450, 466, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [56, 292, 450, 65025, 65097, 65175] 86323 (.node [56, 292, 450, 506, 65097, 65175] 86339 .leaf .leaf) .leaf)) (.node [56, 292, 450, 65031, 65097, 65495] 86339 (.node [56, 292, 450, 65031, 65097, 65247] 86339 (.node [56, 292, 450, 65031, 65097, 65113] 86339 .leaf .leaf) .leaf) (.node [56, 292, 450, 65031, 65113] 0 .leaf .leaf)))) (.node [56, 292, 450, 65097, 65175, 65483] 86339 (.node [56, 292, 450, 65097, 65175, 65247] 86339 (.node [56, 292, 450, 65097, 65145, 65175] 86339 (.node [56, 292, 450, 65097, 65103, 65175] 86339 (.node [56, 292, 450, 65087, 65097, 65175] 86323 .leaf .leaf) .leaf) (.node [56, 292, 450, 65097, 65175, 65243] 86339 (.node [56, 292, 450, 65097, 65175, 65215] 86323 .leaf .leaf) .leaf)) (.node [56, 292, 450, 65097, 65175, 65463] 86339 (.node [56, 292, 450, 65097, 65175, 65389] 86339 (.node [56, 292, 450, 65097, 65175, 65319] 86339 .leaf .leaf) .leaf) (.node [56, 292, 450, 65097, 65175, 65479] 86339 .leaf .leaf))) (.node [60, 146, 480, 65031, 65097] 86339 (.node [56, 448, 466, 65101, 65319] 86337 (.node [56, 448, 466, 65031, 65101, 65319] 86337 (.node [56, 292, 450, 65097, 65175, 65495] 86339 .leaf .leaf) .leaf) (.node [58, 292, 448, 65031, 65113] 86323 .leaf .leaf)) (.node [128, 146, 316, 480, 65031, 65097] 86337 (.node [64, 186, 292, 448, 65031, 65113] 86323 (.node [64, 146, 316, 480, 65031, 65097] 86337 .leaf .leaf) .leaf) (.node [128, 186, 292, 448, 65031, 65113] 86323 .leaf .leaf))))) (.node [186, 292, 316, 448, 65031, 65113] 86323 (.node [146, 316, 480, 65031, 65097, 65103] 86339 (.node [146, 316, 480, 498, 65031, 65097] 86339 (.node [146, 316, 438, 480, 65031, 65097] 86339 (.node [146, 288, 316, 480, 65031, 65097] 86339 (.node [146, 186, 448, 484, 65031, 65113] 86323 .leaf .leaf) .leaf) (.node [146, 316, 480, 484, 65031, 65097] 86339 (.node [146, 316, 446, 480, 65031, 65097] 86339 .leaf .leaf) .leaf)) (.node [146, 316, 480, 65025, 65031, 65097] 86339 (.node [146, 316, 480, 508, 65031, 65097] 86339 (.node [146, 316, 480, 504, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [146, 316, 480, 65031, 65087, 65097] 86337 .leaf .leaf))) (.node [146, 316, 480, 65031, 65097, 65389] 86339 (.node [146, 316, 480, 65031, 65097, 65243] 86339 (.node [146, 316, 480, 65031, 65097, 65175] 0 (.node [146, 316, 480, 65031, 65097, 65145] 86339 .leaf .leaf) .leaf) (.node [146, 316, 480, 65031, 65097, 65343] 86337 (.node [146, 316, 480, 65031, 65097, 65319] 86339 .leaf .leaf) .leaf)) (.node [146, 316, 480, 65031, 65097, 65513] 86339 (.node [146, 316, 480, 65031, 65097, 65511] 86339 (.node [146, 316, 480, 65031, 65097, 65405] 86339 .leaf .leaf) .leaf) (.node [186, 256, 292, 448, 65031, 65113] 86323 .leaf .leaf)))) (.node [186, 292, 448, 65031, 65113, 65175] 86323 (.node [186, 292, 448, 506, 65031, 65113] 86323 (.node [186, 292, 448, 466, 65031, 65113] 86323 (.node [186, 292, 446, 448, 65031, 65113] 86323 (.node [186, 292, 438, 448, 65031, 65113] 86339 .leaf .leaf) .leaf) (.node [186, 292, 448, 504, 65031, 65113] 86323 (.node [186, 292, 448, 484, 65031, 65113] 86323 .leaf .leaf) .leaf)) (.node [186, 292, 448, 65031, 65113, 65119] 86323 (.node [186, 292, 448, 65031, 65087, 65113] 86323 (.node [186, 292, 448, 65025, 65031, 65113] 86323 .leaf .leaf) .leaf) (.node [186, 292, 448, 65031, 65113, 65145] 86323 .leaf .leaf))) (.node [186, 292, 448, 65031, 65113, 65405] 86323 (.node [186, 292, 448, 65031, 65113, 65275] 86323 (.node [186, 292, 448, 65031, 65113, 65243] 86323 (.node [186, 292, 448, 65031, 65113, 65215] 86323 .leaf .leaf) .leaf) (.node [186, 292, 448, 65031, 65113, 65319] 90417 .leaf .leaf)) (.node [186, 316, 448, 65097, 65175, 65319] 0 (.node [186, 292, 448, 65031, 65113, 65497] 86323 (.node [186, 292, 448, 65031, 65113, 65479] 86323 .leaf .leaf) .leaf) (.node [186, 448, 484, 65031, 65113] 86323 .leaf .leaf)))))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit4 : bank4.inspect (audit minorT minorPairs 3 bank3)=true := by decide +kernel
theorem safe4 : knownSafe minorT 4 bank4 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 3 _ _ safe3 audit4
def bank5 : Cache := (.node [32, 146, 316, 448, 466, 65031, 65097] 86339 (.node [4, 56, 146, 448, 65097, 65103, 65319] 86337 (.node [2, 56, 292, 448, 65097, 65175, 65389] 86339 (.node [2, 56, 256, 292, 448, 65097, 65175] 86323 (.node [2, 32, 56, 292, 448, 65097, 65175] 0 (.node [2, 16, 56, 292, 448, 65047, 65097] 86323 (.node [2, 16, 56, 292, 448, 65031, 65097] 86323 (.node [2, 4, 56, 292, 448, 65097, 65175] 86339 (.node [2, 4, 56, 146, 448, 65097, 65319] 86337 .leaf .leaf) (.node [2, 8, 56, 292, 448, 65097, 65175] 86339 .leaf .leaf)) (.node [2, 16, 56, 292, 448, 65031, 65481] 86323 (.node [2, 16, 56, 292, 448, 65031, 65113] 86323 .leaf .leaf) .leaf)) (.node [2, 16, 58, 292, 448, 65031, 65097] 86323 (.node [2, 16, 56, 292, 450, 65031, 65097] 91443 (.node [2, 16, 56, 292, 448, 65097, 65175] 86323 .leaf .leaf) (.node [2, 16, 56, 448, 484, 65031, 65097] 86323 .leaf .leaf)) (.node [2, 18, 56, 292, 448, 65031, 65097] 86339 (.node [2, 16, 186, 292, 448, 65031, 65097] 86323 .leaf .leaf) .leaf))) (.node [2, 56, 146, 292, 448, 65097, 65175] 86339 (.node [2, 56, 128, 292, 448, 65097, 65175] 86323 (.node [2, 56, 58, 292, 448, 65097, 65175] 86339 (.node [2, 32, 146, 316, 448, 65031, 65097] 0 .leaf .leaf) (.node [2, 56, 64, 292, 448, 65097, 65175] 86323 .leaf .leaf)) (.node [2, 56, 146, 292, 448, 65031, 65113] 91443 (.node [2, 56, 146, 292, 448, 65031, 65101] 91443 .leaf .leaf) .leaf)) (.node [2, 56, 146, 292, 480, 65031, 65097] 0 (.node [2, 56, 146, 292, 450, 65097, 65175] 91443 (.node [2, 56, 146, 292, 450, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [2, 56, 186, 292, 448, 65097, 65175] 86339 (.node [2, 56, 150, 292, 448, 65031, 65097] 86339 .leaf .leaf) .leaf)))) (.node [2, 56, 292, 448, 65031, 65097, 65495] 86339 (.node [2, 56, 292, 448, 484, 65097, 65175] 86339 (.node [2, 56, 292, 448, 450, 65097, 65175] 86339 (.node [2, 56, 292, 316, 448, 65097, 65175] 0 (.node [2, 56, 292, 294, 448, 65097, 65175] 86339 .leaf .leaf) (.node [2, 56, 292, 438, 448, 65097, 65175] 86339 .leaf .leaf)) (.node [2, 56, 292, 448, 466, 65097, 65175] 86339 (.node [2, 56, 292, 448, 464, 65031, 65097] 86323 .leaf .leaf) .leaf)) (.node [2, 56, 292, 448, 65031, 65097, 65113] 86339 (.node [2, 56, 292, 448, 65025, 65097, 65175] 86323 (.node [2, 56, 292, 448, 504, 65097, 65175] 86339 .leaf .leaf) (.node [2, 56, 292, 448, 65031, 65047, 65097] 86339 .leaf .leaf)) (.node [2, 56, 292, 448, 65031, 65097, 65247] 86339 (.node [2, 56, 292, 448, 65031, 65097, 65175] 86339 .leaf .leaf) .leaf))) (.node [2, 56, 292, 448, 65097, 65145, 65175] 86339 (.node [2, 56, 292, 448, 65087, 65097, 65175] 86323 (.node [2, 56, 292, 448, 65031, 65175, 65481] 86339 (.node [2, 56, 292, 448, 65031, 65113] 0 .leaf .leaf) (.node [2, 56, 292, 448, 65047, 65097] 86339 .leaf .leaf)) (.node [2, 56, 292, 448, 65097, 65103, 65175] 86339 (.node [2, 56, 292, 448, 65097, 65099, 65175] 86339 .leaf .leaf) .leaf)) (.node [2, 56, 292, 448, 65097, 65175, 65243] 86339 (.node [2, 56, 292, 448, 65097, 65175, 65215] 86323 (.node [2, 56, 292, 448, 65097, 65175] 86339 .leaf .leaf) .leaf) (.node [2, 56, 292, 448, 65097, 65175, 65319] 86339 (.node [2, 56, 292, 448, 65097, 65175, 65247] 86339 .leaf .leaf) .leaf))))) (.node [4, 56, 146, 186, 448, 65097, 65319] 91441 (.node [4, 32, 56, 146, 448, 65031, 65101] 86337 (.node [2, 56, 292, 450, 65031, 65097, 65243] 86339 (.node [2, 56, 292, 448, 65097, 65175, 65495] 86339 (.node [2, 56, 292, 448, 65097, 65175, 65479] 86339 (.node [2, 56, 292, 448, 65097, 65175, 65463] 86339 .leaf .leaf) (.node [2, 56, 292, 448, 65097, 65175, 65481] 86339 .leaf .leaf)) (.node [2, 56, 292, 450, 65031, 65097, 65175] 95555 (.node [2, 56, 292, 450, 466, 65031, 65097] 86339 .leaf .leaf) .leaf)) (.node [4, 16, 56, 146, 448, 65097, 65319] 91441 (.node [2, 56, 448, 484, 65031, 65097, 65175] 86339 (.node [2, 56, 292, 450, 65097, 65175] 95555 .leaf .leaf) (.node [4, 8, 56, 146, 448, 65097, 65319] 86337 .leaf .leaf)) (.node [4, 32, 56, 146, 448, 65031, 65097] 86337 (.node [4, 16, 186, 292, 448, 65031, 65097] 90417 .leaf .leaf) .leaf))) (.node [4, 32, 146, 316, 448, 65031, 65097] 86337 (.node [4, 32, 56, 146, 480, 65031, 65097] 90433 (.node [4, 32, 56, 146, 448, 65063, 65097] 86337 (.node [4, 32, 56, 146, 448, 65031, 65481] 86337 .leaf .leaf) (.node [4, 32, 56, 146, 448, 65097, 65319] 86337 .leaf .leaf)) (.node [4, 32, 60, 146, 448, 65031, 65097] 86337 (.node [4, 32, 56, 448, 466, 65031, 65097] 86337 .leaf .leaf) .leaf)) (.node [4, 56, 64, 146, 448, 65097, 65319] 86337 (.node [4, 56, 60, 146, 448, 65097, 65319] 86337 (.node [4, 36, 56, 146, 448, 65031, 65097] 86337 .leaf .leaf) .leaf) (.node [4, 56, 146, 150, 448, 65097, 65319] 86337 (.node [4, 56, 128, 146, 448, 65097, 65319] 86337 .leaf .leaf) .leaf)))) (.node [4, 56, 146, 448, 480, 65031, 65097] 86337 (.node [4, 56, 146, 292, 450, 65031, 65097] 0 (.node [4, 56, 146, 292, 448, 65031, 65485] 86337 (.node [4, 56, 146, 292, 448, 65031, 65101] 86337 (.node [4, 56, 146, 256, 448, 65097, 65319] 86337 .leaf .leaf) (.node [4, 56, 146, 292, 448, 65031, 65113] 90433 .leaf .leaf)) (.node [4, 56, 146, 292, 448, 65101, 65319] 86337 (.node [4, 56, 146, 292, 448, 65097, 65319] 86337 .leaf .leaf) .leaf)) (.node [4, 56, 146, 438, 448, 65097, 65319] 86339 (.node [4, 56, 146, 294, 448, 65031, 65097] 86339 (.node [4, 56, 146, 292, 480, 65031, 65097] 90433 .leaf .leaf) (.node [4, 56, 146, 316, 448, 65097, 65319] 86337 .leaf .leaf)) (.node [4, 56, 146, 448, 466, 65097, 65319] 86337 (.node [4, 56, 146, 448, 452, 65097, 65319] 86337 .leaf .leaf) .leaf))) (.node [4, 56, 146, 448, 65031, 65097, 65511] 86337 (.node [4, 56, 146, 448, 65025, 65097, 65319] 86337 (.node [4, 56, 146, 448, 484, 65097, 65319] 86337 (.node [4, 56, 146, 448, 484, 65031, 65101] 86337 .leaf .leaf) (.node [4, 56, 146, 448, 504, 65097, 65319] 86337 .leaf .leaf)) (.node [4, 56, 146, 448, 65031, 65097, 65319] 86337 (.node [4, 56, 146, 448, 65031, 65063, 65097] 86337 .leaf .leaf) .leaf)) (.node [4, 56, 146, 448, 65063, 65097] 86337 (.node [4, 56, 146, 448, 65031, 65319, 65481] 86337 (.node [4, 56, 146, 448, 65031, 65101, 65319] 86337 .leaf .leaf) .leaf) (.node [4, 56, 146, 448, 65097, 65101, 65319] 86337 (.node [4, 56, 146, 448, 65087, 65097, 65319] 86337 .leaf .leaf) .leaf)))))) (.node [16, 186, 292, 448, 464, 65031, 65097] 86323 (.node [16, 56, 58, 292, 448, 65031, 65097] 86323 (.node [4, 56, 292, 448, 466, 65031, 65101] 86337 (.node [4, 56, 146, 448, 65097, 65319, 65391] 86337 (.node [4, 56, 146, 448, 65097, 65319] 86337 (.node [4, 56, 146, 448, 65097, 65175, 65319] 86337 (.node [4, 56, 146, 448, 65097, 65145, 65319] 86337 .leaf .leaf) (.node [4, 56, 146, 448, 65097, 65243, 65319] 86337 .leaf .leaf)) (.node [4, 56, 146, 448, 65097, 65319, 65389] 86337 (.node [4, 56, 146, 448, 65097, 65319, 65343] 86337 .leaf .leaf) .leaf)) (.node [4, 56, 146, 448, 65097, 65319, 65511] 86337 (.node [4, 56, 146, 448, 65097, 65319, 65479] 86337 (.node [4, 56, 146, 448, 65097, 65319, 65463] 86337 .leaf .leaf) (.node [4, 56, 146, 448, 65097, 65319, 65481] 86337 .leaf .leaf)) (.node [4, 56, 146, 480, 65031, 65097] 0 (.node [4, 56, 146, 448, 65101, 65319] 86337 .leaf .leaf) .leaf))) (.node [8, 56, 146, 292, 448, 65031, 65101] 86337 (.node [6, 56, 146, 292, 448, 65031, 65097] 86339 (.node [4, 56, 448, 466, 65031, 65097, 65319] 86337 (.node [4, 56, 292, 448, 466, 65097, 65319] 86337 .leaf .leaf) (.node [4, 56, 448, 466, 65097, 65319] 86337 .leaf .leaf)) (.node [8, 32, 146, 316, 448, 65031, 65097] 86337 (.node [8, 16, 186, 292, 448, 65031, 65097] 86323 .leaf .leaf) .leaf)) (.node [16, 18, 56, 292, 448, 65031, 65097] 86323 (.node [8, 56, 146, 292, 480, 65031, 65097] 86339 (.node [8, 56, 146, 292, 450, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [16, 32, 186, 292, 448, 65031, 65097] 86323 (.node [16, 32, 146, 316, 448, 65031, 65097] 86339 .leaf .leaf) .leaf)))) (.node [16, 56, 292, 448, 506, 65031, 65097] 86323 (.node [16, 56, 178, 292, 448, 65031, 65097] 86339 (.node [16, 56, 146, 292, 450, 65031, 65097] 91443 (.node [16, 56, 146, 292, 448, 65031, 65113] 86323 (.node [16, 56, 146, 292, 448, 65031, 65101] 91443 .leaf .leaf) (.node [16, 56, 146, 292, 448, 65031, 65497] 86323 .leaf .leaf)) (.node [16, 56, 146, 448, 484, 65031, 65113] 86323 (.node [16, 56, 146, 292, 480, 65031, 65097] 0 .leaf .leaf) .leaf)) (.node [16, 56, 186, 448, 484, 65031, 65097] 86323 (.node [16, 56, 186, 292, 448, 65031, 65113] 86323 (.node [16, 56, 186, 292, 448, 65031, 65097] 86323 .leaf .leaf) (.node [16, 56, 186, 292, 448, 65031, 65481] 86323 .leaf .leaf)) (.node [16, 56, 292, 448, 466, 65031, 65113] 86323 (.node [16, 56, 292, 448, 450, 65031, 65097] 86323 .leaf .leaf) .leaf))) (.node [16, 146, 186, 448, 484, 65031, 65097] 86323 (.node [16, 128, 186, 292, 448, 65031, 65097] 86323 (.node [16, 58, 292, 448, 65031, 65097] 86323 (.node [16, 56, 292, 450, 65031, 65097] 0 .leaf .leaf) (.node [16, 64, 186, 292, 448, 65031, 65097] 86323 .leaf .leaf)) (.node [16, 146, 186, 292, 448, 65031, 65113] 86323 (.node [16, 146, 186, 292, 448, 65031, 65097] 86323 .leaf .leaf) .leaf)) (.node [16, 186, 292, 316, 448, 65031, 65097] 86323 (.node [16, 186, 292, 308, 448, 65031, 65097] 86323 (.node [16, 186, 256, 292, 448, 65031, 65097] 86323 .leaf .leaf) .leaf) (.node [16, 186, 292, 446, 448, 65031, 65097] 86323 (.node [16, 186, 292, 438, 448, 65031, 65097] 86339 .leaf .leaf) .leaf))))) (.node [32, 56, 146, 292, 448, 65031, 65101] 90433 (.node [16, 186, 292, 448, 65031, 65097, 65243] 86323 (.node [16, 186, 292, 448, 65031, 65087, 65097] 86323 (.node [16, 186, 292, 448, 506, 65031, 65097] 86323 (.node [16, 186, 292, 448, 484, 65031, 65097] 86323 (.node [16, 186, 292, 448, 466, 65031, 65097] 86323 .leaf .leaf) (.node [16, 186, 292, 448, 504, 65031, 65097] 86323 .leaf .leaf)) (.node [16, 186, 292, 448, 65031, 65047, 65097] 86323 (.node [16, 186, 292, 448, 65025, 65031, 65097] 86323 .leaf .leaf) .leaf)) (.node [16, 186, 292, 448, 65031, 65097, 65145] 86323 (.node [16, 186, 292, 448, 65031, 65097, 65103] 86323 (.node [16, 186, 292, 448, 65031, 65097] 86323 .leaf .leaf) (.node [16, 186, 292, 448, 65031, 65097, 65113] 86323 .leaf .leaf)) (.node [16, 186, 292, 448, 65031, 65097, 65215] 86323 (.node [16, 186, 292, 448, 65031, 65097, 65175] 86323 .leaf .leaf) .leaf))) (.node [16, 186, 448, 484, 65031, 65097] 86323 (.node [16, 186, 292, 448, 65031, 65097, 65479] 86323 (.node [16, 186, 292, 448, 65031, 65097, 65319] 90417 (.node [16, 186, 292, 448, 65031, 65097, 65275] 86323 .leaf .leaf) (.node [16, 186, 292, 448, 65031, 65097, 65389] 86323 .leaf .leaf)) (.node [16, 186, 292, 448, 65031, 65113] 86323 (.node [16, 186, 292, 448, 65031, 65097, 65481] 86323 .leaf .leaf) .leaf)) (.node [24, 56, 146, 292, 448, 65031, 65113] 86339 (.node [20, 56, 146, 292, 448, 65031, 65097] 0 (.node [18, 56, 292, 448, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [32, 56, 60, 146, 448, 65031, 65097] 86339 (.node [32, 36, 56, 146, 448, 65031, 65097] 86339 .leaf .leaf) .leaf)))) (.node [32, 56, 146, 480, 484, 65031, 65097] 86339 (.node [32, 56, 146, 316, 480, 65031, 65097] 98627 (.node [32, 56, 146, 308, 448, 65031, 65097] 86339 (.node [32, 56, 146, 292, 450, 65031, 65097] 0 (.node [32, 56, 146, 292, 448, 65031, 65113] 90433 .leaf .leaf) (.node [32, 56, 146, 292, 480, 65031, 65097] 86339 .leaf .leaf)) (.node [32, 56, 146, 316, 448, 65031, 65481] 86339 (.node [32, 56, 146, 316, 448, 65031, 65097] 86339 .leaf .leaf) .leaf)) (.node [32, 56, 146, 448, 65031, 65097, 65101] 86339 (.node [32, 56, 146, 448, 508, 65031, 65097] 86339 (.node [32, 56, 146, 448, 452, 65031, 65097] 86337 .leaf .leaf) .leaf) (.node [32, 56, 146, 448, 65031, 65101] 0 (.node [32, 56, 146, 448, 65031, 65097, 65405] 86339 .leaf .leaf) .leaf))) (.node [32, 146, 186, 316, 448, 65031, 65097] 86339 (.node [32, 64, 146, 316, 448, 65031, 65097] 86337 (.node [32, 56, 316, 448, 466, 65031, 65097] 86339 (.node [32, 56, 146, 480, 65031, 65097, 65389] 86339 .leaf .leaf) (.node [32, 60, 146, 448, 65031, 65097] 86339 .leaf .leaf)) (.node [32, 146, 178, 316, 448, 65031, 65097] 86339 (.node [32, 128, 146, 316, 448, 65031, 65097] 86337 .leaf .leaf) .leaf)) (.node [32, 146, 292, 316, 480, 65031, 65097] 90433 (.node [32, 146, 292, 316, 448, 65031, 65097] 86339 (.node [32, 146, 256, 316, 448, 65031, 65097] 86337 .leaf .leaf) .leaf) (.node [32, 146, 316, 446, 448, 65031, 65097] 86339 (.node [32, 146, 316, 438, 448, 65031, 65097] 86339 .leaf .leaf) .leaf))))))) (.node [56, 146, 292, 448, 65097, 65101, 65319] 86339 (.node [56, 146, 292, 316, 448, 65031, 65113] 86339 (.node [56, 60, 146, 448, 65031, 65097, 65319] 86339 (.node [32, 146, 316, 448, 65031, 65097, 65319] 86339 (.node [32, 146, 316, 448, 65031, 65087, 65097] 86337 (.node [32, 146, 316, 448, 508, 65031, 65097] 86339 (.node [32, 146, 316, 448, 484, 65031, 65097] 86339 (.node [32, 146, 316, 448, 480, 65031, 65097] 86339 .leaf .leaf) (.node [32, 146, 316, 448, 504, 65031, 65097] 86339 .leaf .leaf)) (.node [32, 146, 316, 448, 65031, 65063, 65097] 86339 (.node [32, 146, 316, 448, 65025, 65031, 65097] 86339 .leaf .leaf) .leaf)) (.node [32, 146, 316, 448, 65031, 65097, 65145] 86339 (.node [32, 146, 316, 448, 65031, 65097, 65103] 86339 (.node [32, 146, 316, 448, 65031, 65097] 86339 .leaf .leaf) (.node [32, 146, 316, 448, 65031, 65097, 65129] 86339 .leaf .leaf)) (.node [32, 146, 316, 448, 65031, 65097, 65243] 86339 (.node [32, 146, 316, 448, 65031, 65097, 65175] 0 .leaf .leaf) .leaf))) (.node [34, 56, 146, 292, 448, 65031, 65097] 0 (.node [32, 146, 316, 448, 65031, 65097, 65479] 86339 (.node [32, 146, 316, 448, 65031, 65097, 65389] 86339 (.node [32, 146, 316, 448, 65031, 65097, 65343] 86337 .leaf .leaf) (.node [32, 146, 316, 448, 65031, 65097, 65405] 86339 .leaf .leaf)) (.node [32, 146, 316, 480, 65031, 65097] 98627 (.node [32, 146, 316, 448, 65031, 65097, 65481] 86339 .leaf .leaf) .leaf)) (.node [56, 58, 146, 292, 450, 65031, 65097] 86339 (.node [48, 56, 146, 292, 448, 65031, 65097] 86339 (.node [36, 56, 146, 448, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [56, 60, 146, 292, 448, 65031, 65101] 86339 (.node [56, 58, 292, 448, 65031, 65097, 65175] 86339 .leaf .leaf) .leaf)))) (.node [56, 146, 186, 292, 448, 65031, 65113] 0 (.node [56, 128, 146, 292, 480, 65031, 65097] 86339 (.node [56, 64, 146, 292, 480, 65031, 65097] 86339 (.node [56, 64, 146, 292, 448, 65031, 65113] 86323 (.node [56, 64, 146, 292, 448, 65031, 65101] 86337 .leaf .leaf) (.node [56, 64, 146, 292, 450, 65031, 65097] 86339 .leaf .leaf)) (.node [56, 128, 146, 292, 448, 65031, 65113] 86323 (.node [56, 128, 146, 292, 448, 65031, 65101] 86337 .leaf .leaf) .leaf)) (.node [56, 146, 178, 292, 480, 65031, 65097] 86339 (.node [56, 146, 150, 292, 448, 65031, 65101] 86339 (.node [56, 130, 146, 292, 450, 65031, 65097] 86339 .leaf .leaf) (.node [56, 146, 150, 292, 448, 65097, 65319] 86339 .leaf .leaf)) (.node [56, 146, 186, 292, 448, 65031, 65101] 0 (.node [56, 146, 186, 292, 448, 65031, 65097] 86339 .leaf .leaf) .leaf))) (.node [56, 146, 288, 292, 480, 65031, 65097] 86339 (.node [56, 146, 256, 292, 448, 65031, 65101] 86337 (.node [56, 146, 186, 292, 480, 65031, 65097] 86339 (.node [56, 146, 186, 292, 450, 65031, 65097] 86339 .leaf .leaf) (.node [56, 146, 190, 292, 448, 65031, 65097] 86323 .leaf .leaf)) (.node [56, 146, 256, 292, 450, 65031, 65097] 86339 (.node [56, 146, 256, 292, 448, 65031, 65113] 86323 .leaf .leaf) .leaf)) (.node [56, 146, 292, 308, 448, 65031, 65113] 86339 (.node [56, 146, 292, 294, 450, 65031, 65097] 86339 (.node [56, 146, 292, 294, 448, 65097, 65175] 86339 .leaf .leaf) .leaf) (.node [56, 146, 292, 316, 448, 65031, 65101] 86339 (.node [56, 146, 292, 316, 448, 65031, 65097] 86339 .leaf .leaf) .leaf))))) (.node [56, 146, 292, 448, 65031, 65097, 65319] 86339 (.node [56, 146, 292, 448, 484, 65031, 65101] 86339 (.node [56, 146, 292, 438, 480, 65031, 65097] 86339 (.node [56, 146, 292, 438, 448, 65031, 65101] 86339 (.node [56, 146, 292, 316, 480, 65031, 65097] 0 (.node [56, 146, 292, 316, 450, 65031, 65097] 0 .leaf .leaf) (.node [56, 146, 292, 318, 448, 65031, 65097] 86323 .leaf .leaf)) (.node [56, 146, 292, 438, 450, 65031, 65097] 86339 (.node [56, 146, 292, 438, 448, 65031, 65113] 86339 .leaf .leaf) .leaf)) (.node [56, 146, 292, 448, 464, 65031, 65113] 86323 (.node [56, 146, 292, 448, 450, 65097, 65175] 86339 (.node [56, 146, 292, 446, 448, 65031, 65097] 86323 .leaf .leaf) (.node [56, 146, 292, 448, 452, 65031, 65101] 86337 .leaf .leaf)) (.node [56, 146, 292, 448, 466, 65031, 65113] 86339 (.node [56, 146, 292, 448, 466, 65031, 65101] 86339 .leaf .leaf) .leaf))) (.node [56, 146, 292, 448, 65031, 65087, 65101] 86337 (.node [56, 146, 292, 448, 65025, 65031, 65113] 86323 (.node [56, 146, 292, 448, 504, 65031, 65101] 86339 (.node [56, 146, 292, 448, 484, 65031, 65113] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 504, 65031, 65113] 86339 .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65047, 65113] 86339 (.node [56, 146, 292, 448, 65029, 65031, 65101] 86339 .leaf .leaf) .leaf)) (.node [56, 146, 292, 448, 65031, 65097, 65175] 86339 (.node [56, 146, 292, 448, 65031, 65097] 86339 (.node [56, 146, 292, 448, 65031, 65087, 65113] 86323 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65215] 86323 (.node [56, 146, 292, 448, 65031, 65097, 65207] 86337 .leaf .leaf) .leaf)))) (.node [56, 146, 292, 448, 65031, 65113, 65119] 86339 (.node [56, 146, 292, 448, 65031, 65101, 65175] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65471] 86323 (.node [56, 146, 292, 448, 65031, 65097, 65343] 86323 (.node [56, 146, 292, 448, 65031, 65097, 65335] 86337 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65463] 86337 .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65101, 65149] 86339 (.node [56, 146, 292, 448, 65031, 65101, 65103] 86339 .leaf .leaf) .leaf)) (.node [56, 146, 292, 448, 65031, 65101, 65389] 86339 (.node [56, 146, 292, 448, 65031, 65101, 65319] 0 (.node [56, 146, 292, 448, 65031, 65101, 65247] 86339 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65101, 65485] 86339 (.node [56, 146, 292, 448, 65031, 65101, 65479] 86339 .leaf .leaf) .leaf))) (.node [56, 146, 292, 448, 65031, 65113, 65497] 86339 (.node [56, 146, 292, 448, 65031, 65113, 65319] 0 (.node [56, 146, 292, 448, 65031, 65113, 65175] 86339 (.node [56, 146, 292, 448, 65031, 65113, 65145] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65113, 65243] 86339 .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65113, 65479] 86339 (.node [56, 146, 292, 448, 65031, 65113, 65405] 86339 .leaf .leaf) .leaf)) (.node [56, 146, 292, 448, 65047, 65097, 65319] 86339 (.node [56, 146, 292, 448, 65031, 65497] 86339 (.node [56, 146, 292, 448, 65031, 65485] 86339 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65097, 65099, 65175] 86339 (.node [56, 146, 292, 448, 65063, 65097, 65175] 86339 .leaf .leaf) .leaf)))))) (.node [56, 146, 448, 65097, 65175, 65319, 65389] 86339 (.node [56, 146, 292, 480, 65031, 65097, 65103] 86339 (.node [56, 146, 292, 450, 65031, 65097, 65175] 0 (.node [56, 146, 292, 450, 486, 65031, 65097] 86339 (.node [56, 146, 292, 448, 65101, 65319] 0 (.node [56, 146, 292, 448, 65097, 65175, 65511] 86339 (.node [56, 146, 292, 448, 65097, 65175, 65391] 86323 .leaf .leaf) (.node [56, 146, 292, 448, 65097, 65247, 65319] 86339 .leaf .leaf)) (.node [56, 146, 292, 450, 466, 65031, 65097] 86339 (.node [56, 146, 292, 448, 65175, 65319, 65481] 86339 .leaf .leaf) .leaf)) (.node [56, 146, 292, 450, 65031, 65097, 65099] 86339 (.node [56, 146, 292, 450, 65025, 65031, 65097] 86339 (.node [56, 146, 292, 450, 506, 65031, 65097] 86339 .leaf .leaf) (.node [56, 146, 292, 450, 65031, 65087, 65097] 86339 .leaf .leaf)) (.node [56, 146, 292, 450, 65031, 65097, 65145] 86339 (.node [56, 146, 292, 450, 65031, 65097, 65103] 86339 .leaf .leaf) .leaf))) (.node [56, 146, 292, 480, 484, 65031, 65097] 86339 (.node [56, 146, 292, 450, 65031, 65097, 65479] 86339 (.node [56, 146, 292, 450, 65031, 65097, 65319] 86339 (.node [56, 146, 292, 450, 65031, 65097, 65243] 86339 .leaf .leaf) (.node [56, 146, 292, 450, 65031, 65097, 65389] 86339 .leaf .leaf)) (.node [56, 146, 292, 450, 65097, 65175] 0 (.node [56, 146, 292, 450, 65031, 65097, 65483] 86339 .leaf .leaf) .leaf)) (.node [56, 146, 292, 480, 65025, 65031, 65097] 86339 (.node [56, 146, 292, 480, 504, 65031, 65097] 86339 (.node [56, 146, 292, 480, 498, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [56, 146, 292, 480, 65031, 65087, 65097] 86339 (.node [56, 146, 292, 480, 65031, 65063, 65097] 86339 .leaf .leaf) .leaf)))) (.node [56, 146, 316, 448, 65031, 65319, 65481] 86339 (.node [56, 146, 292, 480, 65031, 65097, 65511] 86339 (.node [56, 146, 292, 480, 65031, 65097, 65243] 86339 (.node [56, 146, 292, 480, 65031, 65097, 65145] 86339 (.node [56, 146, 292, 480, 65031, 65097, 65129] 86339 .leaf .leaf) (.node [56, 146, 292, 480, 65031, 65097, 65175] 0 .leaf .leaf)) (.node [56, 146, 292, 480, 65031, 65097, 65389] 86339 (.node [56, 146, 292, 480, 65031, 65097, 65319] 86339 .leaf .leaf) .leaf)) (.node [56, 146, 316, 448, 480, 65031, 65097] 86339 (.node [56, 146, 294, 316, 448, 65031, 65097] 86339 (.node [56, 146, 292, 480, 65031, 65097, 65513] 86339 .leaf .leaf) (.node [56, 146, 308, 448, 65031, 65097, 65319] 86339 .leaf .leaf)) (.node [56, 146, 316, 448, 65031, 65097, 65511] 86339 (.node [56, 146, 316, 448, 65031, 65063, 65097] 86339 .leaf .leaf) .leaf))) (.node [56, 146, 448, 484, 65097, 65175, 65319] 86339 (.node [56, 146, 448, 452, 65031, 65097, 65319] 86337 (.node [56, 146, 316, 448, 65097, 65175, 65319] 0 (.node [56, 146, 316, 448, 65097, 65103, 65319] 86339 .leaf .leaf) (.node [56, 146, 316, 480, 65031, 65097] 0 .leaf .leaf)) (.node [56, 146, 448, 484, 65031, 65113] 86339 (.node [56, 146, 448, 484, 65031, 65101] 86339 .leaf .leaf) .leaf)) (.node [56, 146, 448, 65031, 65097, 65319, 65405] 86339 (.node [56, 146, 448, 65031, 65097, 65101, 65319] 86339 (.node [56, 146, 448, 508, 65031, 65097, 65319] 86339 .leaf .leaf) .leaf) (.node [56, 146, 448, 65097, 65101, 65319] 86339 (.node [56, 146, 448, 65031, 65101, 65319] 0 .leaf .leaf) .leaf))))) (.node [56, 316, 448, 466, 65031, 65097, 65319] 86339 (.node [56, 186, 292, 448, 65097, 65175, 65319] 0 (.node [56, 186, 292, 448, 65031, 65047, 65097] 86339 (.node [56, 150, 186, 292, 448, 65031, 65097] 86339 (.node [56, 146, 480, 484, 65031, 65097] 86339 (.node [56, 146, 448, 65101, 65319] 0 .leaf .leaf) (.node [56, 146, 480, 65031, 65097, 65389] 86339 .leaf .leaf)) (.node [56, 186, 292, 448, 464, 65031, 65097] 86323 (.node [56, 178, 292, 448, 65031, 65097, 65175] 86339 .leaf .leaf) .leaf)) (.node [56, 186, 292, 448, 65031, 65113] 0 (.node [56, 186, 292, 448, 65031, 65097, 65247] 86339 (.node [56, 186, 292, 448, 65031, 65097, 65113] 86339 .leaf .leaf) (.node [56, 186, 292, 448, 65031, 65097, 65495] 86339 .leaf .leaf)) (.node [56, 186, 292, 448, 65097, 65103, 65175] 86339 (.node [56, 186, 292, 448, 65031, 65175, 65481] 86339 .leaf .leaf) .leaf))) (.node [56, 292, 448, 466, 65097, 65175, 65319] 86339 (.node [56, 292, 448, 450, 65097, 65175] 86339 (.node [56, 186, 448, 484, 65031, 65097, 65175] 86339 (.node [56, 186, 292, 448, 65097, 65175, 65479] 86339 .leaf .leaf) (.node [56, 292, 448, 450, 65031, 65097, 65175] 86339 .leaf .leaf)) (.node [56, 292, 448, 466, 65031, 65113] 86339 (.node [56, 292, 448, 466, 65031, 65101] 86339 .leaf .leaf) .leaf)) (.node [56, 292, 450, 65031, 65097, 65175] 0 (.node [56, 292, 450, 466, 65031, 65097] 86339 (.node [56, 292, 448, 506, 65031, 65097, 65175] 86339 .leaf .leaf) .leaf) (.node [56, 292, 450, 65097, 65175] 0 (.node [56, 292, 450, 65031, 65097, 65243] 86339 .leaf .leaf) .leaf)))) (.node [146, 292, 316, 448, 65031, 65097, 65129] 86339 (.node [146, 186, 292, 448, 65031, 65097, 65405] 86339 (.node [146, 186, 292, 308, 448, 65031, 65097] 86339 (.node [60, 146, 186, 292, 448, 65031, 65097] 86339 (.node [58, 146, 292, 316, 448, 65031, 65097] 86339 .leaf .leaf) (.node [146, 178, 292, 316, 448, 65031, 65097] 86339 .leaf .leaf)) (.node [146, 186, 292, 448, 65031, 65097, 65113] 86339 (.node [146, 186, 292, 316, 448, 65031, 65481] 86339 .leaf .leaf) .leaf)) (.node [146, 186, 316, 448, 65031, 65097, 65319] 0 (.node [146, 186, 316, 448, 484, 65031, 65097] 86339 (.node [146, 186, 292, 448, 65031, 65113] 0 .leaf .leaf) .leaf) (.node [146, 292, 316, 448, 506, 65031, 65097] 86339 (.node [146, 292, 316, 448, 480, 65031, 65097] 86339 .leaf .leaf) .leaf))) (.node [186, 292, 316, 448, 466, 65031, 65097] 86339 (.node [146, 316, 448, 504, 65031, 65097, 65319] 86339 (.node [146, 292, 316, 480, 65031, 65097] 0 (.node [146, 292, 316, 448, 65031, 65097, 65275] 86337 .leaf .leaf) (.node [146, 316, 448, 480, 65031, 65097] 86339 .leaf .leaf)) (.node [146, 316, 480, 65031, 65097] 0 (.node [146, 316, 448, 65031, 65097, 65145, 65319] 86305 .leaf .leaf) .leaf)) (.node [186, 292, 448, 65031, 65097, 65113] 86339 (.node [186, 292, 316, 448, 65031, 65097, 65243] 86339 (.node [186, 292, 316, 448, 65031, 65097, 65175] 0 .leaf .leaf) .leaf) (.node [186, 292, 448, 65031, 65113] 0 (.node [186, 292, 448, 65031, 65097, 65145, 65175] 86339 .leaf .leaf) .leaf))))))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit5 : bank5.inspect (audit minorT minorPairs 4 bank4)=true := by decide +kernel
theorem safe5 : knownSafe minorT 5 bank5 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 4 _ _ safe4 audit5
def bank6 : Cache := (.node [32, 146, 316, 448, 65031, 65097] 0 (.node [4, 56, 292, 448, 466, 65031, 65097] 86339 (.node [2, 56, 292, 448, 65031, 65097, 65243] 86339 (.node [2, 56, 146, 292, 448, 65025, 65031, 65097] 86339 (.node [2, 56, 146, 186, 292, 448, 65031, 65097] 86339 (.node [2, 32, 56, 146, 292, 448, 65031, 65097] 0 (.node [2, 16, 56, 146, 292, 448, 65031, 65097] 91443 (.node [2, 8, 56, 146, 292, 448, 65031, 65097] 86339 (.node [2, 4, 56, 146, 292, 448, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [2, 16, 56, 292, 448, 65031, 65097] 0 .leaf .leaf)) (.node [2, 56, 64, 146, 292, 448, 65031, 65097] 86339 (.node [2, 56, 58, 146, 292, 448, 65031, 65097] 86339 .leaf .leaf) (.node [2, 56, 128, 146, 292, 448, 65031, 65097] 86339 .leaf .leaf))) (.node [2, 56, 146, 292, 448, 450, 65031, 65097] 86339 (.node [2, 56, 146, 292, 316, 448, 65031, 65097] 0 (.node [2, 56, 146, 292, 294, 448, 65031, 65097] 86339 (.node [2, 56, 146, 256, 292, 448, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [2, 56, 146, 292, 438, 448, 65031, 65097] 86339 .leaf .leaf)) (.node [2, 56, 146, 292, 448, 484, 65031, 65097] 86339 (.node [2, 56, 146, 292, 448, 466, 65031, 65097] 86339 .leaf .leaf) (.node [2, 56, 146, 292, 448, 504, 65031, 65097] 86339 .leaf .leaf)))) (.node [2, 56, 146, 292, 448, 65031, 65097, 65389] 86339 (.node [2, 56, 146, 292, 448, 65031, 65097, 65145] 86339 (.node [2, 56, 146, 292, 448, 65031, 65097, 65099] 86339 (.node [2, 56, 146, 292, 448, 65031, 65097] 86339 (.node [2, 56, 146, 292, 448, 65031, 65087, 65097] 86339 .leaf .leaf) .leaf) (.node [2, 56, 146, 292, 448, 65031, 65097, 65103] 86339 .leaf .leaf)) (.node [2, 56, 146, 292, 448, 65031, 65097, 65243] 86339 (.node [2, 56, 146, 292, 448, 65031, 65097, 65175] 0 .leaf .leaf) (.node [2, 56, 146, 292, 448, 65031, 65097, 65319] 86339 .leaf .leaf))) (.node [2, 56, 146, 292, 450, 65031, 65097] 0 (.node [2, 56, 146, 292, 448, 65031, 65481] 86339 (.node [2, 56, 146, 292, 448, 65031, 65097, 65481] 86339 (.node [2, 56, 146, 292, 448, 65031, 65097, 65479] 86339 .leaf .leaf) .leaf) (.node [2, 56, 146, 292, 448, 65097, 65175] 0 .leaf .leaf)) (.node [2, 56, 292, 448, 466, 65031, 65097] 86339 (.node [2, 56, 146, 448, 484, 65031, 65097] 86339 .leaf .leaf) (.node [2, 56, 292, 448, 65031, 65097, 65175] 0 .leaf .leaf))))) (.node [4, 56, 146, 292, 448, 65025, 65031, 65097] 86339 (.node [4, 56, 146, 150, 292, 448, 65031, 65097] 86339 (.node [4, 32, 56, 146, 448, 65031, 65097] 0 (.node [4, 16, 56, 146, 292, 448, 65031, 65097] 0 (.node [4, 8, 56, 146, 292, 448, 65031, 65097] 86337 (.node [2, 56, 292, 448, 65097, 65175] 0 .leaf .leaf) .leaf) (.node [4, 32, 56, 146, 292, 448, 65031, 65097] 90433 .leaf .leaf)) (.node [4, 56, 64, 146, 292, 448, 65031, 65097] 86337 (.node [4, 56, 60, 146, 292, 448, 65031, 65097] 86339 .leaf .leaf) (.node [4, 56, 128, 146, 292, 448, 65031, 65097] 86337 .leaf .leaf))) (.node [4, 56, 146, 292, 448, 452, 65031, 65097] 86337 (.node [4, 56, 146, 292, 316, 448, 65031, 65097] 86339 (.node [4, 56, 146, 256, 292, 448, 65031, 65097] 86337 (.node [4, 56, 146, 186, 292, 448, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [4, 56, 146, 292, 438, 448, 65031, 65097] 86339 .leaf .leaf)) (.node [4, 56, 146, 292, 448, 484, 65031, 65097] 86339 (.node [4, 56, 146, 292, 448, 466, 65031, 65097] 86339 .leaf .leaf) (.node [4, 56, 146, 292, 448, 504, 65031, 65097] 86339 .leaf .leaf)))) (.node [4, 56, 146, 292, 448, 65031, 65097, 65389] 86339 (.node [4, 56, 146, 292, 448, 65031, 65097, 65145] 86339 (.node [4, 56, 146, 292, 448, 65031, 65097, 65101] 86339 (.node [4, 56, 146, 292, 448, 65031, 65097] 86339 (.node [4, 56, 146, 292, 448, 65031, 65087, 65097] 86337 .leaf .leaf) .leaf) (.node [4, 56, 146, 292, 448, 65031, 65097, 65103] 86339 .leaf .leaf)) (.node [4, 56, 146, 292, 448, 65031, 65097, 65243] 86339 (.node [4, 56, 146, 292, 448, 65031, 65097, 65175] 86339 .leaf .leaf) (.node [4, 56, 146, 292, 448, 65031, 65097, 65319] 0 .leaf .leaf))) (.node [4, 56, 146, 292, 448, 65097, 65319] 0 (.node [4, 56, 146, 292, 448, 65031, 65101] 0 (.node [4, 56, 146, 292, 448, 65031, 65097, 65481] 86339 (.node [4, 56, 146, 292, 448, 65031, 65097, 65479] 86339 .leaf .leaf) .leaf) (.node [4, 56, 146, 292, 448, 65031, 65481] 86339 .leaf .leaf)) (.node [4, 56, 146, 448, 65031, 65097, 65319] 0 (.node [4, 56, 146, 448, 484, 65031, 65097] 86339 .leaf .leaf) (.node [4, 56, 146, 448, 65097, 65319] 0 .leaf .leaf)))))) (.node [16, 56, 186, 292, 448, 65031, 65097] 0 (.node [16, 56, 146, 292, 448, 484, 65031, 65097] 86339 (.node [16, 56, 64, 146, 292, 448, 65031, 65097] 86323 (.node [8, 56, 146, 292, 448, 65031, 65097] 86339 (.node [8, 56, 146, 186, 292, 448, 65031, 65097] 86339 (.node [8, 32, 56, 146, 292, 448, 65031, 65097] 86339 (.node [8, 16, 56, 146, 292, 448, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [8, 56, 146, 292, 316, 448, 65031, 65097] 86339 .leaf .leaf)) (.node [8, 56, 146, 292, 448, 65031, 65097, 65319] 86339 (.node [8, 56, 146, 292, 448, 65031, 65097, 65175] 86339 .leaf .leaf) (.node [16, 32, 56, 146, 292, 448, 65031, 65097] 0 .leaf .leaf))) (.node [16, 56, 146, 292, 316, 448, 65031, 65097] 86339 (.node [16, 56, 146, 256, 292, 448, 65031, 65097] 86323 (.node [16, 56, 146, 186, 292, 448, 65031, 65097] 0 (.node [16, 56, 128, 146, 292, 448, 65031, 65097] 86323 .leaf .leaf) .leaf) (.node [16, 56, 146, 292, 308, 448, 65031, 65097] 86339 .leaf .leaf)) (.node [16, 56, 146, 292, 448, 464, 65031, 65097] 86323 (.node [16, 56, 146, 292, 438, 448, 65031, 65097] 86339 .leaf .leaf) (.node [16, 56, 146, 292, 448, 466, 65031, 65097] 86339 .leaf .leaf)))) (.node [16, 56, 146, 292, 448, 65031, 65097, 65175] 86339 (.node [16, 56, 146, 292, 448, 65031, 65097] 86339 (.node [16, 56, 146, 292, 448, 65031, 65047, 65097] 86339 (.node [16, 56, 146, 292, 448, 65025, 65031, 65097] 86323 (.node [16, 56, 146, 292, 448, 504, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [16, 56, 146, 292, 448, 65031, 65087, 65097] 86323 .leaf .leaf)) (.node [16, 56, 146, 292, 448, 65031, 65097, 65113] 86339 (.node [16, 56, 146, 292, 448, 65031, 65097, 65103] 86339 .leaf .leaf) (.node [16, 56, 146, 292, 448, 65031, 65097, 65145] 86339 .leaf .leaf))) (.node [16, 56, 146, 292, 448, 65031, 65097, 65481] 86339 (.node [16, 56, 146, 292, 448, 65031, 65097, 65389] 86339 (.node [16, 56, 146, 292, 448, 65031, 65097, 65319] 0 (.node [16, 56, 146, 292, 448, 65031, 65097, 65243] 86339 .leaf .leaf) .leaf) (.node [16, 56, 146, 292, 448, 65031, 65097, 65479] 86339 .leaf .leaf)) (.node [16, 56, 146, 292, 448, 65031, 65481] 86339 (.node [16, 56, 146, 292, 448, 65031, 65113] 0 .leaf .leaf) (.node [16, 56, 146, 448, 484, 65031, 65097] 86339 .leaf .leaf))))) (.node [32, 56, 146, 292, 448, 65031, 65097] 86339 (.node [32, 56, 146, 292, 316, 448, 65031, 65097] 0 (.node [32, 56, 128, 146, 292, 448, 65031, 65097] 86339 (.node [16, 186, 292, 448, 65031, 65097] 0 (.node [16, 146, 186, 292, 448, 65031, 65097] 0 (.node [16, 56, 292, 448, 466, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [32, 56, 64, 146, 292, 448, 65031, 65097] 86339 .leaf .leaf)) (.node [32, 56, 146, 186, 292, 448, 65031, 65097] 86339 (.node [32, 56, 146, 178, 292, 448, 65031, 65097] 86339 .leaf .leaf) (.node [32, 56, 146, 256, 292, 448, 65031, 65097] 86339 .leaf .leaf))) (.node [32, 56, 146, 292, 448, 504, 65031, 65097] 86339 (.node [32, 56, 146, 292, 448, 480, 65031, 65097] 86339 (.node [32, 56, 146, 292, 448, 466, 65031, 65097] 86339 (.node [32, 56, 146, 292, 438, 448, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [32, 56, 146, 292, 448, 484, 65031, 65097] 86339 .leaf .leaf)) (.node [32, 56, 146, 292, 448, 65031, 65063, 65097] 86339 (.node [32, 56, 146, 292, 448, 65025, 65031, 65097] 86339 .leaf .leaf) (.node [32, 56, 146, 292, 448, 65031, 65087, 65097] 86339 .leaf .leaf)))) (.node [32, 56, 146, 292, 448, 65031, 65097, 65481] 86339 (.node [32, 56, 146, 292, 448, 65031, 65097, 65243] 86339 (.node [32, 56, 146, 292, 448, 65031, 65097, 65145] 86339 (.node [32, 56, 146, 292, 448, 65031, 65097, 65129] 86339 (.node [32, 56, 146, 292, 448, 65031, 65097, 65103] 86339 .leaf .leaf) .leaf) (.node [32, 56, 146, 292, 448, 65031, 65097, 65175] 0 .leaf .leaf)) (.node [32, 56, 146, 292, 448, 65031, 65097, 65389] 86339 (.node [32, 56, 146, 292, 448, 65031, 65097, 65319] 86339 .leaf .leaf) (.node [32, 56, 146, 292, 448, 65031, 65097, 65479] 86339 .leaf .leaf))) (.node [32, 56, 146, 448, 484, 65031, 65097] 86339 (.node [32, 56, 146, 292, 480, 65031, 65097] 0 (.node [32, 56, 146, 292, 448, 65031, 65481] 86339 .leaf .leaf) (.node [32, 56, 146, 316, 448, 65031, 65097] 0 .leaf .leaf)) (.node [32, 56, 292, 448, 466, 65031, 65097] 86339 (.node [32, 56, 146, 448, 65031, 65097, 65389] 86339 .leaf .leaf) (.node [32, 146, 292, 316, 448, 65031, 65097] 0 .leaf .leaf))))))) (.node [56, 146, 292, 448, 484, 65031, 65097, 65319] 86339 (.node [56, 146, 256, 292, 316, 448, 65031, 65097] 86339 (.node [56, 146, 186, 292, 448, 466, 65031, 65097] 86339 (.node [56, 128, 146, 292, 448, 65031, 65097] 86339 (.node [56, 64, 146, 292, 448, 65031, 65097, 65175] 86339 (.node [56, 64, 146, 186, 292, 448, 65031, 65097] 86339 (.node [56, 60, 146, 292, 448, 65031, 65097] 86339 (.node [56, 58, 146, 292, 448, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [56, 64, 146, 292, 316, 448, 65031, 65097] 86339 .leaf .leaf)) (.node [56, 128, 146, 186, 292, 448, 65031, 65097] 86339 (.node [56, 64, 146, 292, 448, 65031, 65097, 65319] 86339 .leaf .leaf) (.node [56, 128, 146, 292, 316, 448, 65031, 65097] 86339 .leaf .leaf))) (.node [56, 146, 186, 256, 292, 448, 65031, 65097] 86339 (.node [56, 146, 150, 292, 448, 65031, 65097] 86339 (.node [56, 128, 146, 292, 448, 65031, 65097, 65319] 86339 (.node [56, 128, 146, 292, 448, 65031, 65097, 65175] 86339 .leaf .leaf) .leaf) (.node [56, 146, 178, 292, 448, 65031, 65097] 86339 .leaf .leaf)) (.node [56, 146, 186, 292, 438, 448, 65031, 65097] 86339 (.node [56, 146, 186, 292, 316, 448, 65031, 65097] 0 .leaf .leaf) (.node [56, 146, 186, 292, 446, 448, 65031, 65097] 86339 .leaf .leaf)))) (.node [56, 146, 186, 292, 448, 65031, 65097, 65215] 86339 (.node [56, 146, 186, 292, 448, 65031, 65087, 65097] 86339 (.node [56, 146, 186, 292, 448, 506, 65031, 65097] 86339 (.node [56, 146, 186, 292, 448, 504, 65031, 65097] 86339 (.node [56, 146, 186, 292, 448, 484, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [56, 146, 186, 292, 448, 65025, 65031, 65097] 86339 .leaf .leaf)) (.node [56, 146, 186, 292, 448, 65031, 65097, 65145] 86339 (.node [56, 146, 186, 292, 448, 65031, 65097, 65103] 86339 .leaf .leaf) (.node [56, 146, 186, 292, 448, 65031, 65097, 65175] 0 .leaf .leaf))) (.node [56, 146, 186, 292, 448, 65031, 65097, 65479] 86339 (.node [56, 146, 186, 292, 448, 65031, 65097, 65319] 0 (.node [56, 146, 186, 292, 448, 65031, 65097, 65275] 86339 (.node [56, 146, 186, 292, 448, 65031, 65097, 65243] 86339 .leaf .leaf) .leaf) (.node [56, 146, 186, 292, 448, 65031, 65097, 65389] 86339 .leaf .leaf)) (.node [56, 146, 186, 292, 448, 65031, 65481] 86339 (.node [56, 146, 186, 292, 448, 65031, 65097, 65481] 86339 .leaf .leaf) (.node [56, 146, 186, 448, 484, 65031, 65097] 86339 .leaf .leaf))))) (.node [56, 146, 292, 316, 448, 65031, 65097, 65319] 0 (.node [56, 146, 292, 316, 448, 484, 65031, 65097] 86339 (.node [56, 146, 292, 308, 448, 65031, 65097] 86339 (.node [56, 146, 256, 292, 448, 65031, 65097, 65319] 86339 (.node [56, 146, 256, 292, 448, 65031, 65097, 65175] 86339 (.node [56, 146, 256, 292, 448, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [56, 146, 292, 294, 448, 65031, 65097] 86339 .leaf .leaf)) (.node [56, 146, 292, 316, 446, 448, 65031, 65097] 86339 (.node [56, 146, 292, 316, 438, 448, 65031, 65097] 86339 .leaf .leaf) (.node [56, 146, 292, 316, 448, 466, 65031, 65097] 86339 .leaf .leaf))) (.node [56, 146, 292, 316, 448, 65031, 65097, 65103] 86339 (.node [56, 146, 292, 316, 448, 65025, 65031, 65097] 86339 (.node [56, 146, 292, 316, 448, 508, 65031, 65097] 86339 (.node [56, 146, 292, 316, 448, 504, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [56, 146, 292, 316, 448, 65031, 65087, 65097] 86339 .leaf .leaf)) (.node [56, 146, 292, 316, 448, 65031, 65097, 65175] 0 (.node [56, 146, 292, 316, 448, 65031, 65097, 65145] 86339 .leaf .leaf) (.node [56, 146, 292, 316, 448, 65031, 65097, 65243] 86339 .leaf .leaf)))) (.node [56, 146, 292, 446, 448, 65031, 65097] 86339 (.node [56, 146, 292, 316, 448, 65031, 65097, 65481] 86339 (.node [56, 146, 292, 316, 448, 65031, 65097, 65405] 86339 (.node [56, 146, 292, 316, 448, 65031, 65097, 65389] 86339 (.node [56, 146, 292, 316, 448, 65031, 65097, 65343] 86339 .leaf .leaf) .leaf) (.node [56, 146, 292, 316, 448, 65031, 65097, 65479] 86339 .leaf .leaf)) (.node [56, 146, 292, 438, 448, 65031, 65097, 65175] 86339 (.node [56, 146, 292, 316, 448, 65031, 65481] 86339 .leaf .leaf) (.node [56, 146, 292, 438, 448, 65031, 65097, 65319] 86339 .leaf .leaf))) (.node [56, 146, 292, 448, 466, 65031, 65097, 65175] 86339 (.node [56, 146, 292, 448, 452, 65031, 65097] 86339 (.node [56, 146, 292, 448, 450, 65031, 65097] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 464, 65031, 65097] 86339 .leaf .leaf)) (.node [56, 146, 292, 448, 480, 65031, 65097] 86339 (.node [56, 146, 292, 448, 466, 65031, 65097, 65319] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 484, 65031, 65097, 65175] 86339 .leaf .leaf)))))) (.node [56, 146, 292, 448, 65031, 65097, 65319, 65463] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65145, 65175] 86339 (.node [56, 146, 292, 448, 65031, 65063, 65097] 86339 (.node [56, 146, 292, 448, 65025, 65031, 65097] 86339 (.node [56, 146, 292, 448, 506, 65031, 65097] 86339 (.node [56, 146, 292, 448, 504, 65031, 65097, 65319] 86339 (.node [56, 146, 292, 448, 504, 65031, 65097, 65175] 86339 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 508, 65031, 65097] 86339 .leaf .leaf)) (.node [56, 146, 292, 448, 65025, 65031, 65097, 65319] 86339 (.node [56, 146, 292, 448, 65025, 65031, 65097, 65175] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65047, 65097] 86339 .leaf .leaf))) (.node [56, 146, 292, 448, 65031, 65097, 65103, 65175] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65099] 86339 (.node [56, 146, 292, 448, 65031, 65087, 65097, 65319] 86339 (.node [56, 146, 292, 448, 65031, 65087, 65097, 65175] 86339 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65101] 86339 .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65097, 65113] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65103, 65319] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65129] 86339 .leaf .leaf)))) (.node [56, 146, 292, 448, 65031, 65097, 65175, 65481] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65175, 65319] 0 (.node [56, 146, 292, 448, 65031, 65097, 65175, 65243] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65175, 65215] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65145, 65319] 86339 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65175, 65247] 86339 .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65097, 65175, 65463] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65175, 65389] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65175, 65479] 86339 .leaf .leaf))) (.node [56, 146, 292, 448, 65031, 65097, 65275] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65243, 65319] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65215] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65175, 65495] 86339 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65247] 86339 .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65097, 65319, 65389] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65319, 65343] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65319, 65391] 86339 .leaf .leaf))))) (.node [56, 146, 292, 450, 65031, 65097] 0 (.node [56, 146, 292, 448, 65031, 65097, 65511] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65391] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65319, 65511] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65319, 65481] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65319, 65479] 86339 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65343] 86339 .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65097, 65463] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65405] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65495] 86339 .leaf .leaf))) (.node [56, 146, 292, 448, 65097, 65103, 65175] 86339 (.node [56, 146, 292, 448, 65031, 65175, 65481] 86339 (.node [56, 146, 292, 448, 65031, 65113] 0 (.node [56, 146, 292, 448, 65031, 65101] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65319, 65481] 86339 .leaf .leaf)) (.node [56, 146, 292, 448, 65097, 65175, 65319] 0 (.node [56, 146, 292, 448, 65097, 65103, 65319] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 65097, 65175, 65479] 86339 .leaf .leaf)))) (.node [56, 186, 292, 448, 65031, 65097, 65243] 86339 (.node [56, 146, 448, 484, 65031, 65097, 65319] 86339 (.node [56, 146, 316, 448, 65031, 65097, 65319] 0 (.node [56, 146, 316, 448, 484, 65031, 65097] 86339 (.node [56, 146, 292, 480, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [56, 146, 448, 484, 65031, 65097, 65175] 86339 .leaf .leaf)) (.node [56, 186, 292, 448, 466, 65031, 65097] 86339 (.node [56, 146, 448, 65031, 65097, 65319, 65389] 86339 .leaf .leaf) (.node [56, 186, 292, 448, 65031, 65097, 65175] 0 .leaf .leaf))) (.node [146, 186, 292, 316, 448, 65031, 65097] 0 (.node [56, 292, 448, 466, 65031, 65097, 65175] 86339 (.node [56, 292, 316, 448, 466, 65031, 65097] 86339 .leaf .leaf) (.node [56, 292, 448, 466, 65031, 65097, 65319] 86339 .leaf .leaf)) (.node [146, 292, 316, 448, 504, 65031, 65097] 86339 (.node [146, 186, 292, 448, 65031, 65097, 65145] 86339 .leaf .leaf) (.node [146, 292, 316, 448, 65031, 65097, 65145] 86339 .leaf .leaf))))))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit6 : bank6.inspect (audit minorT minorPairs 5 bank5)=true := by decide +kernel
theorem safe6 : knownSafe minorT 6 bank6 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 5 _ _ safe5 audit6
def bank7 : Cache := (.node [56, 146, 292, 448, 504, 65031, 65097] 86339 (.node [56, 128, 146, 292, 448, 65031, 65097] 86339 (.node [16, 56, 146, 292, 448, 65031, 65097] 0 (.node [4, 56, 146, 292, 448, 65031, 65097] 0 (.node [2, 56, 146, 292, 448, 65031, 65097] 0 .leaf .leaf) (.node [8, 56, 146, 292, 448, 65031, 65097] 86339 .leaf .leaf)) (.node [56, 64, 146, 292, 448, 65031, 65097] 86339 (.node [32, 56, 146, 292, 448, 65031, 65097] 0 .leaf .leaf) .leaf)) (.node [56, 146, 292, 438, 448, 65031, 65097] 86339 (.node [56, 146, 256, 292, 448, 65031, 65097] 86339 (.node [56, 146, 186, 292, 448, 65031, 65097] 0 .leaf .leaf) (.node [56, 146, 292, 316, 448, 65031, 65097] 0 .leaf .leaf)) (.node [56, 146, 292, 448, 484, 65031, 65097] 86339 (.node [56, 146, 292, 448, 466, 65031, 65097] 86339 .leaf .leaf) .leaf))) (.node [56, 146, 292, 448, 65031, 65097, 65319] 0 (.node [56, 146, 292, 448, 65031, 65097, 65145] 86339 (.node [56, 146, 292, 448, 65031, 65087, 65097] 86339 (.node [56, 146, 292, 448, 65025, 65031, 65097] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65103] 86339 .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65097, 65243] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65175] 0 .leaf .leaf) .leaf)) (.node [56, 146, 292, 448, 65031, 65481] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65479] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65389] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65481] 86339 .leaf .leaf)) (.node [56, 292, 448, 466, 65031, 65097] 86339 (.node [56, 146, 448, 484, 65031, 65097] 86339 .leaf .leaf) .leaf))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit7 : bank7.inspect (audit minorT minorPairs 6 bank6)=true := by decide +kernel
theorem safe7 : knownSafe minorT 7 bank7 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 6 _ _ safe6 audit7
def bank8 : Cache := (.node [56, 146, 292, 448, 65031, 65097] 0 .leaf .leaf)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit8 : bank8.inspect (audit minorT minorPairs 7 bank7)=true := by decide +kernel
theorem safe8 : knownSafe minorT 8 bank8 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 7 _ _ safe7 audit8
theorem lower : ¬ build basicOps minorT.toFinset 8 minorRaw.toFinset := by
  intro h
  obtain ⟨S,sub,hrun⟩ := compress h
  let ws := minorRaw.filter (fun w => decide (w ∈ S))
  have he : ws.toFinset=S := by
    ext v; simp only [ws,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => h.2, fun hv => ⟨List.mem_toFinset.mp (sub hv),hv⟩⟩
  have hnd : ws.Nodup := (by decide : minorRaw.Nodup).filter _
  have hr : live basicOps minorT.toFinset 8 ws.toFinset := he.symm ▸ hrun
  have go := candidate_live minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 8 bank8 safe8 hnd hr
  have yes : minorRaw.sublists.any (candidate minorT minorPairs 8 bank8)=true :=
    List.any_eq_true.mpr ⟨ws,List.mem_sublists.mpr List.filter_sublist,go⟩
  have no : minorRaw.sublists.any (candidate minorT minorPairs 8 bank8)=false := by decide +kernel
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
  Wide.chartCheck targets Minor0.minorT Minor0.minorRaw 10 9 9 49184909649 ws)=true := by decide +kernel
theorem no_ten (C : Circuit) (j : Nat) (hm : Monotone2 C) (hs : C.size ≤ 10)
    (hf : PEqualNP.Represents.Represents A C)
    (hc : PEqualNP.Represents.Represents (fun u v => !(A u v)) {C with output:=j}) : False := by
  obtain ⟨S,sub,liveC⟩ := joint_live C j hm hf hc
  let ws := inputs.filter (fun w => decide (w∈S))
  have he : ws.toFinset=S := by
    ext v; simp only [ws,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => h.2, fun hv => ⟨List.mem_toFinset.mp (sub hv),hv⟩⟩
  have alive : live basicOps targets.toFinset 10 ws.toFinset := by
    rw [he]; simpa [targets,goals] using lift_live_budget liveC hs
  have sep := cover_live valid_flags alive
  have checked := List.all_eq_true.mp under10 ws (List.mem_sublists.mpr List.filter_sublist)
  have branch : Wide.chartCheck targets Minor0.minorT Minor0.minorRaw 10 9 9 49184909649 ws=true := by
    simpa [sep] using checked
  exact Wide.chartCheck_sound _ _ _ _ _ _ _ _ Minor0.lower (nonconstantList _ (by decide +kernel)) branch alive
end PEqualNP.Outside.L_clb_161
