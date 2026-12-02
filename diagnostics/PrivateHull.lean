import PEqualNP.Defs
namespace PEqualNP.Outside.L_pcx_134.PrivateHull
open PEqualNP.ProofComplexity
variable {V:Type} [DecidableEq V]
abbrev Form (V : Type) := Finset V
def bit (a : V → Bool) (f : Form V) : Bool := decide (Odd (f.filter (fun v => a v=true)).card)
theorem equation (a : V → Bool) (f : Form V) (v : Bool) : LinEqSat a (f,v) ↔ bit a f = v := by
  cases v <;> simp [LinEqSat,bit]

def toggle (a b : V → Bool) : V→Bool := fun i => a i ^^ b i
theorem insert_bit {i : V} {s : Finset V} (hi : i ∉ s) (a : V→Bool) :
    bit a (insert i s) = (a i ^^ bit a s) := by
  unfold bit
  rw [Finset.filter_insert]
  cases h : a i with
  | false => simp [h]
  | true =>
    have hn : i ∉ s.filter (fun v => a v=true) := fun hm => hi (Finset.mem_filter.mp hm).1
    rw [if_pos rfl,Finset.card_insert_of_notMem hn]
    simp only [Nat.odd_add_one,decide_not,Bool.true_xor]
theorem toggle_bit (a b : V→Bool) (s : Finset V) :
    bit (toggle a b) s = (bit a s ^^ bit b s) := by
  induction s using Finset.induction_on with
  | empty => simp [bit]
  | @insert i s hi ih =>
    rw [insert_bit hi,insert_bit hi,insert_bit hi,ih]
    simp only [toggle]
    cases a i <;> cases b i <;> cases bit a s <;> cases bit b s <;> rfl
abbrev Cell := Fin 5 × Fin 2
abbrev Key := Fin 40
def leftTab : Array (Fin 5) := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3]
def left (k:Key) : Fin 5 := leftTab[k.val]!
def rightTab : Array (Fin 5) := #[1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4]
def right (k:Key) : Fin 5 := rightTab[k.val]!
def holeTab : Array (Fin 4) := #[0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3]
def hole (k:Key) : Fin 4 := holeTab[k.val]!
def pts : Array (Array Nat) := #[#[432, 480, 624, 720, 864, 912],
#[181, 229, 565, 709, 805, 901],
#[122, 218, 314, 458, 794, 842],
#[111, 159, 303, 399, 543, 591],
#[396, 456, 588, 708, 840, 900],
#[157, 217, 541, 721, 793, 913],
#[110, 230, 302, 482, 806, 866],
#[123, 183, 315, 435, 567, 627],
#[300, 312, 540, 564, 792, 804],
#[109, 121, 589, 625, 841, 865],
#[158, 182, 398, 434, 902, 914],
#[219, 231, 459, 483, 711, 723],
#[108, 120, 156, 180, 216, 228],
#[301, 313, 397, 433, 457, 481],
#[542, 566, 590, 626, 710, 722],
#[795, 807, 843, 867, 903, 915],
#[387, 450, 579, 705, 834, 897],
#[151, 214, 535, 724, 790, 916],
#[107, 233, 299, 488, 809, 872],
#[126, 189, 318, 444, 573, 636],
#[291, 306, 531, 561, 786, 801],
#[103, 118, 583, 628, 838, 868],
#[155, 185, 395, 440, 905, 920],
#[222, 237, 462, 492, 717, 732],
#[99, 114, 147, 177, 210, 225],
#[295, 310, 391, 436, 454, 484],
#[539, 569, 587, 632, 713, 728],
#[798, 813, 846, 876, 909, 924],
#[267, 270, 519, 525, 774, 777],
#[91, 94, 595, 604, 850, 856],
#[167, 173, 419, 428, 929, 932],
#[246, 249, 498, 504, 753, 756],
#[75, 78, 135, 141, 198, 201],
#[283, 286, 403, 412, 466, 472],
#[551, 557, 611, 620, 737, 740],
#[822, 825, 882, 888, 945, 948],
#[27, 30, 39, 45, 54, 57],
#[331, 334, 355, 364, 370, 376],
#[647, 653, 659, 668, 689, 692],
#[966, 969, 978, 984, 993, 996]]

def board (m:Nat) (x:Cell) := m.testBit (2*x.1.val+x.2.val)
def sample (k:Key) (i:Fin 6) := board ((pts[k.val]!)[i.val]!)
def excludes (k:Key) (p:Fin 5) : Prop := p≠left k ∧ p≠right k
instance (k:Key) (p:Fin 5) : Decidable (excludes k p) := by unfold excludes; infer_instance
def unit (i:Cell) (x:Cell) := decide (x=i)
def colour (h:Fin 4) (x:Cell) := h.val.testBit x.2.val
def axis (b:Fin 2) (x:Cell) := decide (x.2=b)
theorem private_boards : ∀ k:Key,∀ s:Fin 6,∀ j:Key,
    ((∀ b:Fin 2,sample k s (left j,b)=(hole j).val.testBit b.val ∧
                   sample k s (right j,b)=(hole j).val.testBit b.val) ↔ j=k) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem swap_data : ∀ k:Key,∀ p r:Fin 5,∀ b:Fin 2, excludes k p → excludes k r → p≠r →
    ∃ i j:Fin 6,∀ x:Cell,toggle (sample k i) (sample k j) x=toggle (unit (p,b)) (unit (r,b)) x := by decide +kernel
theorem colour_data : ∀ k:Key,∃ i j l:Fin 6,∀ x:Cell,
    toggle (sample k i) (toggle (sample k j) (sample k l)) x=colour (hole k) x := by decide +kernel
theorem intersection : ∀ k j:Key, ∃ p:Fin 5,excludes k p ∧ excludes j p := by decide +kernel
theorem axis_data : ∀ a b c:Fin 4,a≠b→a≠c→b≠c→∀ s:Fin 2,
    ∃ h∈([a,b,c]:List (Fin 4)), ∃ h'∈([a,b,c]:List (Fin 4)),
      ∀x:Cell,toggle (colour h) (colour h') x=axis s x := by decide +kernel

theorem unit_bit (x:Cell) (f:Form Cell) : bit (unit x) f=decide (x∈f) := by
  by_cases hx:x∈f
  · have eq : f.filter (fun t=>unit x t=true)={x} := by ext t; by_cases h:t=x <;> simp_all [unit]
    simp [bit,eq,hx]
  · have eq : f.filter (fun t=>unit x t=true)=∅ := by ext t; by_cases h:t=x <;> simp_all [unit]
    simp [bit,eq,hx]

def uniform (k:Key) (f:Form Cell) (v:Bool) := ∀ j:Fin 6,bit (sample k j) f=v
theorem free_pigeons {k:Key} {f:Form Cell} {v:Bool} (same:uniform k f v)
    {p r:Fin 5} (hp:excludes k p) (hr:excludes k r) (b:Fin 2) : ((p,b)∈f ↔ (r,b)∈f) := by
  by_cases ne:p=r
  · rw [ne]
  · obtain ⟨i,j,h⟩ := swap_data k p r b hp hr ne
    have eq := congrArg (fun a:Cell→Bool => bit a f) (funext h)
    change bit (toggle (sample k i) (sample k j)) f=bit (toggle (unit (p,b)) (unit (r,b))) f at eq
    rw [toggle_bit,toggle_bit,same,same,unit_bit,unit_bit] at eq
    by_cases h1:(p,b)∈f <;> by_cases h2:(r,b)∈f <;> simp_all

theorem all_colour {k:Key} {f:Form Cell} {v:Bool} (same:uniform k f v) : bit (colour (hole k)) f=v := by
  obtain ⟨i,j,l,eq⟩ := colour_data k
  rw [←funext eq,toggle_bit,toggle_bit,same,same,same]
  cases v <;> rfl
def outside (marks:Finset Key) (p:Fin 5) := ∃ k∈marks,excludes k p
theorem shared_coeff {marks:Finset Key} {f:Form Cell} {v:Bool} (all:∀ k∈marks,uniform k f v)
    {p r:Fin 5} (hp:outside marks p) (hr:outside marks r) (b:Fin 2) : ((p,b)∈f ↔ (r,b)∈f) := by
  obtain ⟨i,hi,pi⟩ := hp
  obtain ⟨j,hj,rj⟩ := hr
  obtain ⟨z,zi,zj⟩ := intersection i j
  exact (free_pigeons (all i hi) pi zi b).trans (free_pigeons (all j hj) zj rj b)
theorem even_axes {marks:Finset Key} {f:Form Cell} {v:Bool} (all:∀ k∈marks,uniform k f v)
    {i j k:Key} (hi:i∈marks) (hj:j∈marks) (hk:k∈marks)
    (n1:hole i≠hole j) (n2:hole i≠hole k) (n3:hole j≠hole k) (b:Fin 2) : bit (axis b) f=false := by
  obtain ⟨u,hu,vv,hv,eq⟩ := axis_data _ _ _ n1 n2 n3 b
  have av (t:Fin 4) (h:t∈[hole i,hole j,hole k]) : bit (colour t) f=v := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    · exact all_colour (all i hi)
    · exact all_colour (all j hj)
    · exact all_colour (all k hk)
  rw [←funext eq,toggle_bit,av _ hu,av _ hv]; simp

set_option maxHeartbeats 0 in
theorem zero_normal : ∀ f:Form Cell,
    (∀ p r:Fin 5,∀ b:Fin 2,((p,b)∈f ↔ (r,b)∈f)) → (∀ b:Fin 2,bit (axis b) f=false) → f=∅ := by decide +kernel
set_option maxHeartbeats 0 in
theorem star_normal : ∀ f:Form Cell,∀ p:Fin 5,
    (∀ i j:Fin 5,i≠p→j≠p→∀ b:Fin 2,((i,b)∈f ↔ (j,b)∈f)) →
    (∀ b:Fin 2,bit (axis b) f=false) → (∀ b:Fin 2,(p,b)∉f) := by decide +kernel

theorem literal_uniform {marks:Finset Key} {C:LinClause Cell}
    (bad:∀ k∈marks,∀ j:Fin 6,¬LinClauseSat (sample k j) C) {f:Form Cell} {v:Bool} (mem:(f,v)∈C) :
    ∀ k∈marks,uniform k f (!v) := by
  intro k hk j
  have ne : bit (sample k j) f≠v := fun eq => bad k hk j ⟨_,mem,(equation _ _ _).mpr eq⟩
  cases v <;> cases hv:bit (sample k j) f <;> simp_all

theorem no_common_pigeon {marks:Finset Key} {C:LinClause Cell}
    (bad:∀ k∈marks,∀ j:Fin 6,¬LinClauseSat (sample k j) C)
    (none:∀ p:Fin 5,outside marks p)
    {i j k:Key} (hi:i∈marks) (hj:j∈marks) (hk:k∈marks)
    (n1:hole i≠hole j) (n2:hole i≠hole k) (n3:hole j≠hole k) :
    ∀ a:Cell→Bool,¬LinClauseSat a C := by
  intro a sat
  obtain ⟨⟨f,v⟩,mem,hit⟩ := sat
  have all := literal_uniform bad mem
  have zero := zero_normal f (fun p r b => shared_coeff all (none p) (none r) b) (even_axes all hi hj hk n1 n2 n3)
  subst f
  have sampled := all i hi 0
  have got := (equation a ∅ v).mp hit
  simp [bit] at sampled got
  cases v <;> simp_all

theorem single_common_pigeon {marks:Finset Key} {C:LinClause Cell}
    (bad:∀ k∈marks,∀ j:Fin 6,¬LinClauseSat (sample k j) C)
    (p:Fin 5) (outside_p:∀ r:Fin 5,r≠p → outside marks r)
    {i j k:Key} (hi:i∈marks) (hj:j∈marks) (hk:k∈marks)
    (n1:hole i≠hole j) (n2:hole i≠hole k) (n3:hole j≠hole k)
    {f:Form Cell} {v:Bool} (mem:(f,v)∈C) :
    (∀ b:Fin 2,(p,b)∉f) ∧ (∀ r s:Fin 5,r≠p→s≠p→∀ b:Fin 2,((r,b)∈f ↔ (s,b)∈f)) := by
  have all := literal_uniform bad mem
  have other := fun r s hr hs b => shared_coeff all (outside_p r hr) (outside_p s hs) b
  exact ⟨star_normal f p other (even_axes all hi hj hk n1 n2 n3),other⟩
end PEqualNP.Outside.L_pcx_134.PrivateHull
