import BilateralPlate

/-!
# Bitwise test of the two black-on-white conflict conditions

Inside each mandatory mask, the other plate tells exactly which
assignments must be respected. A single equality therefore suffices:
both masks restricted to the common live cells must coincide.
-/
namespace LangtonsAnt.Bilateral.Plate
open Onset Onset.Cost

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem small_masks : ∀ i : Fin 104, ∀ p ∈ mask i.val, Near (dial i.val) p 7 := by
  decide +kernel

theorem small_film {i : Nat} (hi : i<104) (d : Direction) (p : Point) (hp : p ∈ film i d) :
    Box 7 p := by
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  have he : Near (dial i) q 7 := small_masks ⟨i,hi⟩ q hq
  apply rotate_box
  simp only [Box,Near,subPoint] at he ⊢
  omega

theorem small_aft {j : Nat} (hj : j<104) (i : Nat) (p : Point) (hp : p ∈ aft i j) :
    Box 7 p := by
  by_cases he : p=(0,0)
  · subst p
    unfold Box Near
    decide
  · have h : decide (p ∈ toggleCells (film j (incoming i)) (0,0))=true :=
      decide_eq_true hp
    rw [toggleCells_board,flip_other _ he] at h
    exact small_film hj _ _ (of_decide_eq_true h)

def pack : List Point → Nat
  | [] => 0
  | p :: l => 2^key 7 p ||| pack l

theorem bit (l : List Point) (k : Nat) :
    (pack l).testBit k=true ↔ ∃ p ∈ l, key 7 p=k := by
  induction l with
  | nil => simp [pack]
  | cons p l ih =>
    rw [pack,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_iff,ih]
    constructor
    · rintro (e|⟨q,hq,e⟩)
      · exact ⟨p,List.mem_cons_self,e⟩
      · exact ⟨q,List.mem_cons_of_mem _ hq,e⟩
    · rintro ⟨q,hq,e⟩
      rcases List.mem_cons.mp hq with he|h
      · subst q;exact Or.inl e
      · exact Or.inr ⟨q,h,e⟩

theorem restricted {x y : List Point} {a b : Nat} {Q : Point → Prop}
    (hx : ∀ p ∈ x, Box 7 p) (hy : ∀ p ∈ y, Box 7 p)
    (ha : ∀ p ∈ x, a.testBit (key 7 p)=true)
    (hb : ∀ p, Box 7 p → (b.testBit (key 7 p)=true ↔ Q p)) :
    (∀ k, (pack x &&& b).testBit k=true → (pack y &&& a).testBit k=true) ↔
      ∀ p ∈ x, Q p → p ∈ y := by
  simp only [Nat.testBit_and,Bool.and_eq_true,bit]
  constructor
  · intro h p hp hq
    obtain ⟨⟨q,hq',e⟩,_⟩ := h (key 7 p) ⟨⟨p,hp,rfl⟩,(hb p (hx p hp)).mpr hq⟩
    exact (inject (by decide) (hy q hq') (hx p hp) e) ▸ hq'
  · rintro h k ⟨⟨p,hp,rfl⟩,e⟩
    exact ⟨⟨p,h p hp ((hb p (hx p hp)).mp e),rfl⟩,ha p hp⟩

def compareAt (i j : Nat) (d : Direction) :=
  (pack (fore i) &&& canvas j d) ==
    (pack (toggleCells (film j d) (0,0)) &&& canvas i .north)

def compass (i j : Nat) : Direction → Bool
  | .north => compareAt i j .north
  | .east => compareAt i j .east
  | .south => compareAt i j .south
  | .west => compareAt i j .west

theorem compass_eq (i j : Nat) (d : Direction) :
    compass i j d=compareAt i j d := by cases d <;> rfl

def matchBits (i j : Nat) := compass i j (incoming i)=true

instance (i j : Nat) : Decidable (matchBits i j) := by unfold matchBits;infer_instance

theorem match_iff {i j : Nat} (hi : i<104) (hj : j<104) :
    matchBits i j ↔ Safe i j := by
  have fx : ∀ p ∈ fore i, Box 7 p := small_film hi .north
  have fy : ∀ p ∈ aft i j, Box 7 p := small_aft hj i
  have cx : ∀ p, Box 7 p →
      ((canvas i .north).testBit (key 7 p)=true ↔ live i .north p) :=
    fun _ h => canvas_bit hi _ h
  have cy : ∀ p, Box 7 p →
      ((canvas j (incoming i)).testBit (key 7 p)=true ↔ live j (incoming i) p) :=
    fun _ h => canvas_bit hj _ h
  have hx := fun p (h : p ∈ fore i) => (cx p (fx p h)).mpr (film_active hi h)
  have hy := fun p (h : p ∈ aft i j) => (cy p (fy p h)).mpr (aft_active hj h)
  rw [matchBits,compass_eq,compareAt,beq_iff_eq]
  unfold Safe Compatible
  rw [← restricted fx fy hx cy,← restricted fy fx hy cx]
  change (pack (fore i) &&& canvas j (incoming i) = pack (aft i j) &&& canvas i .north) ↔ _
  constructor
  · intro h;rw [h];exact ⟨fun _ => id,fun _ => id⟩
  · rintro ⟨a,b⟩
    exact Nat.eq_of_testBit_eq fun k => Bool.eq_iff_iff.mpr ⟨a k,b k⟩

end LangtonsAnt.Bilateral.Plate
