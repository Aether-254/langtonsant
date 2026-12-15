import BilateralLens

/-!
# Compatibility of the two centered phase masks

The board used for the reversed stream has its central bit flipped.
Undo that one bit in its mandatory list so both tests refer to the
*same* current board. Compatibility then consists exactly of avoiding
two finite lists of black-on-white conflicts.
-/
namespace LangtonsAnt.Bilateral
open TimeReversal Onset Onset.Cost

def start (B : Board) : State := ⟨B,(0,0),.north⟩

def Twin (s : State) (i j : Nat) := Cycle s i ∧ Cycle (reverseC s) j

def incoming (i : Nat) := oppositeC (turn (certifiedColor i) .north)

def fore (i : Nat) := film i .north
def aft (i j : Nat) := toggleCells (film j (incoming i)) (0,0)

def join (x y : List Point) := x ++ y.filter (fun p => decide (p ∉ x))

def joint (i j : Nat) := join (fore i) (aft i j)

def Compatible (i : Nat) (d : Direction) (l : List Point) (p : Point) :=
  live i d p → p ∈ l

instance (i : Nat) (d : Direction) (l : List Point) (p : Point) :
    Decidable (Compatible i d l p) := by unfold Compatible;infer_instance

def Safe (i j : Nat) :=
  (∀ p ∈ fore i, Compatible j (incoming i) (aft i j) p) ∧
  (∀ p ∈ aft i j, Compatible i .north (fore i) p)

instance (i j : Nat) : Decidable (Safe i j) := by unfold Safe;infer_instance

theorem join_mem (x y : List Point) (p : Point) :
    p ∈ join x y ↔ p ∈ x ∨ p ∈ y := by
  by_cases h : p ∈ x <;> simp [join,h]

theorem joined_clean {x y : List Point} (hx : x.Nodup) (hy : y.Nodup) :
    (join x y).Nodup := by
  rw [join,List.nodup_append]
  refine ⟨hx,hy.filter _,?_⟩
  intro p hp q hq h
  subst q
  exact (of_decide_eq_true (List.mem_filter.mp hq).2) hp

theorem joint_nodup (i j : Nat) : (joint i j).Nodup := by
  apply joined_clean (film_nodup i .north)
  have hd := film_nodup j (incoming i)
  by_cases h : (0,0) ∈ film j (incoming i)
  · rw [aft,toggleCells,ite_eq_left h]
    exact hd.filter _
  · rw [aft,toggleCells,ite_eq_right h]
    exact List.nodup_cons.mpr ⟨h,hd⟩

theorem swap_bit (B : Board) (p : Point) (l : List Point) :
    (flip B (0,0) p=true ↔ p ∈ l) ↔
      (B p=true ↔ p ∈ toggleCells l (0,0)) := by
  rw [← decide_eq_true_iff (p:=p ∈ toggleCells l (0,0)),toggleCells_board]
  by_cases h : p=(0,0)
  · subst p
    simp only [flip_same]
    by_cases ha : (0,0) ∈ l <;> cases hb : B (0,0) <;> simp [ha]
  · rw [flip_other _ h,flip_other _ h,decide_eq_true_iff]

variable {i j : Nat} {B : Board}

theorem aft_active (hj : j<104) {p : Point} (h : p ∈ aft i j) :
    live j (incoming i) p := by
  by_cases he : p=(0,0)
  · subst p
    exact center_live hj _
  · have hm : decide (p ∈ toggleCells (film j (incoming i)) (0,0))=true :=
      decide_eq_true h
    rw [toggleCells_board,flip_other _ he] at hm
    exact film_active hj (of_decide_eq_true hm)

theorem twin_iff (hi : i<104) (hj : j<104) :
    Twin (start B) i j ↔
      (∀ p, live i .north p → (B p=true ↔ p ∈ fore i)) ∧
      (∀ p, live j (incoming i) p → (B p=true ↔ p ∈ aft i j)) := by
  have hf := centered (s:=start B) (d:=.north) hi rfl rfl
  have hb (h : Cycle (start B) i) :
      Cycle (reverseC (start B)) j ↔
        (∀ p, live j (incoming i) p → (B p=true ↔ p ∈ aft i j)) := by
    have he : B (0,0)=certifiedColor i := h 0
    have hd : (reverseC (start B)).dir=incoming i := by
      simp only [start,reverseC,incoming,he]
    rw [centered hj rfl hd]
    change (∀ p, live j (incoming i) p → (flip B (0,0) p=true ↔ p ∈ film j (incoming i))) ↔ _
    simp only [swap_bit,aft]
  constructor
  · exact fun h => ⟨hf.mp h.1,(hb h.1).mp h.2⟩
  · exact fun h => ⟨hf.mpr h.1,(hb (hf.mpr h.1)).mpr h.2⟩

theorem no_conflict (hi : i<104) (hj : j<104) (h : Twin (start B) i j) :
    Safe i j ∧ ∀ p ∈ joint i j, B p=true := by
  obtain ⟨a,b⟩ := (twin_iff hi hj).mp h
  have f : ∀ p ∈ fore i, B p=true := fun p hp => (a p (film_active hi hp)).mpr hp
  have r : ∀ p ∈ aft i j, B p=true := fun p hp => (b p (aft_active hj hp)).mpr hp
  refine ⟨⟨fun p hp ha => (b p ha).mp (f p hp),fun p hp ha => (a p ha).mp (r p hp)⟩,?_⟩
  intro p hp
  exact ((join_mem _ _ _).mp hp).elim (f p) (r p)

def pairSeed (i j : Nat) : FiniteState := ⟨joint i j,(0,0),.north⟩

theorem no_extra (hi : i<104) (hj : j<104) (h : Safe i j) :
    Twin (pairSeed i j).toState i j := by
  change Twin (start (fun p => decide (p ∈ joint i j))) i j
  apply (twin_iff hi hj).mpr
  constructor
  · intro p hp
    rw [decide_eq_true_iff,joint,join_mem]
    exact ⟨fun he => he.elim id (fun hr => h.2 p hr hp),Or.inl⟩
  · intro p hp
    rw [decide_eq_true_iff,joint,join_mem]
    exact ⟨fun he => he.elim (fun hf => h.1 p hf hp) id,Or.inr⟩

end LangtonsAnt.Bilateral
