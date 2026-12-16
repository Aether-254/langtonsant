import SkiffTrace

/-!
# Exactness of the eleven rear colors for this receiver

Given the fixed front, all eleven rear bits are used by read
index 53. This tests one specific launch tape, not all highways.
-/
namespace LangtonsAnt.Pigment.Skiff
set_option maxHeartbeats 820000
variable {p : Point} {b : Board} {s : State}

def MatchBits (b : Board) := ∀ p∈rear, b p=starter.toState.board p

theorem exact_colors : Rear b ↔ MatchBits b := by
  constructor
  · rintro ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10⟩ p m
    change p∈[(-2,0),(-3,1),(-4,2),(-3,0),(-2,-1),(0,-1),(-1,-1),(-1,0),
      (-2,1),(-3,2),(-4,3)] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact a0
    · exact a1
    · exact a2
    · exact a3
    · exact a4
    · exact a5
    · exact a6
    · exact a7
    · exact a8
    · exact a9
    exact a10
  intro v
  exact ⟨v (-2,0) (by decide),v (-3,1) (by decide),v (-4,2) (by decide),
    v (-3,0) (by decide),v (-2,-1) (by decide),v (0,-1) (by decide),
    v (-1,-1) (by decide),v (-1,0) (by decide),v (-2,1) (by decide),
    v (-3,2) (by decide),v (-4,3) (by decide)⟩

theorem low (h : p∈rear) : weight p<0 := by
  have y : rear.all (fun q => decide (weight q<0))=true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp y p h)

theorem high (h : p∈pair) : weight p=2 := by
  simp only [pair,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl <;> rfl

theorem cold (h : 0≤weight p) : starter.toState.board p=decide (p∈pair) := by
  apply decide_eq_decide.mpr
  change p∈pair++old ↔ _
  rw [List.mem_append]
  apply or_iff_left_of_imp
  intro m
  have y : old.all (fun q => decide (weight q<0))=true := by decide
  exact (Int.not_lt_of_ge h (of_decide_eq_true (List.all_eq_true.mp y p m))).elim

def Echo (s : State) := ∀ k, Fuse.Same s starter.toState k

structure Frame (s : State) : Prop where
  origin : s.pos=(0,0)
  east : s.dir=.east
  front : ∀ p, 0≤weight p → s.board p=starter.toState.board p

theorem rear_iff (v : Probe) (h : Frame s) : Echo s ↔ Rear s.board := by
  rw [exact_colors]
  constructor
  · intro u p m
    obtain ⟨k,l,x⟩ := v.sees m
    rw [←x]
    exact (Fuse.cylinder (s:=s) (t:=starter.toState) h.origin h.east).mp (u 54) k l
  intro u n
  apply (Fuse.cylinder (s:=s) (t:=starter.toState) h.origin h.east).mpr
  exact fun i _ => (v.safe i).1.elim (h.front _) (u _)

theorem test_iff (v : Probe) (h : Frame s) :
    Echo s ↔ Fuse.Same s starter.toState 54 := by
  constructor
  · exact fun u => u 54
  intro b
  apply (rear_iff v h).mpr
  apply exact_colors.mpr
  intro p m
  obtain ⟨k,l,x⟩ := v.sees m
  rw [←x]
  exact (Fuse.cylinder (s:=s) (t:=starter.toState) h.origin h.east).mp b k l

#print axioms exact_colors
#print axioms low
#print axioms high
#print axioms cold
#print axioms rear_iff
#print axioms test_iff
end LangtonsAnt.Pigment.Skiff
