import SnowTurnArm

/-!
# A spiral with an exposed horizontal end

In its signed coordinates each query is strictly behind the
endpoint in u, and no lower in v. Consequently a direct copy
can end at (0,−1) facing north with all earlier queries below
that row. A reflected reverse copy starting beyond the white
seam lies strictly above the gate's top row.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Spiral.Twin

structure Lip (s : Trace) (d : Bool) : Prop where
  toArm : Arm s d
  side : ∀ z, s.hit z → v d s.head.pos≤v d z

theorem lip (i A : Nat) (ha : i*i≤A) :
    ∃ s d, Lip s d ∧ s.n=2*A+2*i ∧ s.cost=A := by
  obtain ⟨r,d,x,y,h,hn,hc⟩ := coils i
  obtain ⟨s,ht⟩ := h.outbound (i+(A-i*i))
  have hu : u d s.head.pos=x+2*↑(i+(A-i*i)) := ht.pose.a
  have hv : v d s.head.pos=y := ht.pose.b
  refine ⟨s,d,⟨⟨?_,?_⟩,?_⟩,?_,?_⟩
  · intro z hz
    rcases ht.band _ hz with hh|hh
    · have := (h.box _ hh).2.1
      omega
    rw [hu]
    exact hh.2.1
  · simpa [lead,forward] using ht.pose.dir
  · intro z hz
    rw [hv]
    rcases ht.band _ hz with hh|hh
    · exact Int.le_of_lt (h.box _ hh).2.2.1
    exact hh.2.2.1
  · rw [ht.time,hn,Nat.mul_assoc 2 i i]
    omega
  rw [ht.paint]
  simp only [bill,ite_true]
  omega

#print axioms lip
end LangtonsAnt.Oblique.Clock.Snow.Spiral.Twin

namespace LangtonsAnt.Oblique.Clock.Snow.Ratchet.Pier
open Spiral.Twin

def align (d : Bool) (p : Point) : Frame where
  pos z := if d then (z.1-p.1,z.2-p.2-1) else (p.1-z.1,p.2-z.2-1)
  dir h := if d then h else h.left.left
  takes := by
    intro z h
    cases d <;> cases h <;> simp [move,Direction.left] <;> omega
  faces := by
    intro c h
    cases d <;> cases c <;> cases h <;> rfl

def plain (s : Spiral.Trace) : Play := ⟨s.seed,s.n,s.clean,s.used⟩

variable {s : Spiral.Trace} {d : Bool}

theorem direct (h : Lip s d) :
    let f := align d s.head.pos
    At (plain s) f (0,-1) .north ∧
      ∀ z, (plain s).hit z → (f.pos z).2< -1 := by
  constructor
  · change (align d s.head.pos).pos s.head.pos=(0,-1) ∧
      (align d s.head.pos).dir s.head.dir=.north
    rw [h.toArm.face]
    cases d <;> simp [align,Spiral.north,Direction.left]
  intro z hz
  have hu := h.toArm.front z hz
  have hv := h.side z hz
  cases d <;> simp [align,Spiral.u,Spiral.v] at hu hv ⊢ <;> omega

def Thin (z : Point) : Prop := z.2≤1 ∧ (z.2=1 → 0≤z.1)

theorem outgoing (h : Lip s d) :
    ∀ z∈stepSites (TurnArm.tail s), ¬Thin z := by
  intro z hz
  rw [TurnArm.seam_sites h.toArm] at hz
  rcases List.mem_cons.mp hz with rfl|hz
  · unfold Thin TurnArm.gate
    simp
  let F := TurnArm.face d s.head.pos
  obtain ⟨i,hi,rfl⟩ := (TurnArm.geometry (s:=s) F (Nat.le_refl _)).2 z hz
  have hu := h.toArm.front (site s i) ⟨i,hi,rfl⟩
  have hv := h.side (site s i) ⟨i,hi,rfl⟩
  intro hh
  have hh' := hh.1
  cases d <;> simp [F,TurnArm.face,mirror,image,TurnArm.gate,Spiral.u,Spiral.v] at hu hv hh' <;> omega

#print axioms direct
#print axioms outgoing
end LangtonsAnt.Oblique.Clock.Snow.Ratchet.Pier

/-!
# Seven fresh queries to the straight rail gate

The first arm ends at the lower left of this finite pattern.
The pattern is given explicitly in local coordinates, so both
contact with the prior footprint and the outgoing pose are
checked without assuming a snapshot of the unknown future.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Ratchet.Pier
open Spiral.Twin

def opening := [true,false,false,true,false,false,false]
def path := sites (0,-1) .north opening

theorem cells : path=[(0,-1),(-1,-1),(-1,0),(0,0),(0,1),(1,1),(1,0)] := rfl

theorem pattern : path.Nodup ∧ ∀ z∈path, -1≤z.2 ∧ Thin z := by
  rw [cells]
  constructor
  · simp [List.nodup_cons] <;> omega
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold Thin <;> simp

structure Dock (r : Play) (f : Frame) : Prop where
  pose : At r f (0,0) .west
  tail : r.ends cue
  area : ∀ z, r.hit z → Thin (f.pos z)

variable {s : Spiral.Trace} {d : Bool} {r : Play} {f : Frame}

theorem below (h : Lip s d) :
    ∀ z, (plain s).hit z ∨ z∈s.seed.black → (align d s.head.pos).pos z∉path := by
  intro z hz hh
  have hi : (plain s).hit z := hz.elim id (s.used z)
  have := (direct h).2 _ hi
  have := (pattern.2 _ hh).1
  omega

theorem enter (h : Lip s d) :
    ∃ r f, Dock r f ∧ r.n=s.n+7 ∧ r.size=s.n+7 ∧ r.cost=s.cost+2 ∧
      r.ends opening := by
  let g := align d s.head.pos
  have hs : (plain s).ends [] :=
    ⟨(plain s).n,rfl,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  obtain ⟨u,hu⟩ := stroke (cs:=opening) (direct h).1 hs
    (fun z hz => below h z (.inl hz)) pattern.1
  have ht : u.ends opening := hu.tail
  refine ⟨u,g,⟨hu.pose,Tail.keep ht (by decide),?_⟩,hu.time,?_,hu.bill,ht⟩
  · intro z hz
    rcases hu.seen z hz with he|he
    · have hh : (g.pos z).2< -1 := (direct h).2 z he
      unfold Thin
      omega
    exact (pattern.2 _ he).2
  rw [hu.gain,show (plain s).size=s.n from s.counts.1]
  rfl

#print axioms pattern
#print axioms below
#print axioms enter
end LangtonsAnt.Oblique.Clock.Snow.Ratchet.Pier
