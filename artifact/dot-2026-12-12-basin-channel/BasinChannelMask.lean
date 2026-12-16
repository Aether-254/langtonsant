import BasinChannelBlock

/-!
# A physical mask for launch proofs

A mask has 13 columns of 32 cells. The first, index −1, is
optional evidence of past poses immediately west of the cut. No
assertion about ink is made on that column. The other columns
have exact current ink and separate evidence of occupancy on the
whole trajectory. Only coordinates in the room can be stepped.
-/
namespace LangtonsAnt.Basin.Cape.Channel
open Grid

def sheet (p : Point) := -1≤p.1 ∧ p.1<12 ∧ -11≤p.2 ∧ p.2≤20
instance (p : Point) : Decidable (sheet p) := by unfold sheet;infer_instance

def room (p : Point) := 0≤p.1 ∧ p.1<12 ∧ -11≤p.2 ∧ p.2≤20
instance (p : Point) : Decidable (room p) := by unfold room;infer_instance

def slot (p : Point) : Nat := 32*(p.1+1).toNat+(p.2+11).toNat
def pixel (j : Nat) : Point := (((j/32:Nat):Int)-1,((j%32:Nat):Int)-11)
def fill (u : Nat) (p : Point) := u ||| 2^slot p
def warm (watch : Bool) (u : Nat) (p : Point) :=
  if watch=true ∧ sheet p then fill u p else u

def Plane (b : Board) (m : Nat) :=
  ∀ p : Point, 0≤p.1 → b p=(if room p then m.testBit (slot p) else false)

def Proven (s : State) (X Y : Int) (u : Nat) : Prop :=
  ∀ p, sheet p → u.testBit (slot p)=true → Seen s (X+p.1) (Y+p.2)

variable {s : State} {X Y : Int} {p r : Point} {u m : Nat} {b : Board}

theorem room.sheet (h : room p) : sheet p := by unfold room at h;unfold Channel.sheet;omega

theorem slot_eq (hp : sheet p) (hr : sheet r) : slot p=slot r ↔ r=p := by
  unfold sheet at hp hr
  unfold slot
  constructor
  · intro he;apply Prod.ext <;> omega
  · rintro rfl;rfl

theorem Plane.change (h : Plane b m) (hp : room p) :
    Plane (flip b p) (m ^^^ 2^slot p) := by
  intro r hr
  rw [flip,h r hr]
  by_cases hi : room r
  · simp only [ite_eq_left hi,Nat.testBit_xor,Nat.testBit_two_pow,slot_eq hp.sheet hi.sheet]
    by_cases he : r=p <;> simp [he]
  have hn : r≠p := fun e => hi (e.symm ▸ hp)
  simp [hi,hn]

theorem Proven.empty (s : State) (X Y : Int) : Proven s X Y 0 := by
  intro p _ h
  simp at h

theorem Proven.fill (h : Proven s X Y u) (hp : sheet p) (hz : Seen s (X+p.1) (Y+p.2)) :
    Proven s X Y (Channel.fill u p) := by
  intro r hr hm
  simp only [Channel.fill,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,
    slot_eq hp hr,decide_eq_true_eq] at hm
  rcases hm with h₀|rfl
  · exact h r hr h₀
  exact hz

theorem Proven.warm (h : Proven s X Y u) (watch : Bool) (hz : Seen s (X+p.1) (Y+p.2)) :
    Proven s X Y (Channel.warm watch u p) := by
  unfold Channel.warm
  split
  · rename_i hp;exact h.fill hp.2 hz
  exact h

theorem tick {N t : Nat} {d : Direction} {c : Bool} (h : Log s N X Y t p d b)
    (he : X+12≤(run s N).pos.1) (hp : room p) (hc : b p=c) :
    Log s N X Y (t+1) (move p (turn c d)) (turn c d) (flip b p) := by
  have hq := h.ink p
  have hx := congrArg Prod.fst h.here
  simp only [vec] at hx
  refine ⟨?_,?_,?_,?_⟩
  · have := h.time
    by_cases h₀ : t=N
    · rw [h₀] at hx;unfold room at hp;omega
    omega
  · simp only [run_succ,step,h.here,h.face,hq,hc]
    cases turn c d <;> simp only [vec,move,Prod.mk.injEq] <;> simp <;> omega
  · simp only [run_succ,step,h.here,h.face,hq,hc]
  · intro q
    have hi : vec X Y q=vec X Y p ↔ q=p := by simp [vec,Prod.ext_iff]
    simp only [run_succ,step,h.here,flip,hi,h.ink q]

end LangtonsAnt.Basin.Cape.Channel
