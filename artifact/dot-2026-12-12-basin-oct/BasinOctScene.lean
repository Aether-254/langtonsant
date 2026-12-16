import BasinOctSplit

/-!
# Rectangular coordinates for eight-rate launch certificates

The observation date N is fixed. The checker may read a rectangle
with twelve columns, only before N. Column zero occupies the last
sixteen bits, leaving consecutive chunks of the footprint mask for
columns 1 through 7.
-/
namespace LangtonsAnt.Basin.Oct

def room (p : Point) := 0≤p.1 ∧ p.1<12 ∧ -3≤p.2 ∧ p.2≤12
instance (p : Point) : Decidable (room p) := by unfold room;infer_instance

def cell (p : Point) :=
  16*(if p.1=0 then 11 else (p.1-1).toNat)+(p.2+3).toNat

def ink (m : Nat) (p : Point) := if room p then m.testBit (cell p) else false

def plane (b : Board) (m : Nat) := ∀ p : Point, 0≤p.1 → b p=ink m p

variable {s : State} {N t m : Nat} {X Y : Int} {b : Board} {p q : Point}
  {d : Direction}

theorem cell_eq (hp : room p) (hq : room q) : cell p = cell q ↔ q=p := by
  unfold room at hp hq
  unfold cell
  constructor
  · intro h; apply Prod.ext <;> split at h <;> split at h <;> omega
  · rintro rfl; rfl

theorem plane.change (h : plane b m) (hp : room p) :
    plane (flip b p) (m ^^^ 2^cell p) := by
  intro q hq
  rw [flip,h q hq]
  by_cases hi : room q
  · simp only [ink,ite_eq_left hi,Nat.testBit_xor,Nat.testBit_two_pow,cell_eq hp hi]
    by_cases he : q=p <;> simp [he]
  · have hne : q≠p := fun he => hi (he.symm ▸ hp)
    simp [ink,hi,hne]

theorem before (h : Log s N X Y t p d b) (he : X+12≤(run s N).pos.1)
    (hp : room p) : t<N := by
  have hh := congrArg Prod.fst h.here
  simp only [vec] at hh
  have := h.time
  unfold room at hp
  by_cases ht : t=N
  · rw [ht] at hh
    omega
  · omega

theorem onward (h : Log s N X Y t p d b) (he : X+12≤(run s N).pos.1)
    (hp : room p) {c : Bool} (hc : b p=c) :
    Log s N X Y (t+1) (move p (turn c d)) (turn c d) (flip b p) := by
  have hq := h.ink p
  refine ⟨before h he hp,?_,?_,?_⟩
  · simp only [run_succ,step,h.here,h.face,hq,hc]
    cases turn c d <;> simp only [vec,move,Prod.mk.injEq] <;> simp <;> omega
  · simp only [run_succ,step,h.here,h.face,hq,hc]
  · intro q
    have hiff : vec X Y q=vec X Y p ↔ q=p := by simp [vec,Prod.ext_iff]
    simp only [run_succ,step,h.here,flip,hiff,h.ink q]

theorem arriving (Y : Int) (ht : t≤N) (hx : (run s t).pos.1=X)
    (hd : (run s t).dir=.east) :
    Log s N X Y t (0,(run s t).pos.2-Y) .east (view (run s t).board X Y) := by
  refine ⟨ht,?_,hd,fun _ => rfl⟩
  apply Prod.ext <;> dsimp [vec] <;> omega

theorem parity (Y : Int) (hx : (run s t).pos.1=X)
    (hd : (run s t).dir=.east) :
    ((run s t).pos.2-Y)%2=(axisParity s-X-Y-1)%2 := by
  have := east_parity hx hd
  omega

end LangtonsAnt.Basin.Oct
