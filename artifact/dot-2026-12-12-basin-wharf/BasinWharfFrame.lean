import BasinChannelCut

/-!
# A three-column launch tile

Colors are prescribed only where a site in the tile is actually
queried before N. Relative to the first entry height Y, the tile
contains the cut column, heights 0…3 of the following column, and
heights 1 and 2 of the third column. The western side is arbitrary.
-/
namespace LangtonsAnt.Basin.Wharf
open Cape.Channel

def Tile (p : Point) : Prop :=
  p.1=0 ∨ (p.1=1 ∧ 0≤p.2 ∧ p.2≤3) ∨ (p.1=2 ∧ 1≤p.2 ∧ p.2≤2)

def Fresh (s : State) (N : Nat) (X Y : Int) : Prop :=
  ∀ p, Tile p → Hit s N (X+p.1) (Y+p.2) → s.board (vec X Y p)=false

def Paint (s : State) (N : Nat) (X Y : Int) (t : Nat) (b : Board) : Prop :=
  ∀ p, Tile p → Hit s N (X+p.1) (Y+p.2) → (run s t).board (vec X Y p)=b p

structure Frame (s : State) (N : Nat) (X Y : Int) (t : Nat) (p : Point)
    (d : Direction) (b : Board) : Prop where
  time : t≤N
  here : (run s t).pos=vec X Y p
  face : (run s t).dir=d
  ink : Paint s N X Y t b

def blank : Board := fun _ => false

variable {s : State} {N t j : Nat} {X Y : Int} {p : Point} {d : Direction} {b : Board}

theorem Tile.x (h : Tile p) : 0≤p.1 ∧ p.1<3 := by unfold Tile at h;omega

theorem Paint.keep (h : Paint s N X Y t b) (ht : t≤j)
    (hw : ∀ i, t≤i → i<j → (run s i).pos.1<X) : Paint s N X Y j b := by
  intro p hp hv
  have hx : X≤(vec X Y p).1 := by dsimp [vec];have := hp.x;omega
  exact (retain_board hw ht hx).symm.trans (h _ hp hv)

theorem Paint.frame (h : Paint s N X Y t b) (ht : t≤N) (e : Enter s X t) :
    Frame s N X Y t (0,(run s t).pos.2-Y) .east b := by
  refine ⟨ht,?_,e.dir,h⟩
  apply Prod.ext <;> dsimp [vec] <;> have := e.here <;> omega

theorem initial (hs : s.pos.1<X) (hf : Spray.First s X t) (ht : t≤N)
    (hc : Fresh s N X (run s t).pos.2) :
    Frame s N X (run s t).pos.2 t (0,0) .east blank := by
  have h : Paint s N X (run s t).pos.2 0 blank := hc
  have hi := (h.keep (Nat.zero_le _) (fun i _ hh => hf.2 i hh)).frame ht (first_entry hs hf)
  rwa [Int.sub_self] at hi

theorem Frame.before (h : Frame s N X Y t p d b)
    (he : X+3≤(run s N).pos.1) (hp : p.1<3) : t<N := by
  have hh := congrArg Prod.fst h.here
  simp only [vec] at hh
  have := h.time
  by_cases ht : t=N
  · rw [ht] at hh;omega
  omega

theorem Frame.go (h : Frame s N X Y t p d b) (he : X+3≤(run s N).pos.1)
    (c : Bool) (hp : Tile p) (hf : b p=c) :
    Frame s N X Y (t+1) (move p (turn c d)) (turn c d) (flip b p) := by
  have ht := h.before he hp.x.2
  have hq := (h.ink p hp ⟨t,ht,h.here⟩).trans hf
  refine ⟨ht,?_,?_,?_⟩
  · simp only [run_succ,step,h.here,h.face,hq]
    cases turn c d <;> simp only [vec,move,Prod.mk.injEq] <;> simp <;> omega
  · simp only [run_succ,step,h.here,h.face,hq]
  intro q hq hv
  have hi : vec X Y q=vec X Y p ↔ q=p := by simp [vec,Prod.ext_iff]
  simp only [run_succ,step,h.here,flip,hi,h.ink q hq hv]

theorem Frame.trip {a : Int} (h : Frame s N X Y t (-1,a) .west b)
    (ht : 0<t) (he : X+3≤(run s N).pos.1) :
    ∃ j, j≤N ∧ Trip s X t j ∧ Paint s N X Y j b := by
  have hw : Exit s X t := ⟨ht,by rw [h.here];rfl,h.face⟩
  obtain ⟨j,hj,hc⟩ := hw.channel h.time (by omega : X≤(run s N).pos.1)
  exact ⟨j,hj,hc,h.ink.keep (Nat.le_of_lt hc.later) hc.west⟩

end LangtonsAnt.Basin.Wharf
