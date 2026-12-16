import SnowTwinMirror

/-!
# Two ways to attach the reversed arm

If the initial reverse heading already agrees, there is no new
central query. If a right turn is needed at a common unqueried
endpoint, that endpoint is queried exactly once and is white.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Spiral.Twin

variable {r s t w : Trace} {F : Mirror} {i n : Nat} {p : Point} {c : Bool}

theorem atSite.flip_read (h : atSite w i p c) :
    (run w.seed.toState (i+1)).board p=(!c) := by
  rw [←h.1,←h.2]
  simp only [run_succ,step,site,bit,readColor,flip,ite_true]

def Replays (t w : Trace) (F : Mirror) (n : Nat) :=
  ∀ j, j<t.n → atSite w (n+(t.n-1-j)) (F.f (site t j)) (bit t j)

/-- In particular, each reflected query sees the prescribed old bit
and flips it in the physical board. -/
theorem Replays.flip_read (h : Replays t w F n) (hi : i<t.n) :
    (run w.seed.toState (n+(t.n-1-i)+1)).board (F.f (site t i))=(!bit t i) :=
  (h _ hi).flip_read

structure Joined (r t w : Trace) (F : Mirror) : Prop where
  time : w.n=r.n+t.n
  cost : w.cost=r.cost+t.cost
  first : Preserves r w r.n
  second : Replays t w F r.n

structure Seamed (s t w : Trace) (F : Mirror) : Prop where
  time : w.n=s.n+1+t.n
  cost : w.cost=s.cost+t.cost
  first : Preserves s w s.n
  center : atSite w s.n s.head.pos false
  second : Replays t w F (s.n+1)

/-- Start immediately with the last query of t. Its endpoint itself
is not queried by the reverse part; even t.n=0 is permitted. -/
theorem join (hp : r.head.pos=move (F.f t.head.pos) (F.rev t.head.dir))
    (hd : r.head.dir=F.rev t.head.dir)
    (hf : ∀ z, t.hit z → ¬r.hit (F.f z)) :
    ∃ w, Joined r t w F := by
  cases ht : t.n with
  | zero =>
    have hc := last t
    rw [ht,show mass t 0=0 from rfl] at hc
    exact ⟨r,by omega,by omega,fun _ _ => ⟨rfl,rfl⟩,fun _ hj => by omega⟩
  | succ k =>
    change r.head.pos=move (F.f (site t t.n)) (F.rev (dir t t.n)) at hp
    change r.head.dir=F.rev (dir t t.n) at hd
    rw [ht,nextSite,F.back] at hp
    rw [ht] at hd
    have hg : Cursor r t F k := ⟨by omega,hp,hd,fun j hj => hf _ ⟨j,by omega,rfl⟩⟩
    obtain ⟨w,hw,hc,ha,hb⟩ := descend hg
    have he := last t
    rw [ht] at he
    refine ⟨w,by omega,by omega,ha,?_⟩
    intro j hj
    rw [ht,Nat.add_sub_cancel]
    exact hb _ (by omega)

/-- The only extra query is at the common open endpoint; the two
arms need not be nonempty. -/
theorem seam (hp : s.head.pos=F.f t.head.pos)
    (hd : turn false s.head.dir=F.rev t.head.dir)
    (hs : ¬s.hit s.head.pos) (ht : ¬t.hit t.head.pos)
    (hf : ∀ z, t.hit z → ¬s.hit (F.f z)) :
    ∃ w, Seamed s t w F := by
  obtain ⟨r,hn,hc,hr,hx,ha,hb,hu⟩ := record hs false
  rw [hp,hd] at hx
  rw [hd] at hr
  have hg (z : Point) (hz : t.hit z) : ¬r.hit (F.f z) := by
    intro he
    rcases hu _ he with hh|hh
    · exact hf z hz hh
    rw [hp] at hh
    rw [F.inj _ _ hh] at hz
    exact ht hz
  obtain ⟨w,hw⟩ := join hx hr hg
  refine ⟨w,?_,?_,ha.trans hw.first (by omega),hw.first.copy (by omega : s.n<r.n) hb,?_⟩
  · rw [hw.time,hn]
  · rw [hw.cost,hc];rfl
  · rw [←hn];exact hw.second

#print axioms Replays.flip_read
#print axioms join
#print axioms seam
end LangtonsAnt.Oblique.Clock.Snow.Spiral.Twin
