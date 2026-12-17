import SnowRatchet

/-!
# A rail followed by an arbitrarily long staircase

The rail ends at a certified two-return gate. In the local
coordinate frame the next query after those two returns has
position (−1,1) and heading west. Each fresh pair picks up one
new mark. We can finish with three white discoveries, since
the last one is strictly above the staircase already laid.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Ratchet.Harbor
open Survey

def stairs : Nat → List Bool
  | 0 => [false,false,false]
  | k+1 => false :: true :: stairs k

theorem price (m : Nat) : (stairs m).length=2*m+3 ∧ marks (stairs m)=m := by
  induction m with
  | zero => exact ⟨rfl,rfl⟩
  | succ m ih =>
    simp only [stairs,List.length_cons,marks,ih.1,ih.2]
    change _ ∧ 0+(1+m)=m+1
    omega

theorem clean (x y : Int) (m : Nat) :
    (sites (x,y) .west (stairs m)).Nodup ∧
    ∀ z∈sites (x,y) .west (stairs m),
      z.1≤x+1 ∧ y≤z.2 ∧ (z.1=x+1 → y<z.2) := by
  induction m generalizing x y with
  | zero =>
    change [(x,y),(x,y+1),(x+1,y+1)].Nodup ∧
      ∀ z∈[(x,y),(x,y+1),(x+1,y+1)],
        z.1≤x+1 ∧ y≤z.2 ∧ (z.1=x+1 → y<z.2)
    constructor
    · simp [List.nodup_cons] <;> omega
    intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl <;> dsimp only <;> omega
  | succ m ih =>
    let ps := sites (x-1,y+1) .west (stairs m)
    obtain ⟨hd,hp⟩ := ih (x-1) (y+1)
    change ((x,y)::(x,y+1)::ps).Nodup ∧ ∀ z∈(x,y)::(x,y+1)::ps,
      z.1≤x+1 ∧ y≤z.2 ∧ (z.1=x+1 → y<z.2)
    constructor
    · rw [List.nodup_cons,List.nodup_cons,List.mem_cons]
      refine ⟨?_,?_,hd⟩
      · rintro (he|hm)
        · have := congrArg Prod.snd he;dsimp only at this;omega
        have := hp (x,y) hm
        dsimp only at this
        omega
      intro hm
      have := hp (x,y+1) hm
      dsimp only at this
      omega
    intro z hz
    rw [List.mem_cons,List.mem_cons] at hz
    rcases hz with rfl|rfl|hz
    · dsimp only;omega
    · dsimp only;omega
    have := hp z hz
    omega

theorem open_stairs (m : Nat) :
    (stepSites (stairs m)).Nodup ∧ ∀ z∈stepSites (stairs m), ¬Allowed z := by
  obtain ⟨hd,hp⟩ := clean (-1) 1 m
  refine ⟨hd,?_⟩
  intro z hz
  have := hp z hz
  unfold Allowed
  omega

variable {r : Play} {f : Frame}

theorem depart {k : Nat} (h : Ready r f k) (m : Nat) :
    ∃ u : Play, u.n=r.n+2*m+5 ∧ u.size=r.size+2*m+3 ∧ u.cost=r.cost+m := by
  obtain ⟨s,hs⟩ := Play.forced h.tail (by decide)
  change Next r s false 0 0 at hs
  have h₁ : At s f (0,1) .north := h.pose.step hs
  have ht : s.ends [false,false,false,false] :=
    Tail.keep (hs.recorded _ h.tail) (by decide)
  obtain ⟨t,hh⟩ := Play.forced ht (by decide)
  change Next s t true 0 0 at hh
  have h₂ : At t f (-1,1) .west := h₁.step hh
  have skip (z : Point) (hz : t.hit z) : f.pos z∉stepSites (stairs m) := by
    intro hm
    apply (open_stairs m).2 _ hm
    rcases hh.seen _ hz with hs'|he
    · rcases hs.seen _ hs' with hr|he
      · exact h.region _ hr
      rw [he,h.pose.1];unfold Allowed;decide
    rw [he,h₁.1];unfold Allowed;decide
  have empty : t.ends [] :=
    ⟨t.n,rfl,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  obtain ⟨u,hu⟩ := stroke (cs:=stairs m) h₂ empty skip (open_stairs m).1
  refine ⟨u,?_,?_,?_⟩
  · rw [hu.time,hh.time,hs.time,(price m).1];omega
  · rw [hu.gain,hh.gain,hs.gain,(price m).1];omega
  rw [hu.bill,hh.bill,hs.bill,(price m).2];omega

theorem turnmix (k b m : Nat) (hc : budget k≤b) :
    ∃ f : FiniteState, ∃ n, f.black.Nodup ∧ f.black.length=b+m ∧
      n+11*k=8*b+2*m+8 ∧ reach f.toState n+7*k=6*b+2*m+7 ∧
      3*reach f.toState n=2*n+2*(b+m)+k+5 ∧
      ∀ z∈f.black, Seen f.toState n z := by
  obtain ⟨z,g,hz,hb⟩ := untucked k
  obtain ⟨r,f,hr,he,_⟩ := hz.walk (b-budget k)
  have hi : r.cost=b := by omega
  obtain ⟨u,ht,hv,hu⟩ := depart hr m
  have hn := hr.clock
  have hs := hr.tally
  refine ⟨u.seed,u.n,u.clean,show u.cost=b+m by omega,by omega,?_,?_,u.used⟩
  · change u.size+7*k=6*b+2*m+7
    omega
  change 3*u.size=2*u.n+2*(b+m)+k+5
  omega

theorem mixed (k m : Nat) (hk : 0<k) :
    ∃ f : FiniteState, f.black.Nodup ∧ f.black.length=k+m ∧
      reach f.toState (8*k+2*m+8)=6*k+2*m+7 ∧
      ∀ z∈f.black, Seen f.toState (8*k+2*m+8) z := by
  obtain ⟨f,n,hd,hb,hn,hv,_,hu⟩ := turnmix 0 k m (show 1≤k from hk)
  have he : 8*k+2*m+8=n := by omega
  rw [he]
  exact ⟨f,hd,hb,by omega,hu⟩

#print axioms clean
#print axioms open_stairs
#print axioms depart
#print axioms turnmix
#print axioms mixed
end LangtonsAnt.Oblique.Clock.Snow.Ratchet.Harbor
