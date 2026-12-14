import PaletteCount

/-!
# Snapshot obstruction with clipped diagonal weights

No band hypothesis is used. Every earlier rejected passage forces
a separated pair in the two endpoint boards (including the two head
positions). Distant western cells keep only their y-coordinate in
the lower score, and distant eastern cells in the upper score.
-/
namespace LangtonsAnt.Palette
open TraceHull
set_option maxHeartbeats 0

variable {s t : State} {X : Int} {n N : Nat} {ps : List Point}

def lower (X : Int) (p : Point) := max p.1 (X-6) + p.2
def upper (X : Int) (p : Point) := min p.1 (X+17) + p.2

/-- This observation can be made well after the crossing, even if the
head has retreated behind the entire window. -/
theorem Separated.envelope (h : Separated s n X) (hn : n≤N) :
    ∃ l r : Point, Mark s (run s N) l ∧ Mark s (run s N) r ∧
      l.1≤X+11 ∧ X≤r.1 ∧ lower X l+14≤upper X r := by
  obtain ⟨i,hi,j,hj,a,b,c,d,g⟩ := h
  obtain ⟨k,_,u,v,kl⟩ := orthant s N i (by omega) .south
  obtain ⟨m,_,x,y,mr⟩ := northeast s N j (by omega)
  simp only [rotatePoint] at u v
  refine ⟨_,_,kl,mr,by omega,by omega,?_⟩
  unfold weight at g
  unfold lower upper
  omega

def snap (s t : State) (ps : List Point) := s.pos::t.pos::ps

/-- A cover can contain extras or duplicates. It need not tell us any
of the intermediate positions or the order or number of their visits. -/
def Changes (s t : State) (ps : List Point) : Prop :=
  ∀ p, s.board p≠t.board p → p∈ps

theorem Changes.mem (h : Changes s t ps) {p : Point} (m : Mark s t p) :
    p ∈ snap s t ps := by
  rcases m with a|a|a
  · simp [snap,a]
  · simp [snap,a]
  · simp [snap,h _ a]

def Narrow (X : Int) (ps : List Point) : Prop :=
  ∀ l∈ps, l.1≤X+11 → ∀ r∈ps, X≤r.1 → upper X r<lower X l+14

theorem Road.not_narrow (h : Road s n X) (hn : n≤N)
    (reach : X+17≤(run s n).pos.1) (hs : Changes s (run s N) ps) :
    ¬Narrow X (snap s (run s N) ps) := by
  obtain ⟨l,r,m,k,a,b,g⟩ := (h X (by omega) reach).envelope hn
  intro narrow
  have h := narrow l (hs.mem m) a r (hs.mem k) b
  omega

def lowest (X : Int) (a : Int) : List Point → Int
  | [] => a
  | p::l => if p.1≤X+11 then min (lower X p) (lowest X a l) else lowest X a l

private theorem lowest_spec {a : Int} :
    lowest X a ps≤a ∧
    (∀ p∈ps, p.1≤X+11 → lowest X a ps≤lower X p) ∧
    (lowest X a ps=a ∨ ∃ p∈ps, p.1≤X+11 ∧ lowest X a ps=lower X p) := by
  induction ps with
  | nil => simp [lowest]
  | cons p l ih =>
    obtain ⟨la,known,occ⟩ := ih
    by_cases le : p.1≤X+11
    · rw [lowest,ite_eq_left le]
      refine ⟨by omega,?_,?_⟩
      · intro u hu e
        rcases List.mem_cons.mp hu with eq|old
        · subst u;omega
        have h := known u old e
        omega
      by_cases z : lower X p≤lowest X a l
      · exact Or.inr ⟨p,by simp,le,by omega⟩
      rcases occ with h|⟨u,hu,b,e⟩
      · exact Or.inl (by omega)
      exact Or.inr ⟨u,List.mem_cons_of_mem _ hu,b,by omega⟩
    · rw [lowest,ite_eq_right le]
      refine ⟨la,?_,?_⟩
      · intro u hu e
        rcases List.mem_cons.mp hu with eq|old
        · subst u;contradiction
        exact known u old e
      rcases occ with h|⟨u,hu,b,e⟩
      · exact Or.inl h
      exact Or.inr ⟨u,List.mem_cons_of_mem _ hu,b,e⟩

/-- Two linear scans, no orbit replay and no pairwise product. -/
def scan (s t : State) (X : Int) (ps : List Point) : Bool :=
  let qs := snap s t ps
  let z := lowest X (lower X s.pos) qs
  qs.all fun p => decide (p.1<X ∨ upper X p<z+14)

theorem scan_exact (start : s.pos.1≤X+11) :
    scan s t X ps=true ↔ Narrow X (snap s t ps) := by
  have h := lowest_spec (X:=X) (ps:=snap s t ps) (a:=lower X s.pos)
  unfold scan
  rw [List.all_eq_true]
  constructor
  · intro pass l hl left r hr right
    have e := of_decide_eq_true (pass r hr)
    have b := h.2.1 l hl left
    omega
  · intro nt p hp
    apply decide_eq_true
    by_cases e : p.1<X
    · exact Or.inl e
    right
    rcases h.2.2 with v|⟨l,hl,b,u⟩
    · rw [v]
      exact nt s.pos (by simp [snap]) start p hp (by omega)
    rw [u]
    exact nt l hl b p hp (by omega)

theorem Road.scan_fails (h : Road s n X) (hn : n≤N)
    (start : s.pos.1<X-5) (reach : X+17≤(run s n).pos.1)
    (hs : Changes s (run s N) ps) :
    scan s (run s N) X ps=false := by
  cases e : scan s (run s N) X ps
  · rfl
  exact (h.not_narrow hn reach hs ((scan_exact (by omega)).mp e)).elim

#print axioms Separated.envelope
#print axioms scan_exact
#print axioms Road.scan_fails
end LangtonsAnt.Palette
