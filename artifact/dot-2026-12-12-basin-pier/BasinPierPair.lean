import BasinPierFilm

/-!
# Full pairing at two adjacent wall contacts

Each of the two exterior neighbors of the intervening junction
is hit at least twice. A trailing black visit would require a
third hit of each; the proof does not require such a visit.
-/
namespace LangtonsAnt.Basin.Pier
open Grid Cone Cape

def Twice (s : State) (q : Bool) (x y : Int) : Prop :=
  ∃ a b, a≠b ∧ Touch s q x y a ∧ Touch s q x y b

def Thrice (s : State) (q : Bool) (x y : Int) : Prop :=
  ∃ a b c, a≠b ∧ a≠c ∧ b≠c ∧ Touch s q x y a ∧ Touch s q x y b ∧ Touch s q x y c

variable {s : State} {q : Bool} {x y : Int} {i j k n : Nat}

theorem Exposed.paired (e : Exposed s q x y) :
    At s q x y ∧ At s q (x-1) (y+1) ↔ ∃ i k j, Film s q x y i k j := by
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨u,i,hi,ha⟩ := e.south a
    obtain ⟨_,j,hj,hb⟩ := e.west b
    have ne : i≠j := by
      intro h
      subst j
      exact (u.ports hi.here).2 ⟨ha,hb⟩
    by_cases h : i<j
    · obtain ⟨k,f⟩ := u.film hi hj h
      exact ⟨i,k,j,f⟩
    obtain ⟨k,f⟩ := u.film hj hi (by omega)
    exact ⟨j,k,i,f⟩
  rintro ⟨_,_,_,f⟩
  rcases f.cross with ⟨a,b⟩|⟨b,a⟩ <;> exact ⟨⟨_,a⟩,⟨_,b⟩⟩

theorem Film.high (f : Film s q x y i k j) (h : Station s q x y) :
    (∃ a, Hit s q x y a false ∧ North s q x y a) ∧
    (∃ b, Hit s q x y b false ∧ Right s q x y b) := by
  have u := (f.white i).mpr (.inl rfl)
  have v := (f.white j).mpr (.inr rfl)
  rcases h.white u with ⟨a,b⟩|⟨a,b⟩ <;> rcases h.white v with ⟨c,d⟩|⟨c,d⟩
  · have := h.unique_south u v a c;have := f.ordered;omega
  · exact ⟨⟨_,v,c⟩,⟨_,u,b⟩⟩
  · exact ⟨⟨_,u,a⟩,⟨_,v,d⟩⟩
  have := h.unique_west u v b d
  have := f.ordered
  omega

theorem Film.exterior (f : Film s q x y i k j) (h : Station s q x y) :
    Twice s q x (y+2) ∧ Twice s q (x+1) (y+1) := by
  obtain ⟨⟨a,p,u⟩,⟨b,r,v⟩⟩ := f.high h
  have c := (f.black k (Nat.le_of_lt f.ordered.2)).mpr rfl
  have := p.diff c
  have := r.diff c
  have := p.here.pos h.side
  have := r.here.pos h.side
  have := c.here.pos h.side
  refine ⟨⟨arm q a,arm q k,?_,u,f.via.1⟩,⟨leg q b,leg q k,?_,v,f.via.2⟩⟩ <;>
    cases q <;> simp [arm,leg] <;> omega

theorem Film.trailing (f : Film s q x y i k j) (h : Station s q x y)
    (he : j<n) (hp : Touch s q x (y+1) n) :
    Thrice s q x (y+2) ∧ Thrice s q (x+1) (y+1) := by
  have t : Hit s q x y n true := by
    refine ⟨hp,?_⟩
    cases hc : readColor s n
    · have := (f.white n).mp ⟨hp,hc⟩
      have := f.ordered
      omega
    rfl
  obtain ⟨⟨a,p,u⟩,⟨b,r,v⟩⟩ := f.high h
  have c := (f.black k (Nat.le_of_lt f.ordered.2)).mpr rfl
  have := f.ordered
  have := p.diff c
  have := r.diff c
  have := p.diff t
  have := r.diff t
  have := p.here.pos h.side
  have := r.here.pos h.side
  have := c.here.pos h.side
  have := t.here.pos h.side
  refine ⟨⟨arm q a,arm q k,arm q n,?_,?_,?_,u,f.via.1,(h.black t).1⟩,
    ⟨leg q b,leg q k,leg q n,?_,?_,?_,v,f.via.2,(h.black t).2⟩⟩ <;>
    cases q <;> simp [arm,leg] <;> omega

end LangtonsAnt.Basin.Pier
