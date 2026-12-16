import BasinPierPair

/-!
# Pressure at the high site between two full junctions

The two junctions each send two distinct incidences to a common
site. A single contact there could use both low legs. But two
such contacts and nothing else would force the same pair of legs
at both visits, impossible on a toggling board.
-/
namespace LangtonsAnt.Basin.Pier
open Grid Cone Cape

def Pair (P : Nat → Prop) := ∃ a b, a≠b ∧ P a ∧ P b

variable {s : State} {q : Bool} {x y : Int} {i j k : Nat}

theorem Film.north_pair (f : Film s q x y i k j) (h : Station s q x y) :
    Pair (fun n => Touch s q x (y+2) n ∧ Touch s q x (y+1) (leg q n)) := by
  obtain ⟨a,hp,u⟩ := (f.high h).1
  have c := (f.black k (Nat.le_of_lt f.ordered.2)).mpr rfl
  have := hp.diff c
  have := hp.here.pos h.side
  have := c.here.pos h.side
  refine ⟨arm q a,arm q k,?_,⟨u,?_⟩,⟨f.via.1,?_⟩⟩
  · cases q <;> simp [arm] <;> omega
  · rw [show leg q (arm q a)=a by cases q <;> simp [leg,arm] <;> omega];exact hp.here
  rw [show leg q (arm q k)=k by cases q <;> simp [leg,arm] <;> omega];exact c.here

theorem Film.right_pair (f : Film s q x y i k j) (h : Station s q x y) :
    Pair (fun n => Touch s q (x+1) (y+1) n ∧ Touch s q x (y+1) (arm q n)) := by
  obtain ⟨b,hp,v⟩ := (f.high h).2
  have c := (f.black k (Nat.le_of_lt f.ordered.2)).mpr rfl
  have := hp.diff c
  have := hp.here.pos h.side
  have := c.here.pos h.side
  refine ⟨leg q b,leg q k,?_,⟨v,?_⟩,⟨(h.black c).2,?_⟩⟩
  · cases q <;> simp [leg] <;> omega
  · rw [show arm q (leg q b)=b by cases q <;> simp [leg,arm] <;> omega];exact hp.here
  rw [show arm q (leg q k)=k by cases q <;> simp [leg,arm] <;> omega];exact c.here

theorem at_most {P : Nat → Prop}
    (e : Pair (fun n => Touch s q x y n ∧ P n)) (h : ¬Thrice s q x y) :
    ∀ m, Touch s q x y m → P m := by
  obtain ⟨a,b,ne,⟨ha,pa⟩,⟨hb,pb⟩⟩ := e
  intro m hm
  by_cases hu : a=m
  · rw [←hu];exact pa
  by_cases hv : b=m
  · rw [←hv];exact pb
  exact False.elim (h ⟨a,b,m,ne,hu,hv,ha,hb,hm⟩)

theorem wedge (hs : s.pos.1<x)
    (a : Pair (fun n => Touch s q x (y+2) n ∧ Touch s q x (y+1) (leg q n)))
    (b : Pair (fun n => Touch s q x (y+2) n ∧ Touch s q (x-1) (y+2) (arm q n))) :
    Thrice s q x (y+2) := by
  apply Classical.byContradiction
  intro hn
  have la := at_most a hn
  have lb := at_most b hn
  have impossible (u v : Nat) (hu : Touch s q x (y+2) u) (hv : Touch s q x (y+2) v)
      (lt : u<v) : False := by
    apply Gap.unique _ hu hv lt
    intro n hh
    have ha : (run s (arm q n)).pos=(run s (arm q u)).pos :=
      Eq.trans (lb n hh) (Eq.symm (lb u hu))
    have he : (run s (leg q n)).pos=(run s (leg q u)).pos :=
      Eq.trans (la n hh) (Eq.symm (la u hu))
    have h₀ : (run s n).pos=(run s u).pos := hh.trans (Eq.symm hu)
    have eq := Gap.axes h₀
    apply Gap.same_read (Touch.pos hh hs) (hu.pos hs) h₀
    · unfold Gap.across
      rw [eq]
      cases q <;> simp [arm,leg] at ha he <;> split <;> assumption
    unfold Gap.along
    rw [eq]
    cases q <;> simp [arm,leg] at ha he <;> split <;> assumption
  obtain ⟨u,v,ne,⟨p,_⟩,⟨r,_⟩⟩ := a
  by_cases hv : u<v
  · exact impossible _ _ p r hv
  exact impossible _ _ r p (by omega)

theorem triple (a : Exposed s q x y) (b : Exposed s q (x-1) (y+1))
    (u : At s q x y) (v : At s q (x-1) (y+1)) (w : At s q (x-2) (y+2)) :
    Thrice s q x (y+2) := by
  have h := (a.south u).1
  have g := (b.south v).1
  obtain ⟨_,_,_,f⟩ := a.paired.mp ⟨u,v⟩
  obtain ⟨_,_,_,t⟩ := b.paired.mp ⟨v,by
    rw [show x-1-1=x-2 by omega,show y+1+1=y+2 by omega]
    exact w⟩
  apply wedge h.side (f.north_pair h)
  have r := t.right_pair g
  rwa [show x-1+1=x by omega,show y+1+1=y+2 by omega] at r

end LangtonsAnt.Basin.Pier
