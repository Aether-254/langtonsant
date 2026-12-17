import BasinFlumeLedge

/-!
# A junction with two temporarily single-use low ports

A black read through n cannot connect the two low ports.
It has a preceding white at the same site; the latter already
used one of the two lows by time n+1.
-/
namespace LangtonsAnt.Basin.Flume
open Grid Gulf Cone Cape Pier Jetty Buoy Quay

variable {s : State} {q : Bool} {x y z A B C r : Int} {i j t k m n : Nat}

structure Post (s : State) (q : Bool) (x y : Int) (n : Nat) : Prop where
  low : Ledge s q x y n
  west : Ledge s q (x-1) (y+1) n
  mark : Mark s q x y

theorem Post.white (a : Post s q x y n) (p : Pier.Hit s q x y i false) :
    (South s q x y i ∧ Right s q x y i) ∨ (North s q x y i ∧ West s q x y i) := by
  have u := Pier.route a.mark p.here (p.here.pos a.low.side)
  rwa [p.color] at u

theorem Post.black (a : Post s q x y n) (p : Pier.Hit s q x y i true) (v : i≤n) :
    North s q x y i ∧ Right s q x y i := by
  have t := p.here.pos a.low.side
  have d := Pier.route a.mark p.here t
  rw [p.color] at d
  rcases d with ⟨u,w⟩|b
  · obtain ⟨j,h,g⟩ := p.fresh a.low.clear
    have := g.diff p
    have := g.here.pos a.low.side
    rcases a.white g with ⟨l,_⟩|⟨_,l⟩
    · have e := a.low.once u (by cases q <;> simp [arm] <;> omega) l
        (by cases q <;> simp [arm] <;> omega)
      cases q <;> simp [arm] at e <;> omega
    have e := a.west.once w (by cases q <;> simp [leg] <;> omega) l
      (by cases q <;> simp [leg] <;> omega)
    cases q <;> simp [leg] at e <;> omega
  exact b

theorem Post.localWhite (a : Post s q x y n) (p : Touch s q x (y+1) i)
    (v : i≤n) (h : South s q x y i ∨ West s q x y i) : readColor s i=false := by
  cases b : readColor s i
  · rfl
  have d := a.black ⟨p,b⟩ v
  exact False.elim (h.elim (fun g => g.no_north d.1) (fun g => g.no_right d.2))

structure Shelf (s : State) (q : Bool) (A B r : Int) (n : Nat) : Prop where
  start : s.pos.1<A-1
  blank : Clear s (A-1)
  order : A≤B
  avoid : ∀ z, A-2≤z → z≤B → ∀ i, i<n+3 → ¬Touch s q z (r-z-1) i

theorem Shelf.base (a : Shelf s q A B r n) (l : A-1≤x) (h : x≤B) :
    Ledge s q x (r-x) n := by
  have := a.start
  refine ⟨by omega,fun p hp => a.blank _ (by omega),a.avoid _ (by omega) h,?_⟩
  rw [show r-x=r-(x-1)-1 by omega]
  exact a.avoid _ (by omega) (by omega)

theorem Shelf.post (a : Shelf s q A B r n) (l : A≤x) (h : x≤B) (d : Mark s q x (r-x)) :
    Post s q x (r-x) n := by
  refine ⟨a.base (by omega) h,?_,d⟩
  rw [show r-x+1=r-(x-1) by omega]
  exact a.base (by omega) (by omega)

theorem Shelf.restrict (a : Shelf s q A B r n) (l : A≤x) (e : x≤y) (h : y≤B) :
    Shelf s q x y r n := by
  have := a.start
  exact ⟨by omega,fun p hp => a.blank _ (by omega),e,
    fun _ u v => a.avoid _ (by omega) (by omega)⟩

end LangtonsAnt.Basin.Flume
