import BasinFlumeTurn

/-!
# What an intervening black at a shared junction buys

If its predecessor is the low's second high query, then
that second high has both lower legs. It must be white;
the high four steps earlier was black, hence that high
already had an earlier white visit. No time at or beyond
n+2 is needed for these three peaks.
-/
namespace LangtonsAnt.Basin.Flume
open Grid Gulf Cone Cape Pier Jetty Buoy Quay

variable {s : State} {q : Bool} {x y z A B C r : Int} {i j t k m n : Nat}

def Additional (s : State) (q : Bool) (x y : Int) (i n : Nat) :=
  ∃ k, k<n+2 ∧ k≠i-2 ∧ k≠i+2 ∧ Touch s q (x+1) (y+1) k

theorem raised (a : Post s q x y n) (p : Turn s q x y i) (u : i<n)
    (g : if q then Weir.L s q x y (i+2) else Weir.R s q x y (i+2)) :
    Additional s q x y i n := by
  obtain ⟨l,b,e⟩ := Weir.return_loop p
  obtain ⟨_,_,r,h,_⟩ := Weir.legs p
  have d := Weir.route a.mark b (b.pos (by have := a.low.side;omega))
  have at2 : readColor s (i+2)=false := by
    have u : Weir.L s q x y (i+2) ∧ Weir.R s q x y (i+2) := by
      cases q
      · exact ⟨h,g⟩
      exact ⟨g,r⟩
    cases t : readColor s (i+2)
    · rfl
    rw [t] at d
    rcases d with ⟨_,z⟩|⟨z,_⟩
    · exact False.elim (z u.2)
    exact False.elim (z u.1)
  have black : readColor s (i-2)=true := by
    cases t : readColor s (i-2)
    · exact False.elim (e ⟨t,at2⟩)
    rfl
  have st : Pier.Hit s q (x+1) y (i-2) true := ⟨l,black⟩
  obtain ⟨j,lo,jp⟩ := st.fresh (fun _ h => a.low.clear _ (by omega))
  have := jp.diff st
  exact ⟨j,by omega,by omega,by omega,jp.here⟩

theorem middle (a : Post s q x y n) (h : Pier.Hit s q x y i false)
    (g : Pier.Hit s q x y j false) (v : i≤n) (w : j≤n) (ne : i≠j) :
    ∃ k, 0<k ∧ k≤n ∧ k≠i ∧ Touch s q x (y+1) k ∧ North s q x y k ∧ Right s q x y k := by
  by_cases e : i<j
  · obtain ⟨k,lo,hi,p⟩ := h.between g e
    exact ⟨k,by omega,by omega,by omega,p.here,a.black p (by omega)⟩
  obtain ⟨k,lo,hi,p⟩ := g.between h (by omega)
  exact ⟨k,by omega,by omega,by omega,p.here,a.black p (by omega)⟩

theorem right (a : Post s false x y n) (b : Post s false (x+1) (y-1) n)
    (p : Turn s false x y i) (g : Turn s false (x+1) (y-1) j)
    (u : i<n) (v : j<n) : Additional s false x y i n := by
  have := p.time
  have := g.time
  have ij : arm false i≠leg false j := by
    intro e
    have w : West s false (x+1) (y-1) (arm false i) := by
      unfold West
      rw [show x+1-1=x by omega,show y-1+1=y by omega,show leg false (arm false i)=i by simp [arm,leg];omega]
      exact p.low
    have l : South s false (x+1) (y-1) (leg false j) := g.low
    rw [e] at w
    rcases b.white g.up with ⟨_,r⟩|⟨t,_⟩
    · exact w.no_right r
    exact l.no_north t
  obtain ⟨k,l,h,z,hk,f,_⟩ := middle b p.east g.up (by simp [arm];omega) (by simp [leg];omega) ij
  simp only [arm,ite_false,Bool.false_eq_true] at z
  unfold North at f
  rw [show y-1+2=y+1 by omega] at f
  by_cases e : k-1=i+2
  · apply raised a p u
    change Touch s false (x+1) y (i+2+1)
    rw [show i+2+1=k by omega,show y=y-1+1 by omega]
    exact hk
  exact ⟨k-1,by omega,by omega,e,f⟩

theorem left (a : Post s true x y n)
    (p : Turn s true x y i) (g : Turn s true (x-1) (y+1) j)
    (u : i<n) (v : j<n) : Additional s true x y i n := by
  have := p.time
  have := g.time
  have ge : Pier.Hit s true x y (arm true j) false := by
    have t := g.east
    rw [show x-1+1=x by omega,show y+1-1=y by omega] at t
    exact t
  have ij : leg true i≠arm true j := by
    intro e
    have l : South s true x y (leg true i) := by
      unfold South
      rw [show arm true (leg true i)=i by simp [arm,leg];omega]
      exact p.low
    have w : West s true x y (arm true j) := by
      unfold West
      rw [show leg true (arm true j)=j by simp [arm,leg]]
      exact g.low
    rw [e] at l
    rcases a.white ge with ⟨_,r⟩|⟨t,_⟩
    · exact w.no_right r
    exact l.no_north t
  obtain ⟨k,l,h,z,hk,_,f⟩ := middle a p.up ge (by simp [leg];omega) (by simp [arm];omega) ij
  simp only [leg,ite_true] at z
  by_cases e : k-1=i+2
  · apply raised a p u
    change Touch s true x (y+1) (i+2+1)
    rw [show i+2+1=k by omega]
    exact hk
  exact ⟨k-1,by omega,by omega,e,f⟩

end LangtonsAnt.Basin.Flume
