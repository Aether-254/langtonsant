import BasinSplicePulse

/-!
# From a timetable to an infinite physical orbit

The frontier condition restricts only columns at the current x
or farther east. At the six-move event two sites immediately west
are needed as well; the preceding two-move column clears both.
-/
namespace LangtonsAnt.Basin.Splice

def ink (m : Nat) (p : Point) :=
  decide (0≤p.1 ∧ event m p.1.toNat=false ∧ p.2=height m p.1.toNat-1)

def seed (m : Nat) : State := ⟨ink m,(0,0),.east⟩

structure Entry (m j : Nat) (s : State) (t : Nat) : Prop where
  pos : (run s t).pos=((j:Int),height m j)
  heading : (run s t).dir=.east
  clear : ∀ p : Point, j≤p.1 → (run s t).board p=ink m p
  edge : event m j=true →
    (run s t).board ((j:Int)-1,height m j-1)=false ∧
    (run s t).board ((j:Int)-1,height m j)=false

def lift (m j : Nat) : Int := if event m j then 1 else -1

variable {s : State} {t m j : Nat}

theorem initial (m : Nat) : Entry m 0 (seed m) 0 := by
  refine ⟨rfl,rfl,fun _ _ => rfl,?_⟩
  intro _
  simp [seed,ink]

theorem Entry.site (h : Entry m j s t) (y : Int) :
    view (run s t).board j (height m j) (0,y) =
      decide (event m j=false ∧ y= -1) := by
  simp [view,vec,h.clear,ink,Int.sub_eq_add_neg]

theorem Entry.pass (h : Entry m j s t) (hm : 2≤m) :
    Moved s t j (height m j) (duration m j) (lift m j) ∧
    Entry m (j+1) s (t+duration m j) := by
  have hh : Moved s t j (height m j) (duration m j) (lift m j) ∧
      (event m (j+1)=true →
        (run s (t+duration m j)).board ((j:Int),height m (j+1)-1)=false ∧
        (run s (t+duration m j)).board ((j:Int),height m (j+1))=false) := by
    cases he : event m j with
    | true =>
      obtain ⟨hb,hl⟩ := h.edge he
      have hr := pulse h.pos h.heading (by simp [h.site]) (by simp [h.site,he])
        (by simpa [view,vec,Int.sub_eq_add_neg] using hb)
        (by simpa [view,vec,Int.sub_eq_add_neg] using hl) (by simp [h.site])
      simpa [duration,lift,he,next hm he] using hr
    | false =>
      obtain ⟨hr,ha,hb⟩ := descend h.pos h.heading (by simp [h.site]) (by simp [h.site,he])
        (by simp [h.site])
      simp only [duration,lift,he,Bool.false_eq_true,ite_false,low he]
      exact ⟨hr,fun _ => ⟨by rw [show height m j-1-1=height m j-2 by omega];exact hb,ha⟩⟩
  obtain ⟨hr,hb⟩ := hh
  refine ⟨hr,hr.pos,hr.heading,?_,?_⟩
  · intro p hp
    rw [hr.frame (interval m j).2 (by omega),h.clear _ (by omega)]
  · simpa using hb

theorem entry (hm : 2≤m) (j : Nat) : Entry m j (seed m) (clock m j) := by
  induction j with
  | zero => exact initial m
  | succ j ih => exact (ih.pass hm).2

theorem pose (hm : 2≤m) (j : Nat) : Moved (seed m) (clock m j) j (height m j)
    (duration m j) (lift m j) := ((entry hm j).pass hm).1

theorem moves (hm : 2≤m) : HighwayFrom (seed m) 0 (period m) (drift m) := by
  intro n _
  obtain ⟨j,r,hr,rfl⟩ := cover m n
  have hr' : r<duration m (j+m) := by simpa only [duration,again] using hr
  obtain ⟨h₁,d₁⟩ := (pose hm j).trace r hr
  obtain ⟨h₂,d₂⟩ := (pose hm (j+m)).trace r hr'
  rw [show clock m j+r+period m=clock m (j+m)+r by rw [beat hm];omega,h₁,h₂,d₁,d₂]
  refine ⟨Prod.ext ?_ ?_,rfl⟩ <;> simp only [vec,drift,shift hm,Int.natCast_add] <;> omega

end LangtonsAnt.Basin.Splice
