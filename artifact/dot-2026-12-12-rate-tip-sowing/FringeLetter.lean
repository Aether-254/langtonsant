import FringeOrigin

/-!
# A compressed launch letter, its actual finite seed and a perpetual coupling
-/
namespace LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe

abbrev Letter := Nat × Nat

def Bounded (m : Nat) (a : Letter) := a.1<(m+1)/2 ∧ a.2<2^area (m-1)

def address (m : Nat) (s : State) (X Y : Int) : Letter :=
  ((m-(s.pos.2-Y).toNat)/2, code m s X Y)

def sample (m : Nat) (a : Letter) := canonical m a.1 (expand m a.2)

def harvest (m : Nat) (a : Letter) := model m a.1 (expand m a.2)

def Infinite (m : Nat) (s : State) (X Y : Int) := ∀ n, Trail m false s X Y n

variable {m n j : Nat} {s t : State} {X Y A B : Int} {a : Letter}

theorem sample_legit (m : Nat) (a : Letter) : (sample m a).Legit := legit_seed _ _ _

theorem sample_start (m : Nat) (a : Letter) : Start false (sample m a).s 0 0 := by
  refine ⟨rfl,rfl,?_⟩
  intro p hp
  change 0≤p.1 at hp
  exact ite_eq_right (show ¬(p.1<0 ∧ 0≤p.2 ∧ p.2-p.1≤↑m) by omega)

theorem sample_walls (m : Nat) (a : Letter) : Walls (sample m a).s 0 0 := by
  intro p hp
  exact ite_eq_right (show ¬(p.1<0 ∧ 0≤p.2 ∧ p.2-p.1≤↑m) by omega)

theorem code_address (h : Interval m false s X Y) (hm : 0<m) :
    Bounded m (address m s X Y) ∧ s.pos=(X,Y+↑(m-2*(address m s X Y).1)) := by
  obtain ⟨i,hi,he⟩ := eastern_index h hm
  have ha : (address m s X Y).1=i := by
    simp only [address,he]
    omega
  rw [ha]
  exact ⟨⟨by rwa [ha],code_bound⟩,he⟩

theorem follow_all (h : Infinite m s X Y) (hm : 0<m) :
    Follows s (sample m (address m s X Y)).s (-X) (-Y) := by
  intro j
  have hd := (code_address (first (h 1) (by decide)) hm).2
  have hj : j≤delay m*(j+1) :=
    Nat.le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have e := mirror (h _) (by omega) hd hj
  rw [←Int.sub_eq_add_neg,←Int.sub_eq_add_neg]
  exact ⟨e.pos,e.dir⟩

theorem reseed (h : Infinite m s X Y) (hm : 0<m) :
    Infinite m (sample m (address m s X Y)).s 0 0 := by
  intro j
  have he := follow_all h hm
  have hs := sample_start m (address m s X Y)
  have hw := sample_walls m (address m s X Y)
  simpa only [←Int.sub_eq_add_neg,Int.sub_self] using transport (h j) he
    (by simpa only [←Int.sub_eq_add_neg,Int.sub_self] using hs)
    (by simpa only [←Int.sub_eq_add_neg,Int.sub_self] using hw)

theorem Follows.highway (e : Follows s t A B) {P : Nat} {w : Point} (h : HighwayFrom s 0 P w) :
    HighwayFrom t 0 P w := by
  intro j hj
  obtain ⟨hp,hd⟩ := h j hj
  rw [(e _).1,(e j).1,(e _).2,(e j).2,hp,hd]
  exact ⟨Prod.ext (by dsimp only;omega) (by dsimp only;omega),rfl⟩

end LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe

#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.sample_legit
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.sample_start
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.sample_walls
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.code_address
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.follow_all
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.reseed
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.Follows.highway
