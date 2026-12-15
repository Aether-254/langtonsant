import ReserveTransit

/-!
# A precise witness for failure of closure at an exact count

An exceptional tape has a normalized minimum representative and a
complete finite list of omitted sites. Every count from the minimum
through their sum is realized; no larger count is realized.
-/
namespace LangtonsAnt.Pigment.Reserve
open Strata Ledger
set_option maxHeartbeats 0
variable {s : State} {k C d : Nat} {ps : List Point}

def Holes (s : State) (ps : List Point) :=
  ps.Nodup ∧ ∀ p, p∈ps ↔ Unseen s p

theorem holes_iff :
    ¬Room s k ↔ ∃ ps, Holes s ps ∧ ps.length<k := by
  constructor
  · intro a
    obtain ⟨m,h,u⟩ := exists_first_nat (fun m => ¬Room s m) ⟨k,a⟩
    have l : m≤k := Nat.le_of_not_lt (fun e => u k e a)
    cases m with
    | zero => exact (h ⟨[],by simp,rfl,by simp⟩).elim
    | succ m =>
      obtain ⟨qs,b,t,r⟩ := Classical.byContradiction (u m (Nat.lt_succ_self _))
      refine ⟨qs,⟨b,fun p => ⟨r p,?_⟩⟩,by omega⟩
      intro v
      apply Classical.byContradiction
      intro absent
      apply h
      refine ⟨p::qs,List.nodup_cons.mpr ⟨absent,b⟩,by simp [t],?_⟩
      intro x j
      rcases List.mem_cons.mp j with rfl|j
      · exact v
      exact r x j
  rintro ⟨ps,⟨_,e⟩,l⟩ ⟨qs,b,u,r⟩
  have w : qs⊆ps := fun p t => (e p).mpr (r p t)
  have := b.length_le_of_subset w
  omega

theorem finite_interval (a : Minimal d (readColor s)) (h : Holes s ps) :
    Exact C (readColor s) ↔ d≤C ∧ C≤d+ps.length := by
  rw [interval a]
  constructor
  · rintro ⟨l,g⟩
    exact ⟨l,Nat.le_of_not_lt (fun z => holes_iff.mpr ⟨ps,h,by omega⟩ g)⟩
  rintro ⟨l,g⟩
  exact ⟨l,smaller ⟨ps,h.1,rfl,fun p => (h.2 p).mp⟩ (by omega)⟩

theorem defect :
    ¬Closed (Exact C) ↔
      ∃ (f : FiniteState) (n : Nat) (ps : List Point),
        frame f ∧ f.black.Nodup ∧ Covered f n ∧ Holes f.toState ps ∧
        f.black.length+ps.length<C := by
  rw [filled]
  constructor
  · intro h
    apply Classical.byContradiction
    intro b
    apply h
    intro x a
    obtain ⟨d,l,m⟩ := cheapest a
    obtain ⟨f,v,u,r,rfl,n,z⟩ := min_present m
    apply (interval (s:=f.toState) m).mpr
    refine ⟨l,?_⟩
    apply Classical.byContradiction
    intro none
    obtain ⟨ps,w,t⟩ := holes_iff.mp none
    exact b ⟨f,n,ps,v,u,z,w,by omega⟩
  rintro ⟨f,n,ps,v,u,z,w,t⟩ g
  have e := g _ (show Cap C (trace f) from ⟨f,by omega,rfl⟩)
  have := ((finite_interval (visible_min v u z) w).mp e).2
  omega

theorem first_defect (h : ∃ C, ¬Closed (Exact C)) :
    ∃ (f : FiniteState) (n : Nat) (ps : List Point),
      frame f ∧ f.black.Nodup ∧ Covered f n ∧ Holes f.toState ps ∧
      ∀ C, Closed (Exact C) ↔ C≤f.black.length+ps.length := by
  obtain ⟨M,b,u⟩ := exists_first_nat (fun C => ¬Closed (Exact C)) h
  obtain ⟨f,n,ps,v,d,c,p,t⟩ := defect.mp b
  refine ⟨f,n,ps,v,d,c,p,?_⟩
  intro C
  constructor
  · intro a
    exact Nat.le_of_not_lt (fun z => defect.mpr ⟨f,n,ps,v,d,c,p,z⟩ a)
  intro l
  exact Classical.byContradiction (u C (by omega))

theorem never_translates (h : Holes s ps) (T P : Nat) (v : Point) (u : 0<P) :
    ¬HighwayFrom s T P v := by
  intro e
  obtain ⟨p,b,x⟩ := translated e u ps
  exact b ((h.2 p).mpr x)

#print axioms holes_iff
#print axioms finite_interval
#print axioms defect
#print axioms first_defect
#print axioms never_translates
end LangtonsAnt.Pigment.Reserve
