import ChartSplit

/-!
# After removing the chosen outgoing edges the finite graph is a forest
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Chart

def trim (f : Nat → Option Nat) (C z : Nat) :=
  if pivot f C z then none else f z

def depth (f : Nat → Option Nat) (C : Nat) := life (trim f C) C

def tip (f : Nat → Option Nat) (C z : Nat) := (walk f z (depth f C z)).getD z

variable {f : Nat → Option Nat} {C z y : Nat}

theorem untrim (he : trim f C z=some y) : pivot f C z=false ∧ f z=some y := by
  unfold trim at he
  split at he
  · contradiction
  next hn => exact ⟨Bool.eq_false_iff.mpr hn,he⟩

theorem acyclic (hf : Closed f C) :
    ¬∃ i k, 0<k ∧ walk (trim f C) i k=some i := by
  rintro ⟨i,k,hk,he⟩
  obtain ⟨x,hx,rfl⟩ := of_loop hk he
  have ht : Path f x := fun n => (untrim (hx n)).2
  have hu := follows_walk hx k
  rw [he] at hu
  obtain ⟨j,hj⟩ := shorten hk ((follows_walk ht k).trans hu.symm)
  obtain ⟨n,_,y,hy,hh⟩ := least hj
  rw [follows_walk ht] at hy
  obtain rfl := Option.some.inj hy
  exact Bool.noConfusion (((untrim (hx n)).1.symm).trans ((head_iff hf).mpr ⟨j,hh⟩))

theorem finite (hf : Closed f C) (hc : 0<C) (z : Nat) :
    walk (trim f C) z C=none := by
  have ht : Closed (trim f C) C := fun _ _ he => hf _ _ (untrim he).2
  cases he : walk (trim f C) z C with
  | none => rfl
  | some y => exact (acyclic hf (reaches_loop ht hc he)).elim

theorem measure (hf : Closed f C) (hc : 0<C) (z : Nat) :
    depth f C z<C ∧ depth f C z=match trim f C z with
      | none => 0
      | some y => depth f C y+1 := by
  obtain ⟨ht,he⟩ := cut (finite hf hc z)
  exact ⟨ht,he.symm.trans (life.eq_2 _ _ _)⟩

theorem arrives (hf : Closed f C) (hc : 0<C) (z : Nat) :
    walk f z (depth f C z)=some (tip f C z) ∧ trim f C (tip f C z)=none := by
  suffices hh : ∀ n w, depth f C w=n → ∃ y, walk f w n=some y ∧ trim f C y=none by
    obtain ⟨y,he,ht⟩ := hh _ z rfl
    unfold tip
    rw [he]
    exact ⟨rfl,ht⟩
  intro n
  induction n with
  | zero =>
    intro w hw
    refine ⟨w,rfl,?_⟩
    have hm := (measure hf hc w).2
    cases he : trim f C w with
    | none => rfl
    | some y => simp [he,hw] at hm
  | succ n ih =>
    intro w hw
    have hm := (measure hf hc w).2
    cases he : trim f C w with
    | none => simp [he,hw] at hm
    | some u =>
      simp only [he,hw,Nat.succ.injEq] at hm
      obtain ⟨y,hy,ht⟩ := ih u hm.symm
      exact ⟨y,by rw [walk_next,(untrim he).2,Option.bind_some,hy],ht⟩

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Chart

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Chart.untrim
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Chart.acyclic
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Chart.finite
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Chart.measure
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Chart.arrives
