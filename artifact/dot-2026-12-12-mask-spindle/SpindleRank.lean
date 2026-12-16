import SpindleWalk

/-!
# A finite descending-rank certificate, complete for absence of arbitrary loops
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle

open Corner.Tip

def Falls (f : Nat → Option Nat) (rank : Nat → Nat) :=
  ∀ r z, f r=some z → rank z<rank r

def Closed (f : Nat → Option Nat) (C : Nat) :=
  ∀ r z, f r=some z → r<C ∧ z<C

def life (f : Nat → Option Nat) : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,r => match f r with
    | none => 0
    | some z => life f n z+1

variable {f : Nat → Option Nat} {x rank : Nat → Nat} {r z n C : Nat}

theorem Falls.no_path (h : Falls f rank) (hx : Path f x) : False := by
  have hh (i : Nat) : rank (x i)+i≤rank (x 0) := by
    induction i with
    | zero => exact Nat.le_refl _
    | succ i ih =>
      have := h _ _ (hx i)
      omega
  have := hh (rank (x 0)+1)
  omega

theorem walk_next (f : Nat → Option Nat) (r n : Nat) :
    walk f r (n+1)=(f r).bind fun z => walk f z n := by
  rw [Nat.add_comm,split_walk];rfl

theorem cut (h : walk f r n=none) :
    life f n r<n ∧ life f (n+1) r=life f n r := by
  induction n generalizing r with
  | zero => contradiction
  | succ n ih =>
    rw [walk_next] at h
    cases he : f r with
    | none => rw [life,life,he];simp
    | some z =>
      rw [he,Option.bind_some] at h
      obtain ⟨hl,hs⟩ := ih h
      rw [life,life,he]
      change life f n z+1<n+1 ∧ life f (n+1) z+1=life f n z+1
      omega

theorem reaches_loop (hf : Closed f C) (hc : 0<C) (h : walk f r C=some z) :
    ∃ i k, 0<k ∧ walk f i k=some i := by
  let x (i : Nat) := (walk f r i).getD 0
  have hw (i : Nat) (hi : i≤C) : walk f r i=some (x i) := by
    obtain ⟨y,hy⟩ := before h hi
    unfold x;rw [hy];rfl
  have he (i : Nat) (hi : i<C) : f (x i)=some (x (i+1)) := by
    have hx := hw (i+1) hi
    rwa [walk,hw i (by omega),Option.bind_some] at hx
  have hb (i : Nat) (hi : i≤C) : x i<C := by
    cases i with
    | zero => exact (hf _ _ (he _ hc)).1
    | succ i => exact (hf _ _ (he i hi)).2
  obtain ⟨i,j,hij,hj,heq⟩ := repeat_index hb
  refine ⟨x i,j-i,by omega,?_⟩
  have hs := split_walk f r i (j-i)
  rw [Nat.add_sub_of_le (by omega),hw j hj,hw i (by omega),Option.bind_some,←heq] at hs
  exact hs.symm

theorem rank_iff (hf : Closed f C) (hc : 0<C) :
    (¬∃ i k, 0<k ∧ walk f i k=some i) ↔
      Falls f (life f C) ∧ ∀ r, life f C r<C := by
  constructor
  · intro h
    have hh (r : Nat) : walk f r C=none := by
      cases he : walk f r C with
      | none => rfl
      | some z => exact (h (reaches_loop hf hc he)).elim
    refine ⟨fun r z he => ?_,fun r => (cut (hh r)).1⟩
    rw [←(cut (hh r)).2,life,he]
    exact Nat.lt_succ_self _
  rintro ⟨h,_⟩ ⟨i,k,hk,he⟩
  obtain ⟨x,hx,_⟩ := of_loop hk he
  exact h.no_path hx

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Falls.no_path
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.walk_next
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.cut
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.reaches_loop
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.rank_iff
