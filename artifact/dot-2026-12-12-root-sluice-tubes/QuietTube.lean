import QuietTubeClock

/-!
# A persistent black pair over a finite time interval

Both fixed points stay black through slots t+1,…,t+4D.
One of them also stays black for the preceding four snapshots,
and one for the following four. The two extensions need not be
at the same point. There is no future-return assumption.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.Tubes
open Loans (Cross Fresh Pair Outstanding)
open BoardTrace (coord)

def Lit (s : State) (p : Point) (a z : Nat) :=
  ∀ m, a<m → m≤z → (run s m).board p=true

structure Tube (s : State) (b : Bool) (X : Int) (n D t : Nat) (p q : Point) : Prop where
  distinct : p≠q
  left : coord b p=X
  right : coord b q=X
  same : checkerSign p=checkerSign q
  room : 4≤t
  low : n≤t+2*D+1
  high : t+2*D≤n+1
  prior : Lit s p (t-4) t ∨ Lit s q (t-4) t
  first : Lit s p t (t+4*D)
  second : Lit s q t (t+4*D)
  after : Lit s p (t+4*D) (t+4*D+4) ∨ Lit s q (t+4*D) (t+4*D+4)

variable {s : State} {b : Bool} {X : Int} {n i k t D U a z : Nat} {p q : Point}

theorem slice (h : Lit s p a z) (hl : a≤t) (hu : U≤z) : Lit s p t U :=
  fun m hm he => h m (by omega) (by omega)

theorem through (hx : Cross s b X n) (hi : Outstanding s n i)
    (hp : coord b (run s i).pos=X) (hc : Clock n (Loans.depth s b X n) i t)
    (hu : U≤t+4*Loans.depth s b X n ∨
      (U≤t+4*Loans.depth s b X n+4 ∧
       (run s (t+4*Loans.depth s b X n)).pos≠(run s i).pos)) :
    Lit s (run s i).pos i U := by
  intro m hm hU
  have he : Exposed s i (m-i-1) := by
    refine ⟨hi.2.1,?_⟩
    intro j hj hv hh
    by_cases hn : j<n
    · exact hi.2.2 j hj hn hh
    by_cases hz : j=n
    · exact Loans.remote hx hp (hz ▸ hh)
    have ht := first hc hp hi.1 (by omega : n<j) hh
    rcases hu with h|⟨h,hn⟩
    · omega
    have hd := Lag.multiples hh.symm (by omega : i≤j)
    have := hc.2.1
    exact hn (by rwa [←show j=t+4*Loans.depth s b X n by omega])
  have hb := stays he
  rwa [show i+(m-i-1)+1=m by omega] at hb

theorem assemble (hx : Cross s b X n) (hp : Pair s b X i k)
    (hi : Outstanding s n i) (hk : Outstanding s n k) :
    ∃ t, Tube s b X n (Loans.depth s b X n) t (run s i).pos (run s k).pos := by
  obtain ⟨t,ht,h₁,h₂,ho⟩ := clock hp hi.1 hk.1
  have a := through hx hi hp.left h₁ (Or.inl (Nat.le_refl _))
  have c := through hx hk hp.right h₂ (Or.inl (Nat.le_refl _))
  refine ⟨t,hp.distinct,hp.left,hp.right,hp.checker,ht,h₁.2.2.1,h₁.2.2.2,?_,
    slice a h₁.1 (Nat.le_refl _),slice c h₂.1 (Nat.le_refl _),?_⟩
  · rcases ho with h|h
    · exact Or.inl (slice a (by omega) (by omega))
    · exact Or.inr (slice c (by omega) (by omega))
  · by_cases he : (run s (t+4*Loans.depth s b X n)).pos=(run s i).pos
    · have hh := through hx hk hp.right h₂ (Or.inr ⟨Nat.le_refl _,by rw [he];exact hp.distinct⟩)
      exact Or.inr (slice hh (Nat.le_trans h₂.1 (Nat.le_add_right _ _)) (Nat.le_refl _))
    have hh := through hx hi hp.left h₁ (Or.inr ⟨Nat.le_refl _,he⟩)
    exact Or.inl (slice hh (Nat.le_trans h₁.1 (Nat.le_add_right _ _)) (Nat.le_refl _))

theorem tube (hf : Fresh s b X) (hx : Cross s b X n) :
    ∃ t p q, Tube s b X n (Loans.depth s b X n) t p q := by
  obtain ⟨i,k,hp,hi,hk⟩ := Loans.pair hf hx
  obtain ⟨t,ht⟩ := assemble hx hp hi hk
  exact ⟨t,_,_,ht⟩

end LangtonsAnt.BlackCountBound.Sluice.Tubes
