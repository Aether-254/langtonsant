import QuietExcursion

/-!
# Fixed return phases and permanently crossed stripes

For a Pale orbit unbounded in one signed coordinate, *each*
sufficiently distant stripe on that side admits one residue
with pairs of arbitrarily late and deep excursions. A single
residue need not serve different stripes. In contrast, if the
coordinate tends to signed infinity, the crosses freeze into
permanent pairs on every sufficiently distant stripe.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.Loans
open Scars (Scar Pale)
open BoardTrace (coord)

def Bracket (s : State) (b : Bool) (X : Int) (r A : Nat) :=
  ∃ n i k j l, Returns s b X n i k j l ∧ i%4=r ∧
    A<i ∧ A<k ∧ A<depth s b X n

def Repeats (s : State) (b : Bool) (X : Int) :=
  ∃ r<4, ∀ A, Bracket s b X r A

variable {s : State} {b up : Bool} {X : Int} {r A B : Nat}

theorem weaken (h : Bracket s b X r A) (hb : B≤A) : Bracket s b X r B := by
  obtain ⟨n,i,k,j,l,hr,he,hi,hk,hd⟩ := h
  exact ⟨n,i,k,j,l,hr,he,by omega,by omega,by omega⟩

theorem residue (h : Pale s) (hu : High s b up)
    (hf : Fresh s b X) (hx : axis s b up 0<sign up X) : Repeats s b X := by
  apply Classical.byContradiction
  intro hn
  have he : ∀ r∈List.range 4, ∃ A, ¬Bracket s b X r A := by
    intro r hr
    apply Classical.byContradiction
    intro hb
    exact hn ⟨r,List.mem_range.mp hr,fun A => Classical.byContradiction fun ht => hb ⟨A,ht⟩⟩
  obtain ⟨T,ht⟩ := Scars.uniform _ _ he
  obtain ⟨n,i,k,j,l,hr,hi,hk,hd⟩ := excursion h hu hf hx T T
  obtain ⟨A,ha,hb⟩ := ht (i%4) (List.mem_range.mpr (by omega))
  exact hb (weaken ⟨n,i,k,j,l,hr,rfl,hi,hk,hd⟩ ha)

theorem fixed_misses (h : Repeats s b X) :
    ∃ r<4, ∀ A W, ∃ j l, Pair s b X j l ∧ j%4=r ∧ l%4=r ∧
      A<j ∧ A<l ∧ cacheMissBit s W j=true ∧ cacheMissBit s W l=true := by
  obtain ⟨r,hr,ht⟩ := h
  refine ⟨r,hr,?_⟩
  intro A W
  obtain ⟨n,i,k,j,l,hp,he,hi,hk,hd⟩ := ht (A+W)
  have := hp.first.1
  have := hp.first.2.1
  have := hp.second.2.1
  have hj := (duration hp.first).symm.trans he
  exact ⟨j,l,hp.later,hj,hp.later.residue.symm.trans hj,
    by omega,by omega,both hp (by omega)⟩

theorem clean (hs : FiniteSupport s.board) (b up : Bool) (A : Nat) :
    ∃ R : Int, ∀ X, R<sign up X →
      Fresh s b X ∧ axis s b up 0<sign up X ∧
        ∀ i, coord b (run s i).pos=X → A<i := by
  obtain ⟨xs,hc⟩ := hs
  have he : ∀ p∈xs, ∃ m : Nat, sign up (coord b p)≤(m:Int) := by
    intro p _
    exact ⟨(sign up (coord b p)).toNat,by omega⟩
  obtain ⟨K,hk⟩ := Scars.uniform _ _ he
  refine ⟨max (K:Int) (axis s b up 0+(A:Int)+1),?_⟩
  intro X hx
  refine ⟨?_,by omega,?_⟩
  · intro p hp
    apply Bool.eq_false_iff.mpr
    intro hb
    obtain ⟨m,hm,hb'⟩ := hk p (hc p hb)
    rw [hp] at hb'
    omega
  · intro i hi
    have hh := initial s b up i
    have hh' : axis s b up i=sign up X := congrArg (sign up) hi
    omega

theorem repeated_ray (hs : FiniteSupport s.board) (h : Pale s) (hu : High s b up) :
    ∃ R : Int, ∀ X, R<sign up X → Repeats s b X := by
  obtain ⟨R,hr⟩ := clean hs b up 0
  exact ⟨R,fun X hx => residue h hu (hr X hx).1 (hr X hx).2.1⟩

theorem permanent_ray (hs : FiniteSupport s.board) (h : Away s b up) (A : Nat) :
    ∃ R : Int, ∀ X, R<sign up X →
      ∃ i k, Pair s b X i k ∧ A<i ∧ A<k ∧ Scar s i ∧ Scar s k := by
  obtain ⟨R,hr⟩ := clean hs b up A
  refine ⟨R,?_⟩
  intro X hx
  obtain ⟨hf,hh,ht⟩ := hr X hx
  obtain ⟨n,hn⟩ := h (sign up X)
  have he : ∀ m≥n, coord b (run s m).pos≠X := by
    intro m hm hp
    have hi := hn m hm
    rw [axis,hp] at hi
    omega
  obtain ⟨i,k,hp,_,_,hi,hk⟩ := frozen hf (crossed hh (hn n (Nat.le_refl _))) he
  exact ⟨i,k,hp,ht _ hp.left,ht _ hp.right,hi,hk⟩

theorem frequent (hs : FiniteSupport s.board) (h : Away s b up) : Scars.Frequent s := by
  intro A
  obtain ⟨R,hr⟩ := permanent_ray hs h A
  obtain ⟨X,hx⟩ : ∃ X, R<sign up X := by
    cases up
    · exact ⟨-(R+1),by simp [sign];omega⟩
    · exact ⟨R+1,by simp [sign];omega⟩
  obtain ⟨i,_,_,hi,_,hc,_⟩ := hr X hx
  exact ⟨i,by omega,hc⟩

theorem black (hs : FiniteSupport s.board) (h : Away s b up) : Scars.Growth s :=
  Scars.grows (frequent hs h)

theorem not_away (hs : FiniteSupport s.board) (h : Pale s) : ¬Away s b up := by
  intro ha
  obtain ⟨i,_,hi⟩ := frequent hs ha 0
  exact clears h _ ((Scars.classify _ _).mpr (Or.inr ⟨i,hi,rfl⟩))

end LangtonsAnt.BlackCountBound.Sluice.Loans
