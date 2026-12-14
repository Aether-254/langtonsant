import DuetRight

/-!
# Soundness of the paired-column table

Every continuation consumes time. No assumption about eventual escape,
a repeat in a cut graph, or confinement after N is used.
-/
namespace LangtonsAnt.ExposedColumn.Duet
open WidthTen (dy dx pairStep)
open Twelve.Energy (arrival)

variable {T : Table} {s : State} {X B : Int} {N t a b : Nat}

theorem interior (htab : Closed T) (c : Context s X B N) (ht : t ≤ N)
    (d : Deck T X B (run s t).board a b)
    (hx : (run s t).pos.1=X) (hd : (run s t).dir.horizontal=true)
    (h : Cleared T (run s t) B a b) :
    Progress T s X B N t := by
  by_cases hm : t+2 ≤ N
  · have pair := pair_step d.left d.right hx hd
      (c.band t ht) (c.band (t+1) (by omega)) (c.band (t+2) hm)
    obtain ⟨hv,hcol,hpx,hpy,hdir,hhor,htape,hbound⟩ := pair
    obtain ⟨S,hS,htr⟩ := h
    have hy : 0 ≤ weight (run s t).pos-B ∧ weight (run s t).pos-B ≤ 14 :=
      by have := c.band t ht; omega
    obtain ⟨ha',hT⟩ := transfer_sound htr hS d.ha hy hv hbound
    let r := pairStep a (weight (run s t).pos-B) (run s t).dir
    change (run s (t+2)).pos.1=X+dx r.2.2 at hpx
    change (run s (t+2)).dir=r.2.2 at hdir
    change weight (run s (t+2)).pos-B=r.2.1 at hpy
    change (View.target ⟨T,b⟩ r.2.2 r.2.1).testBit r.1 = true at hT
    have dn : Deck T X B (run s (t+2)).board r.1 b :=
      ⟨ha',d.hb,d.live,hcol,htape⟩
    rcases only_horizontal hhor with hw|he
    · change r.2.2=.west at hw
      rw [hw] at hdir hT hpx
      have hq : (run s (t+2)).pos.1=X-1 := by rw [hpx];rfl
      refine .inr ⟨t+2,_,_,by omega,hm,dn,.outside (by omega) ?_⟩
      refine .inr ⟨t+2,Nat.le_refl _,hq,hdir,fun j hj hk => by omega,?_⟩
      rw [hpy]
      exact hT
    · change r.2.2=.east at he
      rw [he] at hdir hT hpx
      rw [←hpy] at hT
      obtain ⟨b',hu,d',h'⟩ := reflect htab c hm dn hpx hdir hT
      exact .inr ⟨t+2+2,_,b',by omega,hu,d',h'⟩
  left
  by_cases he : t=N
  · subst N; exact d.end_right
  have he : N=t+1 := by omega
  subst N
  exact ⟨b,d.hb,d.live,d.right.west (by omega)⟩

theorem sound (htab : Closed T) (c : Context s X B N) :
    Right T X B (run s N) := by
  have reaches (t a b : Nat) (ht : t ≤ N) (d : Deck T X B (run s t).board a b)
      (h : Stage T s X B t a b) : Right T X B (run s N) := by
    generalize he : N-t=k
    induction k using Nat.strongRecOn generalizing t a b with
    | ind k ih =>
      have p : Progress T s X B N t := by
        cases h with
        | outside hw ticket => exact exterior htab c ht d hw ticket
        | inside hx hd entry => exact interior htab c ht d hx hd entry
      rcases p with p | ⟨u,j,z,hlt,hu,du,stage⟩
      · exact p
      exact ih (N-u) (by omega) u j z hu du stage rfl
  have init : Deck T X B (run s 0).board 0 0 := by
    rw [run_zero]
    refine ⟨by decide,by decide,htab.1,?_,?_⟩
    · intro p hp _ _
      simp [c.white p (by omega)]
    · intro p hp _ _
      simp [c.white p (by omega)]
  exact reaches 0 0 0 (Nat.zero_le _) init
    (.outside (by rw [run_zero];have := c.west;omega) (.inl ⟨rfl,rfl⟩))

#print axioms interior
#print axioms sound
end LangtonsAnt.ExposedColumn.Duet

