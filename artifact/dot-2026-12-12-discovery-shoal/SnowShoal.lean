import SnowGust

/-!
# A first discovery cannot strand a single old query

Locate the most recent positive-time visit to the old site.
If the current approach uses a first-ever site, the previous
approach used the opposite neighbor on the same axis.
The previous color is opposite as well, so the old departure
used exactly the current outgoing edge.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Wake.Shoal
open Ink Survey Late

variable {s : State} {i j t T : Nat}

theorem recent (h : Prior s i) :
    ∃ k, k+1<i ∧ (run s (k+1)).pos=(run s i).pos ∧
      (∀ j, k+1<j → j<i → (run s j).pos≠(run s i).pos) ∧
      readColor s i=(!readColor s (k+1)) := by
  let P (m : Nat) := ∃ k, k+1<i ∧ (run s (k+1)).pos=(run s i).pos ∧ i-(k+1)=m
  obtain ⟨l,hl,he⟩ := h
  obtain ⟨m,⟨k,hk,hp,hm⟩,hn⟩ := exists_first_nat P ⟨_,l,hl,he,rfl⟩
  have ha : ∀ j, k+1<j → j<i → (run s j).pos≠(run s i).pos := by
    intro j hj hi hh
    exact hn (i-j) (by omega) ⟨j-1,by omega,by rw [show j-1+1=j by omega];exact hh,by omega⟩
  refine ⟨k,hk,hp,ha,?_⟩
  have hu : ∀ r, r<i-(k+2) → (run (run s (k+2)) r).pos≠(run s (k+1)).pos := by
    intro r hr
    rw [←run_add,hp]
    exact ha _ (by omega) (by omega)
  have hb := board_unchanged_of_avoids (run s (k+2)) (run s (k+1)).pos (i-(k+2)) hu
  rw [←run_add,Nat.add_sub_of_le (show k+2≤i by omega)] at hb
  unfold readColor
  rw [←hp,hb]
  exact flip_same _ _

private theorem opposite {p q r : Point} {d e : Direction} (c : Bool)
    (ha : move p d=r) (hb : move q e=r) (hc : d.horizontal=e.horizontal) (hne : p≠q) :
    p=move r e ∧ turn c d=turn (!c) e := by
  cases p
  cases q
  cases r
  cases d <;> cases e <;>
    simp [Direction.horizontal,move] at ha hb hc hne ⊢
  all_goals first | omega | cases c <;> simp [turn,Direction.left,Direction.right] <;> omega

theorem locked (hf : First s t) (hp : Prior s (t+1)) :
    ∃ k, k<t ∧
      (run s k).pos=move (run s (t+1)).pos (run s (t+1)).dir ∧
      (run s (k+2)).pos=(run s (t+2)).pos := by
  obtain ⟨k,hk,he,_,hc⟩ := recent hp
  have ha : move (run s k).pos (run s (k+1)).dir=(run s (t+1)).pos := he
  have hb : move (run s t).pos (run s (t+1)).dir=(run s (t+1)).pos := rfl
  obtain ⟨h₀,h₁⟩ := opposite (readColor s (k+1)) ha hb
    (same_cell_same_axis s he) (hf k (by omega))
  refine ⟨k,by omega,h₀,?_⟩
  change move (run s (k+1)).pos (turn (readColor s (k+1)) (run s (k+1)).dir)=
    move (run s (t+1)).pos (turn (readColor s (t+1)) (run s (t+1)).dir)
  rw [he,hc,h₁]

theorem separated (hf : First s t) (hp : Prior s (t+1)) : ¬First s (t+2) := by
  obtain ⟨k,hk,_,he⟩ := locked hf hp
  exact fun h => h (k+2) (by omega) he

#print axioms recent
#print axioms locked
#print axioms separated
end LangtonsAnt.Oblique.Clock.Snow.Wake.Shoal

/-!
# The eventual hypotheses for the combinatorial bound

A black read of a new cell and the initial head's first
positive return are both excluded. The latter exception
also needs handling when that return would be white.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Wake.Shoal
open Ink Survey Late Squall

structure Clean (s : State) (T : Nat) : Prop where
  start : 2≤T
  light : ∀ i, T≤i → First s i → readColor s i=false
  prior : ∀ i, T≤i → ¬First s i → Prior s i

variable {s : State} {i T t : Nat}

theorem eventually_clean (hf : FiniteSupport s.board) : ∃ T, Clean s T := by
  obtain ⟨A,hA⟩ := Late.cutoff hf
  obtain ⟨B,hB⟩ := Late.head s
  refine ⟨max 2 (max A B),by omega,?_,?_⟩
  · intro j hj
    exact (hA j (by omega)).white
  intro j hj hn
  apply Classical.byContradiction
  intro he
  apply hn
  intro l hl hh
  cases l with
  | zero => exact he (hB j (by omega) hh.symm)
  | succ k => exact he ⟨k,hl,hh⟩

theorem Clean.tail (h : Clean s T) (hi : T≤i) : Clean s i :=
  ⟨Nat.le_trans h.start hi,fun j hj => h.light j (Nat.le_trans hi hj),
    fun j hj => h.prior j (Nat.le_trans hi hj)⟩

theorem Clean.double (h : Clean s T) (ht : T≤t) (hf : First s t)
    (ho : ¬First s (t+1)) : ¬First s (t+2) :=
  separated hf (h.prior _ (by omega) ho)

theorem Clean.triple (h : Clean s T) (ht : T≤t)
    (h₀ : First s t) (h₁ : First s (t+1)) (h₂ : First s (t+2)) : Triple s t :=
  ⟨h₀,h₁,h₂,h.light _ ht h₀,h.light _ (by omega) h₁,h.light _ (by omega) h₂⟩

theorem Clean.after_three (h : Clean s T) (ht : T≤t) (hh : Triple s t) :
    ¬First s (t+3) ∧ ¬First s (t+4) := by
  have := h.start
  obtain ⟨k,rfl⟩ : ∃ k, t=k+2 := ⟨t-2,by omega⟩
  exact Gust.old_pair hh

theorem Clean.after_six (h : Clean s T) (ht : T≤t)
    (hh : Triple s t) (hu : Triple s (t+5)) : ¬First s (t+10) := by
  have := h.start
  exact fun hx => hx (t-2) (by omega) (Gust.pair (by omega) hh hu).symm

#print axioms eventually_clean
#print axioms Clean.tail
#print axioms Clean.double
#print axioms Clean.triple
#print axioms Clean.after_three
#print axioms Clean.after_six
end LangtonsAnt.Oblique.Clock.Snow.Wake.Shoal
