import PaletteRadius
import BoardTraceDensity

/-!
# Recovering remote midpoint coordinates from black cells alone

At a column beyond the entire old support and old head, its signed
black-cell count mod four determines the clipped terminal midpoint
coordinate. Neither the old nor the new head is an input. A nonzero
clip followed by a zero clip determines that coordinate exactly.
-/
namespace LangtonsAnt.Pigment
open Palette BoardTrace
set_option maxHeartbeats 0

variable {s t : FiniteState} {R n : Nat} {X : Int}
variable {p : Point} {xs ys : List Point}

def insertAll : List Point → List Point → List Point
  | [],l => l
  | p::ps,l =>
    let m := insertAll ps l
    if p∈m then m else p::m

theorem mem_insertAll : p∈insertAll xs ys ↔ p∈xs ∨ p∈ys := by
  induction xs generalizing p with
  | nil => simp [insertAll]
  | cons q l ih =>
    by_cases e : q∈insertAll l ys
    · rw [insertAll,ite_eq_left e,ih,List.mem_cons]
      constructor
      · intro h;rcases h with a|a
        · exact Or.inl (Or.inr a)
        exact Or.inr a
      intro h
      rcases h with (eq|m)|m
      · subst p;exact (ih (p:=q)).mp e
      · exact Or.inl m
      exact Or.inr m
    rw [insertAll,ite_eq_right e,List.mem_cons,List.mem_cons,ih,or_assoc]

theorem nodup_insertAll (h : ys.Nodup) : (insertAll xs ys).Nodup := by
  induction xs with
  | nil => exact h
  | cons q l ih =>
    by_cases e : q∈insertAll l ys
    · rw [insertAll,ite_eq_left e];exact ih
    rw [insertAll,ite_eq_right e]
    exact List.nodup_cons.mpr ⟨e,ih⟩

def raw (X : Int) (ps : List Point) : Int :=
  (ps.map (fun p => checkerSign p * delta X p.1)).sum

def level (X : Int) (ps : List Point) : Int :=
  fold4 (-raw X (insertAll ps []))

private theorem off_axis (a c : Board) (before : ∀ p∈xs, p.1<X) :
    stripe false X a c (insertAll xs ys)=stripe false X a c ys := by
  induction xs with
  | nil => rfl
  | cons p l ih =>
    have lt := before p (by simp)
    have ne : p.1≠X := by omega
    have rec' := ih (fun q h => before q (List.mem_cons_of_mem _ h))
    by_cases e : p∈insertAll l ys
    · rw [insertAll,ite_eq_left e];exact rec'
    rw [insertAll,ite_eq_right e]
    change dye false X a c p + stripe false X a c (insertAll l ys)=_
    rw [rec']
    simp [dye,coord,delta,ne]

theorem before_column (old : radius s≤R) (away : (R:Int)<X) :
    ∀ p∈points s, p.1<X := by
  intro p h
  have e := norm_le h
  unfold norm at e
  omega

theorem level_eq (rel : run s.toState n=t.toState)
    (old : radius s≤R) (away : (R:Int)<X) :
    level X t.black=clip (middle t.toState).1 X := by
  let ps := insertAll t.black []
  let qs := insertAll s.black ps
  have hd : qs.Nodup := nodup_insertAll (nodup_insertAll List.nodup_nil)
  have cov : Covers s.toState.board (run s.toState n).board qs := by
    rw [rel]
    intro p hp
    apply mem_insertAll.mpr
    by_cases e : p∈s.black
    · exact Or.inl e
    by_cases f : p∈t.black
    · exact Or.inr (mem_insertAll.mpr (Or.inl f))
    simp [FiniteState.toState,e,f] at hp
  have before := before_column old away
  have x0 : coord false s.toState.pos<X := before _ (by simp [points,FiniteState.toState])
  have base := ray_before false X s.toState x0
  have same : stripe false X s.toState.board t.toState.board qs=raw X ps := by
    rw [show qs=insertAll s.black ps by rfl,
      off_axis _ _ (fun p h => before p (List.mem_cons_of_mem _ h))]
    apply congrArg List.sum
    apply List.map_congr_left
    intro p hp
    have f : p∈t.black := by simpa [ps,mem_insertAll] using hp
    by_cases e : p.1=X
    · have g : p∉s.black := fun h => by
        have w := before p (List.mem_cons_of_mem _ h)
        omega
      simp [dye,change,FiniteState.toState,g,f,coord]
    simp [dye,delta,coord,e]
  have ledger := stripe_run false X s.toState n hd cov
  rw [rel,same] at ledger
  have eq := ray_fold false X t.toState
  change fold4 (-raw X ps)=_
  change fold4 (ray false X t.toState)=clip (middle t.toState).1 X at eq
  rw [←eq]
  unfold fold4
  omega

theorem level_present (h : 0<level X xs) : ∃ p∈xs, p.1=X := by
  apply Classical.byContradiction
  intro none_here
  have empty : ∀ p∈insertAll xs [], p.1≠X := by
    intro p hp e
    exact none_here ⟨p,by simpa [mem_insertAll] using hp,e⟩
  have off (l : List Point) (g : ∀ p∈l, p.1≠X) : raw X l=0 := by
    induction l with
    | nil => rfl
    | cons p l ih =>
      change checkerSign p * delta X p.1 + raw X l=0
      rw [ih (fun q hq => g q (List.mem_cons_of_mem _ hq))]
      simp [delta,g p (by simp)]
  unfold level at h
  rw [off _ empty] at h
  unfold fold4 at h
  omega

#print axioms level_eq
#print axioms level_present
end LangtonsAnt.Pigment
