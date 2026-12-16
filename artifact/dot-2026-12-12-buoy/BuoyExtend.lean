import BuoyArrival
import DockOutcome

/-!
# Arbitrarily distant active additions to an already standard orbit

A single entry chart and a single lead threshold work for all
scripts. Cost is the number of true tiles. The final entry time
and the chart displacement depend only on length and this cost.
-/
namespace LangtonsAnt.Pigment.Buoy
open Palette Ledger
set_option maxHeartbeats 780000
variable {f : FiniteState} {r : Direction} {o p : Point} {k T N R : Nat} {xs : List Bool}

theorem Free.matching (a : Free f T r o k xs) :
    Match f (add f r o k xs) T := by
  refine ⟨rfl,rfl,?_⟩
  apply (Fuse.cylinder (s:=(add f r o k xs).toState) (t:=f.toState) rfl rfl).mpr
  intro i h
  apply decide_eq_decide.mpr
  rw [add,List.mem_append]
  exact or_iff_left_of_imp fun e => (a.past i h e).elim

theorem Free.extension (a : Free f T r o k xs) (e : EntryAt f.toState T r o)
    (l : N≤T) (u : ∀ q∈patch r o k xs, R<norm q) :
    Dock.Extension f (add f r o k xs) N R (xs.count true) := by
  have road : EventuallyEnters (add f r o k xs).toState := ⟨_,_,_,a.reentry e⟩
  refine ⟨⟨patch r o k xs,rfl,price ..,distinct ..,?_⟩,?_,?_,
    ⟨rfl,rfl,shorten a.matching.reads l⟩,road.standard⟩
  · intro p h
    obtain ⟨j,b,_,w⟩ := a.visited e h
    exact ⟨a.new p h,u p h,j,by omega,w⟩
  · rw [add,List.length_append,price]
  intro d
  refine List.nodup_append.mpr ⟨d,distinct ..,?_⟩
  exact fun _ b _ h v => a.new _ h (v ▸ b)

def lead (f : FiniteState) (T R : Nat) (o : Point) :=
  norm o + (R + radius f + T)

theorem clear (l : lead f T R o≤k) :
    Free f T r o k xs ∧ ∀ q∈patch r o k xs, R<norm q := by
  have h (q) (m : q∈patch r o k xs) : R+radius f+T<norm q := outside l m
  refine ⟨⟨?_,?_⟩,fun q m => Nat.lt_of_le_of_lt (by omega) (h q m)⟩
  · intro q m b
    have u := norm_le (s:=f) (List.mem_cons_of_mem f.pos b)
    have v := h q m
    omega
  intro i e m
  have v := h _ m
  have w := Graft.dist f.toState i
  have u : norm f.toState.pos≤radius f := norm_le (s:=f) (List.mem_cons_self ..)
  omega

theorem all_scripts (s : EventuallyStandard f.toState) (N R : Nat) :
    ∃ T≥N, ∃ r o, EntryAt f.toState T r o ∧
      ∀ k≥lead f T R o, ∀ xs : List Bool,
      Dock.Extension f (add f r o k xs) N R (xs.count true) ∧
      EntryAt (add f r o k xs).toState (T+duration k xs) r (dest r o k xs) ∧
      ∀ q∈patch r o k xs, ∃ j≥T, j+440≤T+duration k xs ∧
        (run (add f r o k xs).toState j).pos=q := by
  obtain ⟨i,r,o,e⟩ := (s.run N).enters (finiteSupport_run f.toState f.finiteSupport N)
  have a : EntryAt f.toState (N+i) r o := by rw [EntryAt,run_add];exact e
  refine ⟨N+i,by omega,r,o,a,?_⟩
  intro k l xs
  obtain ⟨u,v⟩ := clear (r:=r) (xs:=xs) l
  exact ⟨u.extension a (by omega) v,u.reentry a,fun _ h => u.visited a h⟩

theorem distant (s : EventuallyStandard f.toState) (N R C : Nat) :
    ∃ g, Dock.Extension f g N R C := by
  obtain ⟨T,_,r,o,_,h⟩ := all_scripts s N R
  have e := (h _ (Nat.le_refl _) (List.replicate C true)).1
  rw [List.count_replicate] at e
  exact ⟨_,by simpa using e⟩

#print axioms Free.matching
#print axioms Free.extension
#print axioms clear
#print axioms all_scripts
#print axioms distant
end LangtonsAnt.Pigment.Buoy
