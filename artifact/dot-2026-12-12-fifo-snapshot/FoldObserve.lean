import FoldTrigger

/-!
# Reading one cut in one pass

The scanner advances the physical state exactly t times and stores
the observed heights in reverse order. It counts east *arrivals*,
therefore neither the initial pose nor hypothetical future events
are included. The mark is the first height and the ordered list of
all subsequent heights relative to it.
-/

namespace LangtonsAnt.FreshPieces.Fold
open EastExcursionReplay

def sweep (X : Int) : Nat → State → List Int → State × List Int
  | 0,s,r => (s,r)
  | n+1,s,r =>
    let u := step s
    sweep X n u (stamp u X ++ r)

def markOf (xs : List Int) : Mark :=
  let y := xs.headD 0
  (y,xs.tail.map (·-y))

def observed (s : State) (X : Int) (t : Nat) : Mark :=
  markOf (sweep X t s []).2.reverse

variable {s : State} {X Y : Int} {l : List Int} {t : Nat}

theorem arrivals (s : State) (X : Int) (t : Nat) :
    (eastEntries X s t).map (row s)=visits (step s) X t := by
  have he := visits_entries s X t
  rw [Nat.add_comm,visits_add,visits,visits,List.nil_append,run_zero] at he
  exact List.append_cancel_left he.symm

theorem sweep_eq (s : State) (X : Int) (t : Nat) (r : List Int) :
    sweep X t s r=(run s t, ((eastEntries X s t).map (row s)).reverse ++ r) := by
  induction t generalizing s r with
  | zero => simp [sweep,eastEntries]
  | succ n ih =>
    rw [sweep,ih,arrivals s,show n+1=1+n by omega,visits_add,visits,visits,
      List.nil_append,run_zero,List.reverse_append,List.append_assoc,run_add s,
      arrivals (step s)]
    have hr : (stamp (step s) X).reverse=stamp (step s) X := by
      unfold stamp
      split <;> rfl
    rw [hr]
    rfl

theorem observed_eq (s : State) (X : Int) (t : Nat) :
    observed s X t=markOf ((eastEntries X s t).map (row s)) := by
  rw [observed,sweep_eq]
  simp only [List.append_nil,List.reverse_reverse]

theorem markOf_heights (c : Mark) : markOf (heights c)=c := by
  simp only [markOf,heights,List.map_cons,Int.zero_add,List.headD_cons,List.tail_cons,
    List.map_map,Function.comp_def,Int.add_sub_cancel,List.map_id']

theorem Snapshot.observed (h : Snapshot s X Y l t) : Fold.observed s X t=(Y,l) := by
  rw [observed_eq,h.list,markOf_heights]

theorem Snapshot.of_crossing (hb : s.pos.1<X)
    (hw : ∀ p : Point, X≤p.1 → s.board p=false)
    (ht : 0<t) (he : Crossing X s (t-1)) :
    Snapshot s X (Fold.observed s X t).1 (Fold.observed s X t).2 t := by
  refine ⟨hb,hw,ht,he,?_⟩
  rw [observed_eq]
  have hm : t-1∈eastEntries X s t := mem_eastEntries.mpr ⟨by omega,he⟩
  cases hh : eastEntries X s t with
  | nil => rw [hh] at hm;contradiction
  | cons a is =>
    simp only [heights,markOf,List.map_cons,List.headD_cons,List.tail_cons,Int.zero_add,
      List.map_map,Function.comp_def,Int.sub_add_cancel]

#print axioms arrivals
#print axioms sweep_eq
#print axioms observed_eq
#print axioms Snapshot.observed
#print axioms Snapshot.of_crossing

end LangtonsAnt.FreshPieces.Fold
