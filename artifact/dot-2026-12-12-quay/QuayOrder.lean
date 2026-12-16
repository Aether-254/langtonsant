import QuayCut

/-!
# Reorder each approximant to append the new marks literally

The stationary initial presentation may be nonminimal. All marks
of the final presentation, including any stationary extra ones,
are queried. The prefix is fixed in the original pose.
-/
namespace LangtonsAnt.Pigment.Quay
open Strata Ledger Palette
set_option maxHeartbeats 750000
variable {f g : FiniteState} {ps qs : List Point} {c n : Nat} {p : Point}

theorem Fits.ordered (a : Fits f c ps n g) (u : (f.black++ps).Nodup) :
    ∃ qs, Fits f c ps n (stock (stock f ps) qs) ∧
      ∀ p∈qs, p∈g.black ∧ p∉f.black++ps := by
  let qs := g.black.filter fun p => decide (p∉f.black++ps)
  let v := stock (stock f ps) qs
  have mem (p : Point) : p∈qs ↔ p∈g.black ∧ p∉f.black++ps := by
    simp only [qs,List.mem_filter,decide_eq_true_eq]
  have fresh : v.black.Nodup := by
    refine List.nodup_append.mpr ⟨u,a.live.unique.filter _,?_⟩
    exact fun _ h _ k e => ((mem _).mp k).2 (e ▸ h)
  have left : v.black ⊆ g.black := by
    intro p h
    rcases List.mem_append.mp h with h|h
    · exact a.contains h
    exact ((mem _).mp h).1
  have right : g.black ⊆ v.black := by
    intro p h
    apply List.mem_append.mpr
    by_cases e : p∈f.black++ps
    · exact .inl e
    exact .inr ((mem _).mpr ⟨h,e⟩)
  have eq : v.toState=g.toState := by
    have b : v.toState.board=g.toState.board := by
      funext p
      exact decide_eq_decide.mpr (show p∈v.black ↔ p∈g.black from
        ⟨fun h => left h,fun h => right h⟩)
    change State.mk v.toState.board f.pos f.dir=State.mk g.toState.board g.pos g.dir
    rw [b,a.same.pos,a.same.dir]
  have num := Nat.le_antisymm (fresh.length_le_of_subset left)
    (a.live.unique.length_le_of_subset right)
  have same : Match f v n := ⟨rfl,rfl,by rw [eq];exact a.same.reads⟩
  have road : EventuallyStandard v.toState := by rw [eq];exact a.road
  have full : Live v := by
    obtain ⟨j,b⟩ := a.live.read
    refine ⟨fresh,j,fun p h => ?_⟩
    rw [Seen,eq]
    exact b _ (left h)
  exact ⟨qs,⟨full,num.trans a.num,same,road,fun _ h => right (a.contains h)⟩,
    fun _ h => (mem _).mp h⟩

theorem Fits.late (a : Fits f c ps n g) (u : p∈g.black) (v : p∉f.black) :
    ∃ i≥n, (run g.toState i).pos=p := by
  obtain ⟨j,h⟩ := a.live.read
  obtain ⟨k,_,e⟩ := h p u
  refine ⟨k,?_,e⟩
  apply Nat.le_of_not_lt
  intro l
  have w := sees a.same k l
  rw [←(a.same.pose (Nat.le_of_lt l)).1,e] at w
  exact v (w.mp u)

theorem Fits.sum (a : Fits f c ps n (stock (stock f ps) qs)) :
    f.black.length+ps.length+qs.length=c := by
  simpa only [stock,List.length_append] using a.num

theorem Permanent.room (a : Permanent f c ps) (l : f.black.length<c) :
    f.black.length+ps.length<c := by
  obtain ⟨g,t⟩ := a.choose 0
  obtain ⟨qs,h,_⟩ := t.ordered a.distinct
  have b := h.sum
  cases qs with
  | cons p qs => rw [List.length_cons] at b;omega
  | nil =>
    have m := h.live.min
    rw [h.num] at m
    have e : stock (stock f ps) []=stock f ps := by simp [stock]
    rw [e,a.original] at m
    exact (m.2 _ l ⟨f,Nat.le_refl _,rfl⟩).elim

#print axioms Fits.ordered
#print axioms Fits.late
#print axioms Fits.sum
#print axioms Permanent.room
end LangtonsAnt.Pigment.Quay
