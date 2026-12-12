import TraceHull
import PassageSpacing

/-!
# Separation of completed and live fresh-cut histories

A completed nonempty recentered stack cannot subsequently occur at a cut
to its west, even as a pending stack. Otherwise replay completes the
pending stack, but its maximum x would be smaller than a record already
attained. Consequently, in the absence of a translating passage trigger,
*all previously reached fresh cuts* have distinct stacks at a common
horizon, regardless of the current head position.
-/
namespace LangtonsAnt.FinitePassage
open EastExcursionReplay TraceHull

theorem Closed.pending_exits {X : Int} {a a' b : Board} {xs : List Int} {s : State}
    (h : Closed X a xs b) (ha : Boards X a a') (hp : Pending X a' xs s) :
    ∃ n, Exit X s n ∧ Boards X (run s n).board b := by
  obtain ⟨v,vs,c,rfl,old,ent⟩ := hp
  cases h with
  | cons prev entry out eq =>
    have he := entry.agrees (prev.uniqueEast ha old) ent
    have hend := prefix_agrees he _ out.inside
    refine ⟨_,⟨?_,?_⟩,hend.2.2.symm.trans eq⟩
    · intro j hj
      have hj' := prefix_agrees he j (fun i hi => out.inside i (by omega))
      unfold East
      rw [← hj'.1]
      exact out.inside j hj
    · intro hw
      apply out.outside
      unfold East
      rw [hend.1]
      exact hw

/-- An already closed history at another cut can be replayed past this
horizon if the current history is still live. -/
theorem complete_pending {s : State} {X : Int} {a b : Board} {N : Nat}
    (h₀ : ¬ East X s) (ha : Boards X a s.board)
    (h : Closed X a (stack X s N) b) :
    ∃ M ≥ N, ¬ East X (run s M) ∧ Boards X (run s M).board b := by
  have htr := finite_trace s X h₀ N
  by_cases he : East X (run s N)
  · obtain ⟨t,ht,hp,hstay⟩ := htr.2 he
    obtain ⟨n,ho,hb⟩ := h.pending_exits ha hp
    have hw := ho.outside
    rw [← run_add] at hw hb
    exact ⟨t+n,Nat.le_of_not_gt (fun hlt => hw (hstay _ (by omega) (by omega))),hw,hb⟩
  · exact ⟨N,Nat.le_refl _,he,(htr.1 he).uniqueEast ha.symm h⟩

/-- Even an arbitrary nonwhite initial board is allowed if the initial
half-planes match under the chosen frames. -/
theorem completed_key_separation {s : State} {X Y H J : Int} {n N : Nat}
    (h₀ : s.pos.1 < X) (hxy : X < Y) (hn : n ≤ N)
    (ha : Boards 0 (frame X H s).board (frame Y J s).board)
    (hr : ∃ i ≤ n, Y ≤ (run s i).pos.1) (hw : (run s n).pos.1 < Y) :
    key X H s N ≠ key Y J s n := by
  intro he
  have hx : ¬ East 0 (frame X H s) := by rw [in_frame];unfold East;omega
  have hy : ¬ East 0 (frame Y J s) := by rw [in_frame];unfold East;omega
  have hclosed := (finite_trace _ _ hy n).1 (by rw [translate_run,in_frame];unfold East;omega)
  rw [stack_in_frame,← he,← stack_in_frame] at hclosed
  obtain ⟨M,hM,hwest,heq⟩ := complete_pending hx ha.symm hclosed
  rw [translate_run,in_frame] at hwest
  unfold East at hwest
  rw [translate_run,translate_run] at heq
  obtain ⟨i,hi,hreach⟩ := hr
  obtain ⟨p,hp,hmarked,hmax⟩ := record_mark s M X h₀ (by omega) ⟨i,by omega,by omega⟩
  let q : Point := (p.1-X,p.2+(X-H))
  have hq : 0 ≤ q.1 := by dsimp [q];omega
  have initial := ha q hq
  have final := heq q hq
  have he₁ : subPoint q (-X,X-H) = p := by
    apply Prod.ext <;> simp only [q,subPoint] <;> omega
  have he₂ : (run s n).board (subPoint q (-Y,Y-J)) = s.board (subPoint q (-Y,Y-J)) := by
    apply untouched
    intro j hj he'
    have hh := hmax j (by omega)
    rw [he'] at hh
    simp only [subPoint,q] at hh
    omega
  change s.board (subPoint q (-X,X-H)) = s.board (subPoint q (-Y,Y-J)) at initial
  change (run s M).board (subPoint q (-X,X-H)) =
    (run s n).board (subPoint q (-Y,Y-J)) at final
  rw [he₁] at initial
  rw [he₁,he₂] at final
  exact hmarked (initial.trans final.symm)

theorem DistinctThrough.reached {s : State} {A X Y : Int} {N M : Nat}
    (hd : DistinctThrough s A M) (h₀ : s.pos.1 < A)
    (hw : ∀ p : Point, A ≤ p.1 → s.board p = false)
    (hn : N ≤ M) (ha : A ≤ X) (hxy : X < Y)
    (hr : ∃ i ≤ N, Y ≤ (run s i).pos.1) (H J : Int) :
    key X H s N ≠ key Y J s N := by
  by_cases hy : Y ≤ (run s N).pos.1
  · exact hd _ hn X Y ha hxy hy H J
  · apply completed_key_separation (by omega) hxy (Nat.le_refl _) _ hr (by omega)
    intro p hp
    change s.board (subPoint p (-X,X-H)) = s.board (subPoint p (-Y,Y-J))
    rw [hw _ (by simp only [subPoint];omega),hw _ (by simp only [subPoint];omega)]

/-- Strengthened finite trigger: the head need not be assumed to be
east of both cuts at the horizon. Equal nontrivial histories on these
fresh cuts imply that it is there. -/
theorem reached_passage_shift {s : State} {X Y H J : Int} {N : Nat}
    (h₀ : s.pos.1 < X) (hxy : X < Y)
    (hw : ∀ p : Point, X ≤ p.1 → s.board p = false)
    (hr : ∃ i ≤ N, Y ≤ (run s i).pos.1) (he : key X H s N = key Y J s N) :
    Y ≤ (run s N).pos.1 ∧
    ∃ u P : Nat, 0 < P ∧ u+P ≤ N ∧ HighwayFrom s u P (Y-X,J-H-(Y-X)) ∧
      ∀ k, readColor s (u+k+P) = readColor s (u+k) := by
  have hy : Y ≤ (run s N).pos.1 := by
    apply Int.le_of_not_gt
    intro hb
    refine completed_key_separation h₀ hxy (Nat.le_refl _) ?_ hr hb he
    intro p hp
    change s.board (subPoint p (-X,X-H)) = s.board (subPoint p (-Y,Y-J))
    rw [hw _ (by simp only [subPoint];omega),hw _ (by simp only [subPoint];omega)]
  exact ⟨hy,finite_passage_shift h₀ hxy hw hy he⟩

end LangtonsAnt.FinitePassage

