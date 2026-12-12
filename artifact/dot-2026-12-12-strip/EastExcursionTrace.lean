import EastExcursionReplay

namespace LangtonsAnt.EastExcursionReplay

theorem least_witness (p : Nat → Prop) (N : Nat) (hp : p N) :
    ∃ k, k ≤ N ∧ p k ∧ ∀ j, j < k → ¬ p j := by
  classical
  induction N using Nat.strongRecOn with
  | ind N ih =>
    by_cases h : ∃ j, j < N ∧ p j
    · obtain ⟨j, hj, hq⟩ := h
      obtain ⟨k,hk,hpk,hm⟩ := ih j hj hq
      exact ⟨k, by omega, hpk, hm⟩
    · exact ⟨N, Nat.le_refl _, hp, fun j hj hq => h ⟨j,hj,hq⟩⟩

def Crossing (X : Int) (s : State) (e : Nat) : Prop :=
  ¬ East X (run s e) ∧ East X (run s (e+1))

def height (s : State) (e : Nat) : Int := weight (run s (e+1)).pos

theorem crossing_pose {X : Int} {s : State} {e : Nat} (h : Crossing X s e) :
    (run s (e+1)).pos = (X, height s e - X) ∧ (run s (e+1)).dir = .east := by
  obtain ⟨h0,h1⟩ := h
  have hs : (run s e).pos.1 < X := by unfold East at h0; omega
  change X ≤ (move (run s e).pos (turn ((run s e).board (run s e).pos) (run s e).dir)).1 at h1
  rw [show (run s (e+1)) = step (run s e) from rfl]
  unfold height
  rw [show (run s (e+1)) = step (run s e) from rfl]
  dsimp [step]
  cases hd : turn ((run s e).board (run s e).pos) (run s e).dir <;> simp [move, hd, weight] at h1 ⊢ <;> omega

theorem replay_nonempty {X : Int} {a : Board} {hs : List Int} {s : State}
    (h : Replay X a hs s) : hs ≠ [] := by cases h <;> simp

/-- Extraction of the complete height signature from an actual orbit starting
west of the cut and staying east from a finite horizon onward. The reported
indices are distinct, genuine east crossings; this formulation lets a
separate uniform crossing-count bound control the signature length. -/
theorem trace_replay (X : Int) (T : Nat) (s : State) (h0 : ¬ East X s)
    (he : ∀ n, T ≤ n → East X (run s n)) :
    ∃ es : List Nat, ∃ t : Nat,
      es.Pairwise (· < ·) ∧ (∀ e, e ∈ es → e < T ∧ Crossing X s e) ∧ t ≤ T ∧
      Replay X s.board (es.map (height s)) (run s t) := by
  classical
  induction T using Nat.strongRecOn generalizing s with
  | ind T ih =>
    obtain ⟨k,hk,hkin,hmin⟩ := least_witness (fun n => East X (run s n)) T (he T (by omega))
    have hk0 : k ≠ 0 := by rintro rfl; exact h0 hkin
    obtain ⟨e,rfl⟩ : ∃ e, k = e+1 := ⟨k-1, by omega⟩
    have hc : Crossing X s e := ⟨hmin e (by omega),hkin⟩
    have hp := crossing_pose hc
    have hentry : Entry X (height s e) s.board (run s (e+1)) :=
      ⟨hp.1, hp.2, west_gap_preserves s (e+1) hmin⟩
    by_cases hstay : ∀ j, East X (run (run s (e+1)) j)
    · exact ⟨[e], e+1, by simp, fun j hj => by
        have : j = e := by simpa using hj
        subst j
        exact ⟨by omega,hc⟩, hk, Replay.last hentry hstay⟩
    · obtain ⟨r0,hr0⟩ := Classical.not_forall.mp hstay
      obtain ⟨r,_,hr,hrmin⟩ := least_witness (fun j => ¬ East X (run (run s (e+1)) j)) r0 hr0
      have hexit : Exit X (run s (e+1)) r := ⟨fun j hj => Classical.not_not.mp (hrmin j hj),hr⟩
      let U := e+1+r
      have heq : run (run s (e+1)) r = run s U := (run_add s (e+1) r).symm
      have hleft : ¬ East X (run s U) := by simpa only [heq] using hr
      have hU : U < T := by
        apply Classical.byContradiction
        intro hn
        exact hleft (he U (by omega))
      have hUP : 0 < U := by dsimp [U]; omega
      obtain ⟨es,t,hpair,hes,ht,hrep⟩ := ih (T-U) (by omega) (run s U) hleft (by
        intro n hn
        rw [← run_add]
        exact he _ (by omega))
      have hmap : (es.map (fun j => U+j)).map (height s) = es.map (height (run s U)) := by
        rw [List.map_map]
        congr 1
        funext j
        change weight (run s ((U+j)+1)).pos = weight (run (run s U) (j+1)).pos
        rw [show (U+j)+1 = U+(j+1) by omega, run_add s U (j+1)]
      refine ⟨e :: es.map (fun j => U+j), U+t, ?_, ?_, by omega, ?_⟩
      · rw [List.pairwise_cons]
        refine ⟨?_, hpair.map (fun j => U+j) (fun a b h => by omega)⟩
        intro x hx
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
        dsimp [U]
        omega
      · intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact ⟨by omega,hc⟩
        · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
          obtain ⟨hiT,hix⟩ := hes i hi
          refine ⟨by omega,?_⟩
          unfold Crossing at hix ⊢
          simpa only [run_add s U i, show U+i+1 = U+(i+1) by omega, run_add s U (i+1)] using hix
      · change Replay X s.board (height s e :: (es.map (fun j => U+j)).map (height s)) (run s (U+t))
        rw [hmap,run_add s U t]
        have hrep' : Replay X (run (run s (e+1)) r).board (es.map (height (run s U))) (run (run s U) t) := by
          simpa only [heq] using hrep
        cases hh : es.map (height (run s U)) with
        | nil => exact (replay_nonempty hrep hh).elim
        | cons h hs =>
          exact Replay.more hentry hexit (by simpa only [hh] using hrep')

#print axioms least_witness
#print axioms crossing_pose
#print axioms trace_replay

end LangtonsAnt.EastExcursionReplay
