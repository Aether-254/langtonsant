import MeanCuts

/-!
# Minimal drift forces separation

At smaller-than-drift cut spacing, comparable padded traces would give
a strictly smaller positive drift by deterministic half-plane replay.
This is where the minimality assumption is used; the input highway
period itself need not be least.
-/

namespace LangtonsAnt.DiagonalStrip.Mean
open S120 DiagonalMultipleLanes EastExcursionReplay

variable {P m q i j : Nat} {s : State} {L : Int}

def admissible (s : State) (m : Nat) : Prop :=
  0 < m ∧ ∃ T P, 0 < P ∧ HighwayFrom s T P (diagDrift m)

def minimal (s : State) (m : Nat) : Prop :=
  ∀ d : Nat, admissible s d → m ≤ d

theorem choose_min (ha : admissible s m) : ∃ d, admissible s d ∧ minimal s d := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h : ∃ d, d < m ∧ admissible s d
    · obtain ⟨d, hd, he⟩ := h
      exact ih d hd he
    · exact ⟨m, ha, fun d hd => by
        by_cases hlt : d < m
        · exact (h ⟨d, hlt, hd⟩).elim
        · omega⟩

theorem minimal.frame (hm : minimal s m) (a : Nat) : minimal (center (run s a)) m := by
  rintro d ⟨hd,T,P,hP,hh⟩
  exact hm d ⟨hd, a+T, P, hP, transfer_back s a hh⟩

theorem smaller (g : Family s L) (hij : i < j)
    (hb : Boards 0 (align (L+i) s).board (align (L+j) s).board)
    (he : (g i).times.map (height s) = (g j).times.map (height s)) :
    admissible s (j-i) := by
  let u := (g i).finalTime
  let v := (g j).finalTime
  have ri := (g i).replay
  have rj := (g j).replay
  rw [← he] at rj
  have huv : u < v := by
    by_cases hn : v ≤ u
    · have ha := ri.final_position.1
      change -(L+i) + (run s u).pos.1 = 0 at ha
      have hz := rj.final_position.2 (u-v)
      rw [translate_run, ← run_add s v (u-v), show v+(u-v)=u by omega] at hz
      have hh := (align_east _ _).mp hz
      change L+j ≤ (run s u).pos.1 at hh
      omega
    · omega
  refine ⟨by omega, u, v-u, by omega, ?_⟩
  intro n hn
  let k := n-u
  have hc := replay_agrees hb ri rj k
  rw [translate_run, translate_run, ← run_add s u k, ← run_add s v k,
    show u+k=n by dsimp [k]; omega,
    show v+k=n+(v-u) by dsimp [k]; omega] at hc
  obtain ⟨hpos,hdir,_⟩ := hc
  simp only [translate, addPoint, Prod.mk.injEq] at hpos hdir
  refine ⟨?_,hdir.symm⟩
  apply Prod.ext <;> dsimp [diagDrift] <;> omega

theorem family_sep (f : Frame s m P q) (hm : minimal s m)
    (hw : ∀ p : Point, L ≤ p.1 → s.board p = false) (g : Family s L) :
    Separate (List.range m) (code (botLayer P (readColor s)) q g) := by
  let B := botLayer P (readColor s)
  have hleg (i : Nat) : ∀ h ∈ (g i).times.map (height s), legal B q h := by
    intro h he
    obtain ⟨e, ha, rfl⟩ := List.mem_map.mp he
    exact f.legal_crossing ((g i).cross e ha)
  intro i hi j hj z w heq
  have hb : Boards 0 (align (L+i) s).board (align (L+j) s).board := by
    intro p hp
    change s.board (subPoint p (-(L+i),L+i)) = s.board (subPoint p (-(L+j),L+j))
    rw [hw _ (by dsimp [subPoint]; omega), hw _ (by dsimp [subPoint]; omega)]
  have hd := congrArg (parse B q 0) heq
  unfold code at hd
  rw [parse_encode (hleg i), parse_encode (hleg j)] at hd
  have hseq := Fresh.padded_replay_injective hb (g i).replay (g j).replay hd
  have hi' := List.mem_range.mp hi
  have hj' := List.mem_range.mp hj
  rcases Nat.lt_trichotomy i j with h|h|h
  · have := hm _ (smaller g h hb hseq)
    omega
  · exact h
  · have := hm _ (smaller g h hb.symm hseq.symm)
    omega

theorem Frame.drift_bound (f : Frame s m P q) (hm : minimal s m) :
    m ≤ 2 ^ alphabetCost q := by
  classical
  obtain ⟨L,hx,hw⟩ := fresh_east_cut f.finite
  let g : Family s L := fun i => Classical.choice (trace_exists f (X := L+i) (by omega))
  have h := mean_code (family_sep f hm hw g) List.nodup_range (K := alphabetCost q)
    (by rw [List.length_range]; exact family_cost f g)
  exact (List.length_range (n := m)) ▸ h

end LangtonsAnt.DiagonalStrip.Mean
