import DiagonalStripPeriodicity

namespace LangtonsAnt.EastExcursionReplay

/-- An equal pair can be chosen among the first `xs.length+1` indices. -/
theorem finite_range_collision_bounded {α : Type} (xs : List α) (f : Nat → α)
    (hf : ∀ n, f n ∈ xs) : ∃ i j, i < j ∧ j ≤ xs.length ∧ f i = f j := by
  apply Classical.byContradiction
  intro h
  let N := xs.length+1
  let g : Fin N → α := fun i => f i.val
  have hi (a b : Fin N) (he : a ≠ b) : g a ≠ g b := by
    intro hh
    have ha : a.val ≠ b.val := fun heq => he (Fin.ext heq)
    have hA := a.isLt
    have hB := b.isLt
    dsimp [N] at hA hB
    apply h
    by_cases hab : a.val < b.val
    · exact ⟨a.val,b.val,hab,by omega,hh⟩
    · exact ⟨b.val,a.val,by omega,by omega,hh.symm⟩
  have hn := List.nodup_iff_pairwise_ne.mp (List.nodup_finRange N)
  have hn' : ((List.finRange N).map g).Nodup := List.nodup_iff_pairwise_ne.mpr (hn.map g hi)
  have hsub : ((List.finRange N).map g) ⊆ xs := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact hf i.val
  have hh := hn'.length_le_of_subset hsub
  simp only [List.length_map, List.length_finRange, N] at hh
  omega

theorem east_pumping_bounded (s : State) (A : List Int) (K : Nat) (X₀ : Int)
    (h0 : s.pos.1 < X₀) (hwhite : ∀ p : Point, X₀ ≤ p.1 → s.board p = false)
    (hescape : ∀ X : Int, ∃ T, ∀ n, T ≤ n → East X (run s n))
    (hcount : ∀ X T, (eastEntries X s T).length ≤ K)
    (hA : ∀ n, weight (run s n).pos ∈ A) :
    ∃ t p : Nat, ∃ m : Int, 0 < p ∧ 0 < m ∧ m ≤ ((words A K).length : Int) ∧ HighwayFrom s t p (m,-m) ∧
      ∀ j, readColor s (t+j+p) = readColor s (t+j) := by
  classical
  let cut : Nat → Int := fun i => X₀ + i
  let sig : (i : Nat) → Signature s (cut i) A K := fun i => Classical.choice
    (signature_exists (X := cut i) (fun h => by change X₀ + (i : Int) ≤ s.pos.1 at h; omega)
      (hescape _) (hcount _) hA)
  obtain ⟨i,j,hij,hj,heq⟩ := finite_range_collision_bounded (words A K) (fun i => (sig i).seq) (fun i => (sig i).mem)
  let u := (sig i).time
  let v := (sig j).time
  have hcuts : cut i < cut j := by dsimp [cut]; omega
  have hb : Boards 0 (align (cut i) s).board (align (cut j) s).board := by
    intro p hp
    change s.board (subPoint p (-(cut i),cut i)) = s.board (subPoint p (-(cut j),cut j))
    rw [hwhite _ (by dsimp [subPoint,cut]; omega), hwhite _ (by dsimp [subPoint,cut]; omega)]
  have ri : Replay 0 (align (cut i) s).board ((sig i).seq) (align (cut i) (run s u)) := (sig i).replay
  have rj : Replay 0 (align (cut j) s).board ((sig i).seq) (align (cut j) (run s v)) := by
    rw [heq]
    exact (sig j).replay
  have huv : u < v := by
    by_cases hn : v ≤ u
    · have ha := ri.final_position.1
      change -(cut i) + (run s u).pos.1 = 0 at ha
      have hz := rj.final_position.2 (u-v)
      rw [translate_run, ← run_add s v (u-v), show v+(u-v)=u by omega] at hz
      have hh := (align_east _ _).mp hz
      change cut j ≤ (run s u).pos.1 at hh
      omega
    · omega
  let d := cut j - cut i
  have hdp : 0 < d := by dsimp [d]; omega
  have hdK : d ≤ ((words A K).length : Int) := by dsimp [d,cut]; omega
  refine ⟨u,v-u,d,by omega,hdp,hdK,?_,?_⟩
  · intro n hn
    let k := n-u
    have hc := replay_agrees hb ri rj k
    rw [translate_run, translate_run, ← run_add s u k, ← run_add s v k,
      show u+k=n by dsimp [k]; omega,
      show v+k=n+(v-u) by dsimp [k]; omega] at hc
    obtain ⟨hpos,hdir,_⟩ := hc
    simp only [translate, addPoint, Prod.mk.injEq] at hpos hdir
    refine ⟨?_,hdir.symm⟩
    apply Prod.ext <;> dsimp [d] <;> omega
  · intro k
    have hs := ri.final_position.2 k
    have hc := read_of_agrees (replay_agrees hb ri rj k) hs
    have hrd : readColor (align (cut i) (run s u)) k = readColor (align (cut j) (run s v)) k := hc
    rw [translate_readColor, translate_readColor] at hrd
    have heq' : readColor s (u+k) = readColor s (v+k) := by
      simpa only [readColor, run_add s u k, run_add s v k] using hrd
    rw [show u+k+(v-u)=v+k by omega]
    exact heq'.symm

#print axioms finite_range_collision_bounded
#print axioms east_pumping_bounded
end LangtonsAnt.EastExcursionReplay
