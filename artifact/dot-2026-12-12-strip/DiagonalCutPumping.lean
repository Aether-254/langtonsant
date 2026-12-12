import EastExcursionTrace
import Highway

namespace LangtonsAnt.EastExcursionReplay

abbrev align (X : Int) (s : State) : State := translate (-X,X) s

theorem align_east (X : Int) (s : State) : East 0 (align X s) ↔ East X s := by
  change 0 ≤ -X + s.pos.1 ↔ X ≤ s.pos.1
  omega

theorem align_crossing (X : Int) (s : State) (e : Nat) :
    Crossing 0 (align X s) e ↔ Crossing X s e := by
  unfold Crossing
  rw [translate_run, translate_run, align_east, align_east]

theorem align_height (X : Int) (s : State) (e : Nat) : height (align X s) e = height s e := by
  unfold height
  rw [translate_run]
  change weight (addPoint (-X,X) (run s (e+1)).pos) = weight (run s (e+1)).pos
  rw [weight_addPoint]
  unfold weight
  omega

theorem Replay.final_position {X : Int} {b : Board} {hs : List Int} {s : State}
    (r : Replay X b hs s) : s.pos.1 = X ∧ ∀ k, East X (run s k) := by
  induction r with
  | last entry stay => exact ⟨congrArg Prod.fst entry.1,stay⟩
  | more _ _ _ ih => exact ih

def eastEntries (X : Int) (s : State) (T : Nat) : List Nat :=
  (List.range T).filter (fun e => decide ((run s e).pos.1 < X ∧ X ≤ (run s (e+1)).pos.1))

theorem mem_eastEntries {X : Int} {s : State} {T e : Nat} :
    e ∈ eastEntries X s T ↔ e < T ∧ Crossing X s e := by
  simp only [eastEntries, List.mem_filter, List.mem_range, decide_eq_true_eq, Crossing, East, Int.not_le]

def words (A : List Int) : Nat → List (List Int)
  | 0 => [[]]
  | k+1 => [] :: A.flatMap (fun a => (words A k).map (fun w => a :: w))

theorem mem_words {A : List Int} {K : Nat} {w : List Int} (hK : w.length ≤ K)
    (hw : ∀ h ∈ w, h ∈ A) : w ∈ words A K := by
  induction K generalizing w with
  | zero => have h : w = [] := List.eq_nil_of_length_eq_zero (by omega)
            simp [h, words]
  | succ K ih =>
    cases w with
    | nil => simp [words]
    | cons a w =>
      apply List.mem_cons_of_mem
      apply List.mem_flatMap.mpr
      refine ⟨a,hw a (by simp),List.mem_map.mpr ⟨w,?_,rfl⟩⟩
      exact ih (by simpa using hK) (fun h hh => hw h (List.mem_cons_of_mem _ hh))

theorem finite_range_collision {α : Type} (xs : List α) (f : Nat → α)
    (hf : ∀ n, f n ∈ xs) : ∃ i j, i < j ∧ f i = f j := by
  apply Classical.byContradiction
  intro h
  have hn : (List.range (xs.length+1)).Pairwise (fun i j => i ≠ j) :=
    List.nodup_iff_pairwise_ne.mp List.nodup_range
  have hi : ∀ {i j : Nat}, i ≠ j → f i ≠ f j := by
    intro i j hne heq
    apply h
    by_cases hj : i < j
    · exact ⟨i,j,hj,heq⟩
    · exact ⟨j,i,by omega,heq.symm⟩
  have hnd : ((List.range (xs.length+1)).map f).Nodup :=
    List.nodup_iff_pairwise_ne.mpr (hn.map f (fun _ _ h => hi h))
  have hsl : ((List.range (xs.length+1)).map f) ⊆ xs := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact hf i
  have hb := hnd.length_le_of_subset hsl
  simp only [List.length_map, List.length_range] at hb
  omega

structure Signature (s : State) (X : Int) (A : List Int) (K : Nat) where
  seq : List Int
  time : Nat
  replay : Replay 0 (align X s).board seq (align X (run s time))
  mem : seq ∈ words A K

theorem signature_exists {s : State} {X : Int} {A : List Int} {K : Nat}
    (h0 : ¬ East X s) (hescape : ∃ T, ∀ n, T ≤ n → East X (run s n))
    (hcount : ∀ T, (eastEntries X s T).length ≤ K)
    (hA : ∀ n, weight (run s n).pos ∈ A) : Nonempty (Signature s X A K) := by
  obtain ⟨T,hT⟩ := hescape
  obtain ⟨es,t,hpair,hm,_,hr⟩ := trace_replay 0 T (align X s)
    (fun h => h0 ((align_east X s).1 h)) (fun n hn => by
      rw [translate_run]
      exact (align_east X _).2 (hT n hn))
  have hl : es.length ≤ K := by
    have hn : es.Nodup := List.nodup_iff_pairwise_ne.mpr (hpair.imp (fun h => by omega))
    apply Nat.le_trans (hn.length_le_of_subset ?_) (hcount T)
    intro e he
    obtain ⟨h1,h2⟩ := hm e he
    exact mem_eastEntries.mpr ⟨h1,(align_crossing X s e).mp h2⟩
  have hs : es.map (height (align X s)) ∈ words A K := by
    apply mem_words (by simpa using hl)
    intro h hh
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hh
    rw [align_height]
    exact hA (e+1)
  exact ⟨⟨_,t,by simpa only [translate_run] using hr,hs⟩⟩

/-- Bounded entry lists and a finite height alphabet force a repeated
signature to the east of the initial support, hence a translating tail.
There is no claim about the particular period or drift magnitude. -/
theorem east_pumping (s : State) (A : List Int) (K : Nat) (X₀ : Int)
    (h0 : s.pos.1 < X₀) (hwhite : ∀ p : Point, X₀ ≤ p.1 → s.board p = false)
    (hescape : ∀ X : Int, ∃ T, ∀ n, T ≤ n → East X (run s n))
    (hcount : ∀ X T, (eastEntries X s T).length ≤ K)
    (hA : ∀ n, weight (run s n).pos ∈ A) :
    ∃ t p : Nat, ∃ m : Int, 0 < p ∧ 0 < m ∧ HighwayFrom s t p (m,-m) ∧
      ∀ j, readColor s (t+j+p) = readColor s (t+j) := by
  classical
  let cut : Nat → Int := fun i => X₀ + i
  let sig : (i : Nat) → Signature s (cut i) A K := fun i => Classical.choice
    (signature_exists (X := cut i) (fun h => by change X₀ + (i : Int) ≤ s.pos.1 at h; omega)
      (hescape _) (hcount _) hA)
  obtain ⟨i,j,hij,heq⟩ := finite_range_collision (words A K) (fun i => (sig i).seq) (fun i => (sig i).mem)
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
  refine ⟨u,v-u,d,by omega,hdp,?_,?_⟩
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

#print axioms signature_exists
#print axioms east_pumping
end LangtonsAnt.EastExcursionReplay
