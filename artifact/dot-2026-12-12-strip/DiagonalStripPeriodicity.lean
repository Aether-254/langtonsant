import DiagonalCutPumping
import DiagonalStripVisits

/-! Finite-support diagonal strip-confinement forces a translating periodic
orbit, without assuming a bound on retreat or on the shape of the visited
support. The conclusion is not a classification of the resulting word. -/

namespace LangtonsAnt.DiagonalStrip

open EastExcursionReplay

def TranslatingTail (s : State) : Prop :=
  ∃ t p : Nat, ∃ m : Int, 0 < p ∧ m ≠ 0 ∧ HighwayFrom s t p (m,-m) ∧
    ∀ j, readColor s (t+j+p) = readColor s (t+j)

theorem fresh_east_cut {s : State} (hf : FiniteSupport s.board) :
    ∃ X : Int, s.pos.1 < X ∧ ∀ p : Point, X ≤ p.1 → s.board p = false := by
  obtain ⟨cells, hcells⟩ := hf
  have le : ∃ a : Int, ∀ p ∈ cells, p.1 < a := by
    clear hcells
    induction cells with
    | nil => exact ⟨0, by simp⟩
    | cons q qs ih =>
      obtain ⟨a, ha⟩ := ih
      refine ⟨max (q.1 + 1) a, ?_⟩
      intro p hp
      rcases List.mem_cons.mp hp with h | h
      · subst p; omega
      · have := ha p h; omega
  obtain ⟨a,ha⟩ := le
  refine ⟨max (s.pos.1 + 1) a, by omega, ?_⟩
  intro p hp
  cases hb : s.board p with
  | false => rfl
  | true => have := ha p (hcells p hb); omega

theorem strict_cut_bound (s : State) (B : Int) (W : Nat)
    (hs : ∀ t, B ≤ weight (run s t).pos ∧ weight (run s t).pos ≤ B+W)
    (X : Int) (T : Nat) : (eastEntries X s T).length ≤ columnVisitBound W := by
  have hn : (eastEntries X s T).Nodup := List.filter_sublist.nodup List.nodup_range
  apply Nat.le_trans (hn.length_le_of_subset (l₂ := eastEntryTimes s (X-1) T) ?_)
    (eastEntryTimes_length_le s B W hs (X-1) T)
  intro e he
  obtain ⟨heT, h⟩ := mem_eastEntries.mp he
  apply mem_eastEntryTimes.mpr
  refine ⟨heT,?_⟩
  unfold Crossing East at h
  unfold EastEntry
  omega

theorem east_strip_tail (s : State) (B : Int) (W : Nat)
    (hf : FiniteSupport s.board)
    (hs : ∀ t, B ≤ weight (run s t).pos ∧ weight (run s t).pos ≤ B+W)
    (he : EscapesEast s) : TranslatingTail s := by
  obtain ⟨X,h0,hw⟩ := fresh_east_cut hf
  let A := (List.range (W+1)).map (fun j : Nat => B+(j:Int))
  have hA (t : Nat) : weight (run s t).pos ∈ A := by
    obtain ⟨hl,hu⟩ := hs t
    apply List.mem_map.mpr
    let j := (weight (run s t).pos-B).toNat
    have hj : (j : Int) = weight (run s t).pos-B := Int.toNat_of_nonneg (by omega)
    exact ⟨j,List.mem_range.mpr (by omega),by omega⟩
  have hE (Y : Int) : ∃ T, ∀ n, T ≤ n → East Y (run s n) := by
    obtain ⟨T,hT⟩ := he Y
    exact ⟨T,fun n hn => by have := hT n hn; unfold East; omega⟩
  obtain ⟨t,p,m,hp,hm,hh,hr⟩ := east_pumping s A (columnVisitBound W) X h0 hw hE
    (strict_cut_bound s B W hs) hA
  exact ⟨t,p,m,hp,by omega,hh,hr⟩

theorem rotate_south_twice (s : State) : rotateState .south (rotateState .south s) = s :=
  rotateState_inverse .south s

theorem tail_unrotate_south {s : State} (h : TranslatingTail (rotateState .south s)) :
    TranslatingTail s := by
  obtain ⟨t,p,m,hp,hm,hh,hr⟩ := h
  have h' := hh.rotate .south
  rw [rotate_south_twice] at h'
  refine ⟨t,p,-m,hp,by omega,h',?_⟩
  intro j
  simpa only [rotate_readColor] using hr j

theorem strip_translating_tail (s : State) (B : Int) (W : Nat)
    (hf : FiniteSupport s.board)
    (hs : ∀ t, B ≤ weight (run s t).pos ∧ weight (run s t).pos ≤ B+W) :
    TranslatingTail s := by
  rcases strip_escapes_one_end s B W hs with h | h
  · exact east_strip_tail s B W hf hs h
  · apply tail_unrotate_south
    apply east_strip_tail (rotateState .south s) (-B-W) W (finiteSupport_rotate hf .south)
    · intro t
      rw [rotate_run]
      obtain ⟨hlo,hhi⟩ := hs t
      change -B-(W:Int) ≤ -(run s t).pos.1 + -(run s t).pos.2 ∧
        -(run s t).pos.1 + -(run s t).pos.2 ≤ -B-(W:Int)+(W:Int)
      unfold weight at hlo hhi
      omega
    · intro x
      obtain ⟨N,hN⟩ := h (-x)
      refine ⟨N,?_⟩
      intro t ht
      rw [rotate_run]
      change x < -(run s t).pos.1
      have := hN t ht
      omega

theorem translatingTail_of_suffix {s : State} {T : Nat} (h : TranslatingTail (run s T)) :
    TranslatingTail s := by
  obtain ⟨t,p,m,hp,hm,hh,hr⟩ := h
  refine ⟨T+t,p,m,hp,hm,?_,?_⟩
  · intro n hn
    have h := hh (n-T) (by omega)
    rw [← run_add, ← run_add, show T+(n-T+p)=n+p by omega, show T+(n-T)=n by omega] at h
    exact h
  · intro j
    have h := hr j
    unfold readColor at h ⊢
    rw [← run_add, ← run_add, show T+(t+j+p)=T+t+j+p by omega, show T+(t+j)=T+t+j by omega] at h
    exact h

/-- Any finite-support orbit eventually confined to finitely many consecutive
`x+y` layers is eventually a nonzero diagonal translation of fixed period
and periodic read colors. No bound on the time at which that occurs is used. -/
theorem eventual_strip_translating_tail (s : State) (B : Int) (W T : Nat)
    (hf : FiniteSupport s.board)
    (hs : ∀ n, T ≤ n → B ≤ weight (run s n).pos ∧ weight (run s n).pos ≤ B+W) :
    TranslatingTail s := by
  apply translatingTail_of_suffix (T := T)
  apply strip_translating_tail (run s T) B W (finiteSupport_run s hf T)
  intro n
  rw [← run_add]
  exact hs _ (by omega)


private theorem fold_max_contains {l : List Nat} {x : Nat} (h : x ∈ l) :
    x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl | hh
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hh) (Nat.le_max_right _ _)

theorem tail_weights_phase {s : State} {T P : Nat} {m : Int} (hp : 0 < P)
    (h : HighwayFrom s T P (m,-m)) (k : Nat) :
    weight (run s (T+k)).pos = weight (run s (T+k%P)).pos := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hk : k < P
    · rw [Nat.mod_eq_of_lt hk]
    · have hl : k-P < k := by omega
      have hsum : T+(k-P)+P = T+k := by omega
      have hm : k % P = (k-P) % P := by
        calc
          _ = ((k-P)+P) % P := by rw [Nat.sub_add_cancel (by omega : P ≤ k)]
          _ = _ := Nat.add_mod_right _ _
      have hd := (h (T+(k-P)) (by omega)).1
      rw [hsum] at hd
      have he : weight (run s (T+k)).pos = weight (run s (T+(k-P))).pos := by
        rw [hd]; unfold weight; simp only []; omega
      rw [he,ih (k-P) hl,hm]

theorem translating_tail_eventually_strip {s : State} (h : TranslatingTail s) :
    ∃ B : Int, ∃ W T : Nat,
      ∀ n, T ≤ n → B ≤ weight (run s n).pos ∧ weight (run s n).pos ≤ B+W := by
  obtain ⟨T,P,m,hP,_,hh,_⟩ := h
  let A := (List.range P).map fun j => (weight (run s (T+j)).pos).natAbs
  let M := A.foldr max 0
  refine ⟨-(M:Int),2*M,T,?_⟩
  intro n hn
  let k := n-T
  have h1 : weight (run s n).pos = weight (run s (T+k%P)).pos := by
    have hp := tail_weights_phase hP hh k
    rw [show T+k=n by dsimp [k]; omega] at hp
    exact hp
  have h2 : (weight (run s (T+k%P)).pos).natAbs ≤ M :=
    fold_max_contains (List.mem_map.mpr ⟨k%P,List.mem_range.mpr (Nat.mod_lt _ hP),rfl⟩)
  rw [h1]
  let v := weight (run s (T+k%P)).pos
  change -(M:Int) ≤ v ∧ v ≤ -(M:Int) + ((2*M:Nat):Int)
  have habs : (v.natAbs : Int) ≤ M := Int.ofNat_le.mpr h2
  have hupper : v ≤ (v.natAbs : Int) := Int.le_natAbs
  have hlower : -v ≤ (v.natAbs : Int) := by simpa only [Int.natAbs_neg] using (Int.le_natAbs (a := -v))
  omega

/-- For finite-support states, eventual bounded diagonal levels and a
nonzero translating periodic tail in that direction are equivalent. -/
theorem eventual_strip_iff_translating_tail (s : State) (hf : FiniteSupport s.board) :
    (∃ B : Int, ∃ W T : Nat,
      ∀ n, T ≤ n → B ≤ weight (run s n).pos ∧ weight (run s n).pos ≤ B+W) ↔
      TranslatingTail s := by
  constructor
  · rintro ⟨B,W,T,h⟩
    exact eventual_strip_translating_tail s B W T hf h
  · exact translating_tail_eventually_strip

#print axioms strict_cut_bound
#print axioms east_strip_tail
#print axioms strip_translating_tail
#print axioms eventual_strip_translating_tail
#print axioms eventual_strip_iff_translating_tail

end LangtonsAnt.DiagonalStrip
