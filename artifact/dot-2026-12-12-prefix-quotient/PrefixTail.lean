import PrefixBoard

/-!
# Compressing the discarded prefix into its east board

The remaining signature is padded only to its residual quotas. Two equal
codes have identical east boards, even though the discarded excursions
may differ. Deterministic replay therefore identifies the complete final
excursions and their future tails.
-/

namespace LangtonsAnt.DiagonalStrip.Fresh.Prefix
open WhiteBarrier WhiteBarrier.RecordCorner EastExcursionReplay

variable {s : State} {X B L : Int} {r : Row}

theorem region_of_cut (hf : FiniteSupport s.board) (hs : confined s B)
    (he : EscapesEast s) (h0 : s.pos.1 < L) (hw : ∀ p : Point, L ≤ p.1 → s.board p = false)
    (hx : L+11 ≤ X) : Region s X B L := by
  have ha := tight_strip_axis s hf B 0 (fun t _ => hs t)
  refine ⟨hs,h0,hw,hx,by unfold phase; omega,?_,he⟩
  intro Y hY t ht
  refine first_east_six s Y B ha (by omega) ?_ t ht (fun j _ => (hs j).1)
  intro p hp
  obtain ⟨_,h1,h2⟩ := hp
  exact hw _ (by omega)

def codes (B : Int) (T : Table) : List (Row × List Int) :=
  T.rows.flatMap fun r =>
    (filled letters B (capacity r) (mass letters (capacity r))).map fun z => (r,z)

theorem codes_length (B : Int) (T : Table) : (codes B T).length = cost T := by
  unfold codes cost
  induction T.rows with
  | nil => rfl
  | cons r rs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_map,
        filled_length letters _ _ (slots_nodup 10 1),ih,List.map_cons,List.sum_cons]

structure Tail (s : State) (X B : Int) (T : Table) where
  row : Row
  start : Nat
  last : Nat
  seq : List Int
  pad : List Int
  mem : (row,seq++pad) ∈ codes B T
  board : Matches (run s start) X B row.bits
  replay : Replay 0 (align X (run s start)).board seq (align X (run s last))

theorem tail_exists (a : Region s X B L) {T : Table} (ht : reachable s X B T) :
    Nonempty (Tail s X B T) := by
  obtain ⟨r,⟨_,t,past,hwest,hboard,_,hn,hpast,hquota⟩,hmem⟩ := ht
  obtain ⟨N,hN⟩ := a.escape X
  let u := run s t
  obtain ⟨es,k,hpair,ha,_,hr⟩ := trace_replay 0 N (align X u)
    (fun h => by
      have h' := (align_east X u).mp h
      change X ≤ (run s t).pos.1 at h'
      omega)
    (fun n hn => by
      rw [translate_run]
      apply (align_east X _).mpr
      dsimp only [u]
      rw [← run_add]
      exact Int.le_of_lt (hN _ (by omega)))
  let future := es.map (fun i => t+i)
  have hfuture : ∀ e ∈ future, t ≤ e ∧ e < t+N ∧ Crossing X s e := by
    intro e he
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp he
    obtain ⟨hlt,hcross⟩ := ha j hj
    have hf := (align_crossing X u j).mp hcross
    refine ⟨by omega,by omega,?_⟩
    simpa only [Crossing,u,← Nat.add_assoc,←run_add] using hf
  have hn' : future.Nodup :=
    List.nodup_iff_pairwise_ne.mpr (hpair.map (fun i => t+i) (fun h => by omega))
  have hd : (past++future).Nodup := by
    refine List.nodup_append.mpr ⟨hn,hn',?_⟩
    intro i hi j hj
    have := (hpast i hi).1
    have := (hfuture j hj).1
    omega
  have hc : ∀ e ∈ past++future, e < t+N ∧ Crossing X s e := by
    intro e he
    rcases List.mem_append.mp he with hp|hf
    · have := hpast e hp
      exact ⟨by omega,this.2⟩
    · exact (hfuture e hf).2
  have hletters : ∀ h ∈ future.map (height s), ∃ j ∈ letters, h = mark B j := by
    intro h hh
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hh
    have hx := mem_slot (W:=10) a.strip (hfuture e he).2.2
    rw [a.parity] at hx
    exact hx
  have hcount : ∀ j ∈ letters, (future.map (height s)).count (mark B j) ≤ capacity r j := by
    intro j hj
    have hq := hquota j hj
    have hlim := symbol_quota (W:=10) (j:=j) a.strip a.start a.clean
      (by have := a.far; omega) hd hc (by rw [a.parity]; exact hj)
    rw [List.map_append,List.count_append] at hlim
    omega
  obtain ⟨z,hz⟩ := pad (slots_nodup 10 1) hletters hcount
  have he : future.map (height s) = es.map (height (align X u)) := by
    unfold future
    rw [List.map_map]
    apply List.map_congr_left
    intro i _
    rw [align_height]
    change height s (t+i) = height (run s t) i
    rw [height,height,←run_add,←Nat.add_assoc]
  refine ⟨⟨r,t,t+k,future.map (height s),z,?_,hboard,?_⟩⟩
  · exact List.mem_flatMap.mpr ⟨r,Table.mem hmem,List.mem_map.mpr ⟨_,hz,rfl⟩⟩
  · rw [he,run_add]
    rw [translate_run] at hr
    exact hr

private theorem aligned_bit {u : State} {b : Nat} (ha : Matches u X B b)
    (p : Point) (hp : 0 ≤ p.1) :
    (align X u).board p = bit b p.1 (weight p-B) := by
  change u.board (subPoint p (-X,X)) = _
  rw [ha _ (by simp only [subPoint]; omega)]
  have hx : (subPoint p (-X,X)).1-X = p.1 := by simp only [subPoint]; omega
  have hy : weight (subPoint p (-X,X)) = weight p := by
    simp only [weight,subPoint]; omega
  rw [hx,hy]

def Tail.code {T : Table} (z : Tail s X B T) : Row × List Int := (z.row,z.seq++z.pad)

/-- Code equality identifies the future trajectory starting with the final
entry, not the deleted prefix. No reachability assumptions on the other
entries of the finite code pool are needed. -/
theorem Tail.pump {T : Table} {Y : Int}
    (a : Tail s X B T) (b : Tail s Y B T) (hxy : X < Y) (hcode : a.code = b.code) :
    a.last < b.last ∧ HighwayFrom s a.last (b.last-a.last) (Y-X,-(Y-X)) ∧
      ∀ j, readColor s (a.last+j+(b.last-a.last)) = readColor s (a.last+j) := by
  have hb : Boards 0 (align X (run s a.start)).board (align Y (run s b.start)).board := by
    intro p hp
    have he : a.row = b.row := congrArg Prod.fst hcode
    rw [aligned_bit a.board p hp,aligned_bit b.board p hp,he]
  have heq := padded_replay_injective (z:=a.pad) (w:=b.pad) hb a.replay b.replay
    (congrArg Prod.snd hcode)
  have ri := a.replay
  have rj := b.replay
  rw [← heq] at rj
  have huv : a.last < b.last := by
    by_cases hn : b.last ≤ a.last
    · have ha := ri.final_position.1
      change -X + (run s a.last).pos.1 = 0 at ha
      have hz := rj.final_position.2 (a.last-b.last)
      rw [translate_run,←run_add s b.last,show b.last+(a.last-b.last)=a.last by omega] at hz
      have hh := (align_east _ _).mp hz
      change Y ≤ (run s a.last).pos.1 at hh
      omega
    · omega
  refine ⟨huv,?_,?_⟩
  · intro n hn
    let k := n-a.last
    have hc := replay_agrees hb ri rj k
    rw [translate_run,translate_run,←run_add s a.last k,←run_add s b.last k,
      show a.last+k=n by dsimp [k]; omega,
      show b.last+k=n+(b.last-a.last) by dsimp [k]; omega] at hc
    obtain ⟨hpos,hdir,_⟩ := hc
    simp only [translate,addPoint,Prod.mk.injEq] at hpos hdir
    refine ⟨?_,hdir.symm⟩
    apply Prod.ext <;> dsimp <;> omega
  · intro k
    have hs := ri.final_position.2 k
    have hc := read_of_agrees (replay_agrees hb ri rj k) hs
    have hrd : readColor (align X (run s a.last)) k = readColor (align Y (run s b.last)) k := hc
    rw [translate_readColor,translate_readColor] at hrd
    have heq' : readColor s (a.last+k) = readColor s (b.last+k) := by
      simpa only [readColor,run_add s a.last k,run_add s b.last k] using hrd
    rw [show a.last+k+(b.last-a.last)=b.last+k by omega]
    exact heq'.symm

def Capped (s : State) (K : Nat) : Prop :=
  ∃ t P : Nat, ∃ m : Int, 0 < P ∧ m ≠ 0 ∧ m.natAbs ≤ K ∧
    HighwayFrom s t P (m,-m) ∧ ∀ j, readColor s (t+j+P) = readColor s (t+j)

/-- The bound only uses coverage, so the same proof works for a different
finite reachable frontier, with a different computational budget. -/
theorem compress_east (s : State) (B : Int) (hf : FiniteSupport s.board) (hs : confined s B)
    (he : EscapesEast s) {T : Table}
    (hT : ∀ {X L}, Region s X B L → reachable s X B T) :
    Capped s (cost T) := by
  classical
  obtain ⟨L,h0,hw⟩ := fresh_east_cut hf
  let cut (i : Nat) := L+11+i
  have ha (i : Nat) := region_of_cut (X:=cut i) hf hs he h0 hw (by dsimp [cut]; omega)
  let sig : (i : Nat) → Tail s (cut i) B T := fun i =>
    Classical.choice (tail_exists (ha i) (hT (ha i)))
  obtain ⟨i,j,hij,hj,hcode⟩ := finite_range_collision_bounded (codes B T)
    (fun i => (sig i).code) (fun i => (sig i).mem)
  rw [codes_length] at hj
  have hcuts : cut i < cut j := by dsimp only [cut]; omega
  obtain ⟨huv,hh,hr⟩ := (sig i).pump (sig j) hcuts hcode
  exact ⟨_,_,_,by omega,by omega,by dsimp [cut]; omega,hh,hr⟩

#print axioms tail_exists
#print axioms codes_length
#print axioms Tail.pump
#print axioms compress_east

end LangtonsAnt.DiagonalStrip.Fresh.Prefix
