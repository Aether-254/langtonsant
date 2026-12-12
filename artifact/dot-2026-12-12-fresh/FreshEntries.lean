import FreshConeSound
import FreshConeTable

/-! Pair each east crossing with **both** endpoints. Its exact height
fixes the source and target and their arrival axes. This gives unequal
symbol budgets, not just a bound on the total length. -/
namespace LangtonsAnt.DiagonalStrip.Fresh
open EastExcursionReplay

/-- Local certificate replaces the coarse bound at the first few
levels. In every case the count concerns the west-facing edge of p. -/
def fee (d : Nat) (v : Bool) : Nat :=
  if d = 2 ∧ v = false then 6
  else if d = 3 then (if v then 10 else 6)
  else if d = 4 then (if v then 10 else 15)
  else edge d v

theorem pay_limit {s : State} {o : Point} {d : Nat} {v : Bool} (n : Nat)
    (hw : ∀ t, weight (run s t).pos ≤ weight o+d)
    (hf : Clean s o d) (hv : upperColor s o = v) :
    (Cone.payments s o v n).length ≤ fee d v := by
  unfold fee
  split
  · rename_i hd; rcases hd with ⟨rfl,rfl⟩
    exact Cone.paid_bound (by decide) Cone.safe2_2 hw hf hv n
  split
  · rename_i hd; subst d
    cases v with
    | false => exact Cone.paid_bound (by decide) Cone.safe3_2 hw hf hv n
    | true => exact Cone.paid_bound (by decide) Cone.safe3_3 hw hf hv n
  split
  · rename_i hd; subst d
    cases v with
    | false => exact Cone.paid_bound (by decide) Cone.safe4_4 hw hf hv n
    | true => exact Cone.paid_bound (by decide) Cone.safe4_3 hw hf hv n
  have hh := loads_upper s (weight o+d) hw d o (by omega) hf n
  rw [hv] at hh
  cases v
  · exact hh.1
  · exact hh.2.1

def quota (W j : Nat) : Nat :=
  min (fee j true) (fee (W-(j+1)) false)

def slots (W r : Nat) : List Nat :=
  (List.range W).filter (fun j => decide (j%2 = r))

def mark (B : Int) (j : Nat) : Int := B + j + 1

def phase (s : State) (B : Int) : Nat := ((axisParity s-B)%2).toNat

theorem phase_cases (s : State) (B : Int) : phase s B = 0 ∨ phase s B = 1 := by
  unfold phase
  omega

theorem clean_visit {s : State} {B L : Int} {W : Nat}
    (hs : ∀ t, B ≤ weight (run s t).pos ∧ weight (run s t).pos ≤ B+W)
    (h0 : s.pos.1 < L) (hw : ∀ p : Point, L ≤ p.1 → s.board p = false)
    (p : Point) (hx : L+W ≤ p.1) (j n : Nat) (hj : j ≤ W) (hp : weight p = B+j) :
    (visitTimes s p n).length ≤ depth (min j (W-j)) (upperColor s p) := by
  have hc : Clean s p (min j (W-j)) := by
    intro q hq _
    exact ⟨hw q (by omega),fun he => by rw [he] at hq; omega⟩
  by_cases he : j ≤ W-j
  · rw [Nat.min_eq_left he] at hc ⊢
    exact visits_lower s B (fun t => (hs t).1) j p hp hc n
  · rw [Nat.min_eq_right (by omega : W-j ≤ j)] at hc ⊢
    exact visits_upper s (B+W) (fun t => (hs t).2) (W-j) p (by omega) hc n

theorem crossing_facts {s : State} {B X : Int} {e : Nat}
    (ha : Crossing X s e) :
    (run s e).pos.1 = X-1 ∧ (run s (e+1)).pos.1 = X ∧
    weight (run s e).pos = height s e - 1 ∧
    (weight (run s e).pos-B)%2 = (phase s B : Int) := by
  have he : EastEntry s (X-1) e := by
    unfold Crossing East at ha
    unfold EastEntry
    omega
  obtain ⟨hl,hr,hd⟩ := eastEntry_positions he
  refine ⟨hl,by omega,?_,?_⟩
  · have hm : (run s (e+1)).pos = move (run s e).pos (run s (e+1)).dir := rfl
    unfold height
    rw [hm, hd]
    simp only [weight, move]
    omega
  · have h := (eastEntry_parities (B := B) he).1
    unfold phase
    omega

theorem mem_slot {s : State} {B X : Int} {W e : Nat}
    (hs : ∀ t, B ≤ weight (run s t).pos ∧ weight (run s t).pos ≤ B+W)
    (ha : Crossing X s e) :
    ∃ j ∈ slots W (phase s B), height s e = mark B j := by
  obtain ⟨_,_,h,h'⟩ := crossing_facts (B := B) ha
  have hl := (hs e).1
  have hu : height s e ≤ B+W := (hs (e+1)).2
  refine ⟨(weight (run s e).pos-B).toNat,List.mem_filter.mpr
    ⟨List.mem_range.mpr (by omega),decide_eq_true (by omega)⟩,?_⟩
  unfold mark
  omega

/-- Each symbol consumes one visit at both its vertical source and its
horizontal destination. Either endpoint can be charged independently. -/
theorem symbol_quota {s : State} {B X L : Int} {W T : Nat}
    (hs : ∀ t, B ≤ weight (run s t).pos ∧ weight (run s t).pos ≤ B+W)
    (h0 : s.pos.1 < L) (hw : ∀ p : Point, L ≤ p.1 → s.board p = false)
    (hx : L+W+1 ≤ X)
    {es : List Nat} (hn : es.Nodup)
    (ha : ∀ e ∈ es, e < T ∧ Crossing X s e)
    {j : Nat} (hj : j ∈ slots W (phase s B)) :
    (es.map (height s)).count (mark B j) ≤ quota W j := by
  obtain ⟨hl,hp⟩ := List.mem_filter.mp hj
  have hjW : j < W := List.mem_range.mp hl
  have hjp : j%2 = phase s B := of_decide_eq_true hp
  let p : Point := (X-1,B+j-(X-1))
  let q : Point := (X,mark B j-X)
  have hwp : weight p = B+j := by simp only [p, weight]; omega
  have hwq : weight q = B+(↑(j+1) : Int) := by simp only [q, weight, mark]; omega
  have hax : axisParity s = 0 ∨ axisParity s = 1 := by unfold axisParity; omega
  unfold phase at hjp
  have hpv : upperColor s p = true := by
    unfold upperColor
    exact decide_eq_true (by omega)
  have hqh : upperColor s q = false := by
    unfold upperColor
    exact decide_eq_false (by omega)
  have hrot : ∀ t, weight (run (rotateState .south s) t).pos ≤ -B := by
    intro t
    rw [rotate_run]
    change -(run s t).pos.1 + -(run s t).pos.2 ≤ -B
    have h := (hs t).1
    unfold weight at h
    omega
  have hpf : Clean s p j := by
    intro a ha _
    dsimp only [p] at ha
    exact ⟨hw a (by omega),fun h => by rw [h] at ha; omega⟩
  have hqf : Clean s q (W-(j+1)) := by
    intro a ha _
    dsimp only [q] at ha
    exact ⟨hw a (by omega),fun h => by rw [h] at ha; omega⟩
  have hpl : weight (rotatePoint .south p) + j = -B := by
    change -p.1 + -p.2 + (j:Int) = -B
    unfold weight at hwp
    omega
  have hp' := pay_limit T (s := rotateState .south s)
    (fun t => by rw [hpl]; exact hrot t) hpf.halfturn ((upper_halfturn s p).trans hpv)
  have hq' := pay_limit (s := s) (o := q) (d := W-(j+1)) (T+1)
    (fun t => by have := (hs t).2; omega) hqf hqh
  change (via (rotateState .south s) (rotatePoint .south p) T
    (outgoing (rotateState .south s)) false).length ≤ fee j true at hp'
  change (via s q (T+1) (incoming s) false).length ≤ fee (W-(j+1)) false at hq'
  let ds := es.filter (fun t => height s t == mark B j)
  have hd : ds.Nodup := List.filter_sublist.nodup hn
  have hf (t : Nat) (ht : t ∈ ds) :
      t < T ∧ (run s t).pos = p ∧ (run s (t+1)).pos = q := by
    obtain ⟨he, hh⟩ := List.mem_filter.mp ht
    obtain ⟨htT,hc⟩ := ha t he
    have h : height s t = mark B j := eq_of_beq hh
    obtain ⟨hl',hr',hh',_⟩ := crossing_facts (B := B) hc
    refine ⟨htT,?_,?_⟩
    · apply Prod.ext
      · exact hl'
      · change (run s t).pos.2 = B+j-(X-1)
        unfold weight at hh'
        unfold mark at h
        omega
    · exact (crossing_pose hc).1.trans (by rw [h])
  rw [List.count_eq_length_filter,List.filter_map,List.length_map]
  change ds.length ≤ quota W j
  apply Nat.le_min.mpr
  constructor
  · refine Nat.le_trans (hd.length_le_of_subset ?_) hp'
    intro t ht
    obtain ⟨htT,htp,_⟩ := hf t ht
    have hdir := (crossing_pose (ha t (List.mem_filter.mp ht).1).2).2
    refine mem_via.mpr ⟨htT,?_,?_⟩
    · rw [rotate_run]
      exact congrArg (rotatePoint .south) htp
    · unfold outgoing incoming
      rw [rotate_run]
      change (!fromAbove (rotateDir .south (run s (t+1)).dir)) = false
      rw [hdir]
      rfl
  · have hsub : ds ⊆ (via s q (T+1) (incoming s) false).map (· - 1) := by
      intro t ht
      obtain ⟨htT,_,hh⟩ := hf t ht
      have hdir := (crossing_pose (ha t (List.mem_filter.mp ht).1).2).2
      refine List.mem_map.mpr ⟨t+1,mem_via.mpr ⟨by omega,hh,?_⟩,rfl⟩
      unfold incoming
      rw [hdir]
      rfl
    have h := hd.length_le_of_subset hsub
    rw [List.length_map] at h
    exact Nat.le_trans h hq'

/-- A signature with pointwise height budgets. -/
structure Ticket (s : State) (X B : Int) (W r : Nat) where
  seq : List Int
  time : Nat
  replay : Replay 0 (align X s).board seq (align X (run s time))
  letters : ∀ h ∈ seq, ∃ j ∈ slots W r, h = mark B j
  counts : ∀ j ∈ slots W r, seq.count (mark B j) ≤ quota W j

theorem ticket_exists {s : State} {B X L : Int} {W : Nat}
    (hs : ∀ t, B ≤ weight (run s t).pos ∧ weight (run s t).pos ≤ B+W)
    (h0 : s.pos.1 < L) (hw : ∀ p : Point, L ≤ p.1 → s.board p = false)
    (hx : L+W+1 ≤ X) (he : EscapesEast s) :
    Nonempty (Ticket s X B W (phase s B)) := by
  obtain ⟨T,hT⟩ := he X
  obtain ⟨es,t,hpair,ha,_,hr⟩ := trace_replay 0 T (align X s)
    (fun h => by have h' := (align_east X s).1 h; unfold East at h'; omega)
    (fun n hn => by
      rw [translate_run]
      exact (align_east X _).2 (Int.le_of_lt (hT _ hn)))
  have hn : es.Nodup := List.nodup_iff_pairwise_ne.mpr (hpair.imp (fun h => by omega))
  have haa (e : Nat) (h : e ∈ es) : e < T ∧ Crossing X s e :=
    ⟨(ha e h).1,(align_crossing X s e).mp (ha e h).2⟩
  have heq : height (align X s) = height s := funext (align_height _ _)
  rw [heq,translate_run] at hr
  refine ⟨⟨_,t,hr,?_,fun _ hj => symbol_quota hs h0 hw hx hn haa hj⟩⟩
  intro h hh
  obtain ⟨e,h',rfl⟩ := List.mem_map.mp hh
  exact mem_slot hs (haa _ h').2

theorem quotas_ten_zero : (slots 10 0).map (quota 10) = [0,3,10,6,1] := by decide +kernel
theorem quotas_ten_one : (slots 10 1).map (quota 10) = [3,10,15,6,1] := by decide +kernel

#print axioms symbol_quota
#print axioms ticket_exists
#print axioms quotas_ten_zero
#print axioms quotas_ten_one
end LangtonsAnt.DiagonalStrip.Fresh
