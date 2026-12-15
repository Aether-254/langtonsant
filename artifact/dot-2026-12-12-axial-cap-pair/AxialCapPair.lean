import AxialPressureClock

namespace LangtonsAnt.AxialRails
open TwoCellAxial Search

theorem cap_pair_frame {P : Nat} {w : Nat → Bool} {B U cb cu : Nat}
    (hB : Stream.Closed (Stream.start true root B cb))
    (hU : Stream.Closed (Stream.start false root U cu))
    (h : ConsistentWord P w) (hd : wordDrift P w=(2,0))
    {l u : Int} (hlen : (B:Int)+(U:Int)+2≤u-l)
    (hl : nCnt P w (l-1)=0) (hu : nCnt P w u=0)
    (hp : ∀ y, l≤y → y<u → 0<nCnt P w y) :
    let k := (u-l-((B:Int)+(U:Int)+2)).toNat
    cb+cu+2 ≤ P/4 ∧ cb+cu+2+2*k ≤ P/4+1 := by
  have hm8 := (drift_two_zero_mod_eight h hd).1
  have h108 := east_period_ge_108 h hd
  let m : Int := P/8
  have hm : (P:Int) = 8*m+4 := by unfold m; omega
  have hm' : 4≤m := by omega
  have hb := chain_from_bottom h hd hm (y:=l) (n:=B+1)
    (fun j hj hk => hp j hj (by omega))
  have ht := chain_from_top h hd hm (y:=u) (n:=U+1)
    (fun j hj hk => hp j (by omega) hk)
  rw [cut_zero h hd m _ hl] at hb
  rw [cut_zero h hd m _ hu] at ht
  have hlo := traffic_bound hm' (Stream.close_start hB) hb
  have hhi := traffic_bound hm' (Stream.close_start hU) ht
  let k := (u-l-((B:Int)+(U:Int)+2)).toNat
  have hs : (k:Int)=u-l-((B:Int)+(U:Int)+2) := by dsimp [k]; omega
  have hmid := traffic_density h hd (l+↑(B+1 : Nat)) k
    (fun j hj hk => hp j (by omega) (by omega))
  have htot := traffic_le_total h hd l (B+1+k+(U+1))
    (fun j hj hk => hp j hj (by omega))
  rw [traffic_append,traffic_append P w l (B+1) k,
    ← traffic_reverse P w (l+↑(B+1+k : Nat)) (U+1),
    show l+↑(B+1+k : Nat)+↑(U+1 : Nat)=u by omega] at htot
  change cb+cu+2 ≤ P/4 ∧ cb+cu+2+2*k ≤ P/4+1
  omega

theorem east_period_of_cap_pair {P : Nat} {w : Nat → Bool} {B U cb cu : Nat}
    (hB : Stream.Closed (Stream.start true root B cb))
    (hU : Stream.Closed (Stream.start false root U cu))
    (hwide : B+U+2≤9) (h : ConsistentWord P w) (hd : wordDrift P w=(2,0)) :
    4*(cb+cu+2) ≤ P := by
  obtain ⟨l,u,hlen,hl,hu,hp,_⟩ := cut_frame_nine h hd
  have hcap := (cap_pair_frame hB hU h hd (by omega) hl hu hp).1
  omega

theorem _root_.LangtonsAnt.ConsistentWord.twoCellAxial_period_of_cap_pair {P : Nat} {w : Nat → Bool}
    {B U cb cu : Nat} (hB : Stream.Closed (Stream.start true root B cb))
    (hU : Stream.Closed (Stream.start false root U cu)) (hwide : B+U+2≤9)
    (h : ConsistentWord P w) (hd : TwoCellAxialDrift (wordDrift P w)) :
    4*(cb+cu+2) ≤ P := by
  obtain ⟨r,hr⟩ := exists_rotate_of_twoCellAxial hd
  obtain ⟨a,ha,hdir⟩ := UnitDiagonal.ConsistentWord.exists_phase_dir h h.pos_period r
  obtain ⟨hc,_,he⟩ := h.growth_shift a
  apply east_period_of_cap_pair hB hU hwide hc
  rw [he,repeatWord_trace w (Nat.le_of_lt ha),hdir,← hr,rotatePoint_inverse]

theorem periodic_tail_twoCellAxial_period_of_cap_pair {s : State} {T P : Nat} {v : Point}
    {B U cb cu : Nat} (hB : Stream.Closed (Stream.start true root B cb))
    (hU : Stream.Closed (Stream.start false root U cu)) (hwide : B+U+2≤9)
    (hf : FiniteSupport s.board) (hp : 0<P) (hv : TwoCellAxialDrift v)
    (h : HighwayFrom s T P v) : 4*(cb+cu+2)≤P := by
  apply (periodic_tail_consistent_at_start hf hp h).twoCellAxial_period_of_cap_pair hB hU hwide
  rw [UnitDiagonal.wordDrift_of_highway h]
  exact twoCellAxial_rotatePoint _ hv

theorem axial_period_ge_164_of_cap_pair {s : State} {T P : Nat} {v : Point}
    (hB : Stream.Closed (Stream.start true root 5 17))
    (hU : Stream.Closed (Stream.start false root 2 21))
    (h : HighwayFrom s T P v) (hf : FiniteSupport s.board) (hp : 0<P)
    (hv : v.1=0 ∨ v.2=0) : 164≤P := by
  by_cases he : P<164
  · have ht := Period104Certified.axial_drift_below_168
      Period104Certified.clock42_checked hf hp (by omega) h hv
    have hc := periodic_tail_twoCellAxial_period_of_cap_pair hB hU (by decide) hf hp ht h
    have hm := (periodic_tail_twoCellAxial_mod_eight hf hp ht h).1
    omega
  · omega

theorem axial_period_ge_168_of_stronger_cap_pair {s : State} {T P : Nat} {v : Point}
    (hB : Stream.Closed (Stream.start true root 5 19))
    (hU : Stream.Closed (Stream.start false root 2 21))
    (h : HighwayFrom s T P v) (hf : FiniteSupport s.board) (hp : 0<P)
    (hv : v.1=0 ∨ v.2=0) : 168≤P := by
  by_cases he : P<168
  · have ht := Period104Certified.axial_drift_below_168
      Period104Certified.clock42_checked hf hp he h hv
    have hc := periodic_tail_twoCellAxial_period_of_cap_pair hB hU (by decide) hf hp ht h
    omega
  · omega

#print axioms cap_pair_frame
#print axioms east_period_of_cap_pair
#print axioms LangtonsAnt.ConsistentWord.twoCellAxial_period_of_cap_pair
#print axioms periodic_tail_twoCellAxial_period_of_cap_pair
#print axioms axial_period_ge_164_of_cap_pair
#print axioms axial_period_ge_168_of_stronger_cap_pair
end LangtonsAnt.AxialRails
