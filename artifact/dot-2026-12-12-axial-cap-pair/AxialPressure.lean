import TwoAxialSaturation
import NinePeriod
namespace LangtonsAnt

namespace AxialRails
open TwoCellAxial Search

theorem frame_width_cost_of_caps {P : Nat} {w : Nat → Bool}
    (h14 : Stream.Closed (Stream.start true root 4 14))
    (h21 : Stream.Closed (Stream.start false root 2 21))
    (h : ConsistentWord P w) (hd : wordDrift P w = (2,0))
    {l u : Int} (hlen : u-l ≥ 8) (hl : nCnt P w (l-1) = 0) (hu : nCnt P w u = 0)
    (hp : ∀ y, l ≤ y → y < u → 0 < nCnt P w y) :
    8*(u-l)+80 ≤ (P:Int) := by
  have hmod := (drift_two_zero_mod_eight h hd).1
  have h108 := east_period_ge_108 h hd
  let m : Int := P/8
  have hm : (P:Int) = 8*m+4 := by unfold m; omega
  have hm' : 4 ≤ m := by omega
  have hb := chain_from_bottom h hd hm (y:=l) (n:=5)
      (fun j hj hk => hp j hj (by omega))
  have ht := chain_from_top h hd hm (y:=u) (n:=3)
      (fun j hj hk => hp j (by omega) hk)
  rw [cut_zero h hd m _ hl] at hb
  rw [cut_zero h hd m _ hu] at ht
  have h₁ := traffic_bound hm' (Stream.close_start h14) hb
  have h₂ := traffic_bound hm' (Stream.close_start h21) ht
  let k := (u-l-8).toNat
  have hh : u-l=8+(k:Int) := by unfold k; omega
  have h₃ := traffic_density h hd (l+5) k (fun j hj hk => hp j (by omega) (by omega))
  have hall := traffic_le_total h hd l (5+k+3)
    (fun j hj hk => hp j hj (by omega))
  rw [traffic_append,traffic_append P w l 5 k,
      ← traffic_reverse P w (l+↑(5+k : Nat)) 3,
      show l+↑(5+k : Nat)+↑(3:Nat)=u by omega,
      show l+↑(5:Nat)=l+5 by omega] at hall
  omega

theorem east_period_ge_156_of_caps {P : Nat} {w : Nat → Bool}
    (h14 : Stream.Closed (Stream.start true root 4 14))
    (h21 : Stream.Closed (Stream.start false root 2 21))
    (h : ConsistentWord P w) (hd : wordDrift P w = (2,0)) : 156 ≤ P := by
  obtain ⟨l,u,hs,hl,hu,hp,_⟩ := cut_frame_nine h hd
  have := frame_width_cost_of_caps h14 h21 h hd (l:=l) (u:=u) (by omega) hl hu hp
  have hom := (drift_two_zero_mod_eight h hd).1
  omega

end AxialRails

theorem ConsistentWord.twoCellAxial_period_ge_156_of_caps {P : Nat} {w : Nat → Bool}
    (h14 : AxialRails.Search.Stream.Closed (AxialRails.Search.Stream.start true AxialRails.Search.root 4 14))
    (h21 : AxialRails.Search.Stream.Closed (AxialRails.Search.Stream.start false AxialRails.Search.root 2 21))
    (h : ConsistentWord P w) (hd : TwoCellAxialDrift (wordDrift P w)) : 156 ≤ P := by
  obtain ⟨r,hr⟩ := TwoCellAxial.exists_rotate_of_twoCellAxial hd
  obtain ⟨a,ha,hdir⟩ := UnitDiagonal.ConsistentWord.exists_phase_dir h h.pos_period r
  obtain ⟨hc,_,he⟩ := h.growth_shift a
  apply AxialRails.east_period_ge_156_of_caps h14 h21 hc
  rw [he,repeatWord_trace w (Nat.le_of_lt ha),hdir,← hr,rotatePoint_inverse]

theorem periodic_tail_twoCellAxial_period_ge_156_of_caps {s : State} {T P : Nat} {v : Point}
    (h14 : AxialRails.Search.Stream.Closed (AxialRails.Search.Stream.start true AxialRails.Search.root 4 14))
    (h21 : AxialRails.Search.Stream.Closed (AxialRails.Search.Stream.start false AxialRails.Search.root 2 21))
    (hs : FiniteSupport s.board) (hP : 0 < P) (hv : TwoCellAxialDrift v)
    (h : HighwayFrom s T P v) : 156 ≤ P := by
  apply (periodic_tail_consistent_at_start hs hP h).twoCellAxial_period_ge_156_of_caps h14 h21
  rw [UnitDiagonal.wordDrift_of_highway h]
  exact TwoCellAxial.twoCellAxial_rotatePoint _ hv

theorem HighwayFrom.axial_period_ge_152_of_caps {s : State} {T P : Nat} {v : Point}
    (h14 : AxialRails.Search.Stream.Closed (AxialRails.Search.Stream.start true AxialRails.Search.root 4 14))
    (h21 : AxialRails.Search.Stream.Closed (AxialRails.Search.Stream.start false AxialRails.Search.root 2 21))
    (h : HighwayFrom s T P v) (hf : FiniteSupport s.board) (hp : 0<P)
    (hv : v.1=0 ∨ v.2=0) : 152≤P := by
  by_cases ht : TwoCellAxialDrift v
  · have := periodic_tail_twoCellAxial_period_ge_156_of_caps h14 h21 hf hp ht h
    omega
  · obtain ⟨hpos,hdir⟩ := h T (Nat.le_refl _)
    have hpar := (axisParity_run s (T+P)).trans (axisParity_run s T).symm
    unfold axisParity weight at hpar
    rw [hpos,hdir] at hpar
    simp only at hpar
    have hs := h.thirty_eight_mul_linf hf
    have hz := h.drift_ne_zero hp
    have hn : v.1≠0 ∨ v.2≠0 := by
      by_cases hh : v.1=0
      · exact .inr (fun he => hz (Prod.ext hh he))
      · exact .inl hh
    unfold TwoCellAxialDrift at ht
    omega

theorem ConsistentWord.axial_period_ge_152_of_caps {P : Nat} {w : Nat → Bool}
    (h14 : AxialRails.Search.Stream.Closed (AxialRails.Search.Stream.start true AxialRails.Search.root 4 14))
    (h21 : AxialRails.Search.Stream.Closed (AxialRails.Search.Stream.start false AxialRails.Search.root 2 21))
    (h : ConsistentWord P w) (hv : (wordDrift P w).1=0 ∨ (wordDrift P w).2=0) : 152≤P :=
  (h.realization_highway h.period_pos).axial_period_ge_152_of_caps h14 h21 (wordRealization_finite P w) h.period_pos hv

#print axioms AxialRails.frame_width_cost_of_caps
#print axioms AxialRails.east_period_ge_156_of_caps
#print axioms ConsistentWord.twoCellAxial_period_ge_156_of_caps
#print axioms periodic_tail_twoCellAxial_period_ge_156_of_caps
#print axioms HighwayFrom.axial_period_ge_152_of_caps
#print axioms ConsistentWord.axial_period_ge_152_of_caps

end LangtonsAnt
