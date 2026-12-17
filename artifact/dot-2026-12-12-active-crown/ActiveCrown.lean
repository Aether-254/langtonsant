import ActiveGrowth

/-!
# The full canonical phase price is also the active price

All unqueried black sites can be dropped. This changes the board
but not a single future pose or read, so the old whole-board
extremal calculation applies to the active sites exactly.
-/
namespace LangtonsAnt.Bilateral.Active.Crown
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Labels Window Uniform Average Optimum Growth
open Pigment Pigment.Fuse

variable {s : State} {v : Point} {es : List Nat} {i : Fin 104}
  {k j n q z P R Q : Nat}

theorem cost (hs : Signal s i) : Cap s k ↔ (bare i).black.length≤k := by
  constructor
  · intro hc
    obtain ⟨xs,hx⟩ := hc.supply
    have hl := extent hc hx.clean (fun p => (hx.mem p).mp)
    let f : FiniteState := ⟨xs,s.pos,s.dir⟩
    have hg : Signal f.toState i := by
      intro j
      exact (hx.path.read j).symm.trans (hs j)
    exact Nat.le_trans ((phase_profile i).2.2.1 f hg) hl
  · intro hl
    have hc : Cap (bare i).toState k :=
      ⟨(bare i).black,hl,fun _ hp => of_decide_eq_true hp.2⟩
    exact cap_tape (funext (fun j => (bare_signal i j).trans (hs j).symm)) hc

theorem floor (hs : Signal s i) :
    Cap s 11 ↔ i.val=12 ∨ i.val=83 := by
  rw [cost hs,← (phase_profile i).2.2.2.2.2.1]
  have hh := (phase_profile i).2.2.2.1
  omega

theorem ceiling (hs : Signal s i) : Cap s 22 :=
  (cost hs).mpr (phase_profile i).2.2.2.2.1

theorem almost (hs : Signal s i) : Cap s 21 ↔ i.val≠39 := by
  rw [cost hs,Ne,← (phase_profile i).2.2.2.2.2.2]
  have hh := (phase_profile i).2.2.2.2.1
  omega

end LangtonsAnt.Bilateral.Active.Crown

/-!
# A single finite seed attaining both extremes

Use the source bare 12 throughout, rather than restarting
with separate minimum masks at each lag.
-/
namespace LangtonsAnt.Bilateral.Active.Crown
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Labels Window Uniform Average Optimum Growth
open Pigment Pigment.Fuse

variable {s : State} {v : Point} {es : List Nat} {i : Fin 104}
  {k j n q z P R Q : Nat}

def seed : State := (bare 12).toState

def phase (j : Nat) : Fin 104 := ⟨(12+j)%104,by omega⟩

theorem seed_finite : FiniteSupport seed.board := FiniteState.finiteSupport (bare 12)

theorem translates : HighwayFrom seed 0 104 (2,-2) := Pigment.Fuse.sharp.1.2.2

theorem reads (j : Nat) : Signal (run seed j) (phase j) := by
  intro m
  rw [read_after]
  change readColor (bare 12).toState (j+m)=_
  rw [bare_signal 12 (j+m)]
  change Seal.hue (12+(j+m))=Seal.hue ((12+j)%104+m)
  unfold Seal.hue certifiedColor
  rw [show (12+(j+m)+2)%104=((12+j)%104+m+2)%104 by omega]

theorem cap (j k : Nat) : low seed k j ↔ (bare (phase j)).black.length≤k :=
  cost (reads j)

theorem tiny (hj : j<104) : low seed 11 j ↔ j=0 ∨ j=71 := by
  rw [low,floor (reads j)]
  change ((12+j)%104=12 ∨ (12+j)%104=83) ↔ _
  omega

theorem full (j : Nat) : low seed 22 j := ceiling (reads j)

theorem peak (hj : j<104) : low seed 21 j ↔ j≠27 := by
  rw [low,almost (reads j)]
  change (12+j)%104≠39 ↔ _
  omega

end LangtonsAnt.Bilateral.Active.Crown

/-!
# The two lowest-price phases give a universal lower-rate family
-/
namespace LangtonsAnt.Bilateral.Active.Crown
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Labels Window Uniform Average Optimum Growth
open Pigment Pigment.Fuse

variable {s : State} {v : Point} {es : List Nat} {i : Fin 104}
  {k j n q z P R Q : Nat}

theorem pair (hc : low seed k 0) (he : Sampled (low seed k) 0 104 es) :
    Pair k es.length 104 := by
  obtain ⟨r,hr,hh⟩ := Average.normalize (s:=seed) hc
  obtain ⟨v,hg⟩ := Average.period translates hh
  refine ⟨r,hr,by omega,v,hg,es,⟨he.1,?_⟩,rfl⟩
  intro j hj
  obtain ⟨h₀,h₁,hu⟩ := he.2 j hj
  refine ⟨h₀,h₁,?_⟩
  apply cap_tape (s:=run seed j) _ hu
  funext l
  rw [read_after,read_after,hh]

theorem twice : Pair 11 2 104 := by
  have hh : low seed 11 0 := (tiny (by omega : 0<104)).mpr (Or.inl rfl)
  have he : Sampled (low seed 11) 0 104 [0,71] := by
    refine ⟨by simp,?_⟩
    intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    exact ⟨Nat.zero_le _,by omega,(tiny (by omega)).mpr hj⟩
  exact pair hh he

theorem lower (h : Best (11+n) q Q) : min 104 (2+2*n)*Q≤q*104 :=
  (Growth.rising twice n).price h.1

theorem positive (h : Best k q Q) (hk : 11≤k) : 0<q := by
  have hh := (Growth.rising twice (k-11))
  rw [Nat.add_sub_of_le hk] at hh
  have hx := hh.price h.1
  have hm := Nat.mul_pos (by omega : 0<min 104 (2+2*(k-11))) h.denominator
  omega

end LangtonsAnt.Bilateral.Active.Crown

/-!
# A period with one omitted phase and a period with none
-/
namespace LangtonsAnt.Bilateral.Active.Crown
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Labels Window Uniform Average Optimum Growth
open Pigment Pigment.Fuse

variable {s : State} {v : Point} {es : List Nat} {i : Fin 104}
  {k j n q z P R Q : Nat}

theorem missing_one : Pair 21 103 104 := by
  have h₀ := (peak (by omega : 0<104)).mpr (by omega)
  let xs := List.range 104
  have hh : 27 ∈ xs := List.mem_range.mpr (by omega)
  have he : Sampled (low seed 21) 0 104 (xs.erase 27) := by
    have hd : xs.Nodup := List.nodup_range
    refine ⟨hd.erase _,?_⟩
    intro j hj
    have hx : j<104 := List.mem_range.mp (List.mem_of_mem_erase hj)
    exact ⟨Nat.zero_le _,by omega,(peak hx).mpr (fun he => hd.not_mem_erase (a:=27) (he ▸ hj))⟩
  have hp := pair h₀ he
  rw [List.length_erase_of_mem hh,show xs.length=104 from List.length_range] at hp
  exact hp

theorem complete : Pair 22 104 104 := by
  have he : Sampled (low seed 22) 0 104 (List.range 104) := by
    refine ⟨List.nodup_range,?_⟩
    intro j hj
    exact ⟨Nat.zero_le _,by rw [Nat.zero_add];exact List.mem_range.mp hj,full j⟩
  have hp := pair (full 0) he
  rwa [List.length_range] at hp

theorem at_least (h : Best 21 q Q) : 103*Q≤q*104 := missing_one.price h.1

theorem saturation (h : Best k q Q) (hk : 22≤k) : q=Q := by
  have hh := Growth.rising complete (k-22)
  rw [Nat.add_sub_of_le hk,Nat.min_eq_left (by omega : 104≤104+2*(k-22))] at hh
  have hx := hh.price h.1
  have hy := fits h
  omega

end LangtonsAnt.Bilateral.Active.Crown

/-!
# Endpoint consequences without computing the optimal intermediate rates

The standard example supplies witnesses. The upper rate 1 uses
only the elementary size bound for a duplicate-free sample.
-/
namespace LangtonsAnt.Bilateral.Active.Crown
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Labels Window Uniform Average Optimum Growth
open Pigment Pigment.Fuse

variable {s : State} {v : Point} {es : List Nat} {i : Fin 104}
  {k j n q z P R Q : Nat}

theorem positive_price (h : Best k q Q) (hk : 11≤k) (B D : Nat) :
    Affine (All k) B D ↔ q*D≤B*Q :=
  finite_price h (positive h hk) B D

theorem unit_price (hk : 22≤k) (B D : Nat) :
    Rate (All k) B D ↔ D≤B := by
  obtain ⟨q,Q,h⟩ := exists_best k
  rw [h.iff_rate,saturation h hk,Nat.mul_comm B Q]
  exact ⟨fun he => Nat.le_of_mul_le_mul_left he h.denominator,
    fun he => Nat.mul_le_mul_left _ he⟩

theorem unit_affine (hk : 22≤k) (B D : Nat) :
    Affine (All k) B D ↔ D≤B := by
  constructor
  · exact fun he => (unit_price hk B D).mp he.rate
  intro he
  refine ⟨0,?_⟩
  intro s b n es hs
  rw [Nat.add_zero]
  exact Nat.mul_le_mul he hs.size

end LangtonsAnt.Bilateral.Active.Crown
