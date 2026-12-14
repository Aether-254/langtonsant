import FoldQuotient

/-!
# Primitive translations and the exact number of lists in a class

An orbit has no repeated phase precisely when no positive shorter
translation occurs, even after discarding more of the trajectory.
Together with the exact orbit description, a primitive class therefore
has m distinct normalized lists, all passing the unrestricted test.
-/

namespace LangtonsAnt.FreshPieces.Fold
open EastExcursionReplay

def NoShorter (s : State) (P : Nat) : Prop :=
  ∀ (T Q : Nat) (w : Point), 0<Q → HighwayFrom s T Q w → P≤Q

def primitivePossible (v : Point) (P : Nat) : Bool :=
  (words (alphabet v P) (bound v P)).any
    (fun l => accepts v P l && decide (orbit v P l).Nodup)

variable {s u : State} {v w : Point} {i j P t : Nat} {l : List Int}

theorem Reference.noShorter_iff (h : Reference s t w u) :
    NoShorter s P ↔ NoShorter u P := by
  constructor
  · intro hs T Q d hq hh
    have hu := h.highway_iff.mpr hh
    refine hs (t+T) Q d hq ?_
    intro n hn
    have he := hu (n-t) (by omega)
    rwa [←run_add,←run_add,←Nat.add_assoc,show t+(n-t)=n by omega] at he
  · intro hu T Q d hq hh
    apply hu T Q d hq
    apply h.highway_iff.mp
    intro n hn
    rw [←run_add,←run_add,←Nat.add_assoc]
    exact hh (t+n) (by omega)

theorem climb_collision (ht : test v P l=true) (hij : i<j) (hj : j<v.1.toNat)
    (hc : climb P l i=climb P l j) : climb P l (j-i)=l := by
  have hu := congrArg (fun a => climb P a (v.1.toNat-i)) hc
  rw [←climb_add,←climb_add,show i+(v.1.toNat-i)=v.1.toNat by omega,
    show j+(v.1.toNat-i)=v.1.toNat+(j-i) by omega,climb_add,(test_winding ht).1] at hu
  exact hu.symm

theorem orbit_nodup_iff (ht : test v P l=true) :
    (orbit v P l).Nodup ↔ NoShorter (seed P l) P := by
  constructor
  · intro hd T Q d hq hh
    apply Nat.le_of_not_lt
    intro hq'
    obtain ⟨n,hn,hn',hl⟩ := (test_shorter_iff ht).mp ⟨T,Q,d,hq,hq',hh⟩
    have hu := List.pairwise_iff_getElem.mp hd 0 n (by rw [orbit_length];omega)
      (by rw [orbit_length];omega) hn
    simp only [orbit,List.getElem_map,List.getElem_range,climb.eq_1] at hu
    exact hu hl.symm
  · intro hm
    rw [orbit,List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ List.pairwise_lt_range
    intro i j _ hj hij he
    have hlt := List.mem_range.mp hj
    have hc := climb_collision ht hij hlt he
    obtain ⟨hl,hr,hh⟩ := test_partial_shift ht (by omega) (by omega) hc
    have := hm _ _ _ hl hh
    omega

theorem primitivePossible_iff (hm : 0<v.1) :
    primitivePossible v P=true ↔
      ∃ (s : State) (T : Nat), FiniteSupport s.board ∧ HighwayFrom s T P v ∧ NoShorter s P := by
  simp only [primitivePossible,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨l,_,ha,hd⟩
    have ht := (accepts_iff.mp ha).2
    exact ⟨_,0,seed_finite P l,test_highway ht,(orbit_nodup_iff ht).mp hd⟩
  · rintro ⟨s,T,hf,hh,hn⟩
    obtain ⟨t,w,l,_,_,ha,hr⟩ := hh.fold_reference hf hm 0
    have ht := (accepts_iff.mp ha).2
    refine ⟨l,?_,ha,(orbit_nodup_iff ht).mpr (hr.noShorter_iff.mp hn)⟩
    rw [accepts,Bool.and_eq_true] at ha
    obtain ⟨hl,hs⟩ := admissible_iff.mp ha.1
    apply mem_words hl
    intro x hx
    have hu := hs x (List.mem_cons_of_mem 0 hx) 0 List.mem_cons_self
    rwa [Int.sub_zero] at hu

#print axioms Reference.noShorter_iff
#print axioms climb_collision
#print axioms orbit_nodup_iff
#print axioms primitivePossible_iff

end LangtonsAnt.FreshPieces.Fold
