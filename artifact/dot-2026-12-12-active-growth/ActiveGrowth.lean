import ActiveOptimum

/-!
# Moving one step in either direction costs at most one active mark

Only the departure site can change its active status. The next
phase after the period is low whenever the original phase is low.
-/
namespace LangtonsAnt.Bilateral.Active.Growth
open Trim Debit Focus Compact Onset Onset.Cost
open Average hiding step
open Roster Surplus Labels Window Uniform Optimum

variable {s : State} {v : Point} {es : List Nat}
  {k i j b n m t q z P R Q H L N A B C D : Nat}

theorem up (h : Cap s k) : Cap s (k+1) := by
  obtain ⟨xs,hx,hy⟩ := h
  exact ⟨xs,by omega,hy⟩

theorem forward (h : Cap s k) : Cap (step s) (k+1) := by
  obtain ⟨xs,hx,hy⟩ := h
  refine ⟨s.pos::xs,by rw [List.length_cons];omega,?_⟩
  intro p hp
  by_cases he : p=s.pos
  · exact List.mem_cons.mpr (Or.inl he)
  · exact List.mem_cons.mpr (Or.inr (hy p ((unchanged_off he).mp hp)))

theorem backward (h : Cap (step s) k) : Cap s (k+1) := by
  obtain ⟨xs,hx,hy⟩ := h
  refine ⟨s.pos::xs,by rw [List.length_cons];omega,?_⟩
  intro p hp
  by_cases he : p=s.pos
  · exact List.mem_cons.mpr (Or.inl he)
  · exact List.mem_cons.mpr (Or.inr (hy p ((unchanged_off he).mpr hp)))

theorem missing (h : es.length<P) : ∃ i, i<P ∧ i ∉ es := by
  apply Classical.byContradiction
  intro hn
  have hs : List.range P ⊆ es := by
    intro i hi
    exact Classical.byContradiction (fun he => hn ⟨i,List.mem_range.mp hi,he⟩)
  have hh := List.nodup_range.length_le_of_subset hs
  rw [List.length_range] at hh
  omega

def Hole (P : Nat) (es : List Nat) (i : Nat) := i<P ∧ i ∉ es

theorem left (hc : Cap s k) (he : Sampled (low s k) 0 P es) (hl : es.length<P) :
    ∃ i, Hole P es i ∧ low s (k+1) i ∧ ∀ j, Hole P es j → i≤j := by
  obtain ⟨i,hi,hf⟩ := exists_first_nat (Hole P es) (missing hl)
  refine ⟨i,hi,?_,fun j hj => Nat.le_of_not_gt (fun h => hf j h hj)⟩
  cases i with
  | zero => exact up hc
  | succ i =>
    have hh : i ∈ es :=
      Classical.byContradiction (fun hn => hf i (Nat.lt_succ_self _) ⟨Nat.lt_of_succ_lt hi.1,hn⟩)
    exact Growth.forward (s:=run s i) (he.2 i hh).2.2

theorem right (hc : Cap s k) (hg : HighwayFrom s 0 P v)
    (he : Sampled (low s k) 0 P es) (hl : es.length<P) :
    ∃ i, Hole P es i ∧ low s (k+1) i ∧ ∀ j, Hole P es j → j≤i := by
  let F := fun n => ∃ i, Hole P es i ∧ n=P-i
  obtain ⟨j,hj⟩ := missing hl
  obtain ⟨n,⟨i,hi,hx⟩,hf⟩ := exists_first_nat F ⟨P-j,j,hj,rfl⟩
  have hr (u : Nat) (hu : Hole P es u) : u≤i := by
    have ht := hu.1
    exact Nat.le_of_not_gt (fun hn => hf (P-u) (by omega) ⟨u,hu,rfl⟩)
  refine ⟨i,hi,?_,hr⟩
  have hx : low s k (i+1) := by
    by_cases hb : i+1=P
    · rw [hb]
      exact Density.after hg hc
    · have hh := hi.1
      have hm : i+1 ∈ es :=
        Classical.byContradiction (fun hn => Nat.not_succ_le_self i (hr (i+1) ⟨by omega,hn⟩))
      exact (he.2 (i+1) hm).2.2
  exact Growth.backward (s:=run s i) hx

end LangtonsAnt.Bilateral.Active.Growth

/-!
# Insert the extreme missing indices on the original cycle

This includes a full sample (no insertion) and a single omission
(one insertion). Two or more omissions give distinct extremes.
-/
namespace LangtonsAnt.Bilateral.Active.Growth
open Trim Debit Focus Compact Onset Onset.Cost
open Average hiding step
open Roster Surplus Labels Window Uniform Optimum

variable {s : State} {v : Point} {es : List Nat}
  {k i j b n m t q z P R Q H L N A B C D : Nat}

theorem weaken (he : Sampled (low s k) 0 P es) :
    Sampled (low s (k+1)) 0 P es :=
  ⟨he.1,fun j hj => ⟨(he.2 j hj).1,(he.2 _ hj).2.1,up (he.2 _ hj).2.2⟩⟩

theorem add (he : Sampled (low s k) 0 P es) (hi : Hole P es i)
    (hc : low s k i) : Sampled (low s k) 0 P (i::es) := by
  refine ⟨List.nodup_cons.mpr ⟨hi.2,he.1⟩,?_⟩
  intro j hj
  rcases List.mem_cons.mp hj with rfl|hj
  · exact ⟨Nat.zero_le _,by rw [Nat.zero_add];exact hi.1,hc⟩
  · exact he.2 _ hj

theorem expand (hc : Cap s k) (hg : HighwayFrom s 0 P v)
    (he : Sampled (low s k) 0 P es) :
    ∃ ys, Sampled (low s (k+1)) 0 P ys ∧ es ⊆ ys ∧ ys.length=min P (es.length+2) := by
  have hh := he.size
  by_cases hl : es.length<P
  · obtain ⟨i,hi,ha,hf⟩ := left hc he hl
    have hu := add (weaken he) hi ha
    by_cases hm : es.length+1<P
    · obtain ⟨j,hj,hb,hr⟩ := right hc hg he hl
      obtain ⟨x,hx,hx'⟩ := missing (P:=P) (es:=i::es) (by rw [List.length_cons];exact hm)
      have ht : Hole P es x := ⟨hx,fun h => hx' (List.mem_cons_of_mem _ h)⟩
      have h₀ := hf x ht
      have h₁ := hr x ht
      have hn : x≠i := fun h => hx' (List.mem_cons.mpr (Or.inl h))
      have hu' : Hole P (i::es) j := by
        refine ⟨hj.1,?_⟩
        intro h
        rcases List.mem_cons.mp h with h|h
        · omega
        · exact hj.2 h
      refine ⟨_,add hu hu' hb,?_,by rw [List.length_cons,List.length_cons];omega⟩
      exact fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    · exact ⟨_,hu,List.subset_cons_self _ _,by rw [List.length_cons];omega⟩
  · exact ⟨_,weaken he,fun _ h => h,by omega⟩

end LangtonsAnt.Bilateral.Active.Growth

/-!
# Iteration on a single source without changing the period
-/
namespace LangtonsAnt.Bilateral.Active.Growth
open Trim Debit Focus Compact Onset Onset.Cost
open Average hiding step
open Roster Surplus Labels Window Uniform Optimum

variable {s : State} {v : Point} {es : List Nat}
  {k i j b n m t q z P R Q H L N A B C D : Nat}

theorem grow (hc : Cap s k) (hg : HighwayFrom s 0 P v)
    (he : Sampled (low s k) 0 P es) (n : Nat) :
    ∃ ys, Sampled (low s (k+n)) 0 P ys ∧ es ⊆ ys ∧ ys.length=min P (es.length+2*n) := by
  induction n with
  | zero =>
    have hh := he.size
    exact ⟨es,he,fun _ h => h,by omega⟩
  | succ n ih =>
    obtain ⟨xs,hx,hs,hl⟩ := ih
    have hc' : Cap s (k+n) := by
      obtain ⟨l,he,hf⟩ := hc
      exact ⟨l,by omega,hf⟩
    obtain ⟨ys,hy,ht,hm⟩ := expand hc' hg hx
    exact ⟨ys,hy,fun _ h => ht (hs h),by omega⟩

theorem rising (h : Pair k z P) (n : Nat) :
    Pair (k+n) (min P (z+2*n)) P := by
  obtain ⟨s,hs,hp,v,hg,es,he,rfl⟩ := h
  obtain ⟨ys,hy,_,hl⟩ := grow hs.cap hg he n
  have hm : Model s (k+n) := by
    obtain ⟨xs,ha,hb,hc,hd,hx,hu⟩ := hs
    exact ⟨xs,ha,hb,hc,hd,hx,by omega⟩
  exact ⟨s,hm,hp,v,hg,ys,hy,hl⟩

theorem quantitative (h : Best k z P) (hz : 0<z)
    (g : Best (k+n) q Q) : min P (z+2*n)*Q≤q*P := by
  rcases h.2 with ⟨he,_,_⟩|⟨_,hh⟩
  · omega
  · exact (rising hh n).price g.1

end LangtonsAnt.Bilateral.Active.Growth

/-!
# No plateau at an intermediate rate

The slope comparison uses the exact same model and period from the
first price. A presentation of the maximizing pair need not be reduced.
-/
namespace LangtonsAnt.Bilateral.Active.Growth
open Trim Debit Focus Compact Onset Onset.Cost
open Average hiding step
open Roster Surplus Labels Window Uniform Optimum

variable {s : State} {v : Point} {es : List Nat}
  {k i j b n m t q z P R Q H L N A B C D : Nat}

theorem fits (h : Best k z P) : z≤P := by
  rcases h.2 with ⟨he,_,_⟩|⟨_,hh⟩
  · omega
  · exact hh.fits

theorem saturated (h : Best k z P) (hz : 0<z)
    (g : Best (k+n) q Q) (hl : P≤z+2*n) : q=Q := by
  have hh := quantitative h hz g
  rw [Nat.min_eq_left hl,Nat.mul_comm P Q] at hh
  exact Nat.le_antisymm (fits g) (Nat.le_of_mul_le_mul_right hh h.denominator)

theorem rise (h : Best k z P) (g : Best (k+1) q Q)
    (hz : 0<z) (hl : z<P) : z*Q<q*P := by
  have ha := quantitative h hz g
  have hh := Nat.mul_lt_mul_of_pos_right
    (by omega : z<min P (z+2*1)) g.denominator
  exact Nat.lt_of_lt_of_le hh ha

theorem jump (h : Best k z P) (g : Best (k+1) q Q)
    (hq : 0<q) (hl : q<Q) : z*Q<q*P := by
  by_cases hz : 0<z
  · have hh : z<P := by
      apply Nat.lt_of_not_ge
      intro hu
      exact Nat.ne_of_lt hl (saturated h hz g (by omega))
    exact rise h g hz hh
  · rw [show z=0 by omega,Nat.zero_mul]
    exact Nat.mul_pos hq h.denominator

theorem tie (h : Best k z P) (g : Best (k+1) q Q)
    (he : z*Q=q*P) : (z=0 ∧ q=0) ∨ (z=P ∧ q=Q) := by
  have hf := fits h
  by_cases hz : 0<z
  · have hs : P≤z := Nat.le_of_not_gt fun hh => Nat.ne_of_lt (rise h g hz hh) he
    exact Or.inr ⟨by omega,saturated h hz g (by omega)⟩
  · have hu : z=0 := by omega
    rw [hu,Nat.zero_mul] at he
    have hq : q=0 := by
      apply Classical.byContradiction
      intro hh
      exact Nat.ne_of_gt (Nat.mul_pos (Nat.pos_of_ne_zero hh) h.denominator) he.symm
    exact Or.inl ⟨hu,hq⟩

end LangtonsAnt.Bilateral.Active.Growth

/-!
# All positive optimal rates have a source-independent affine bound

Interior rates use the strict jump at the preceding cap.
Saturation is automatic from the sample length itself.
-/
namespace LangtonsAnt.Bilateral.Active.Growth
open Trim Debit Focus Compact Onset Onset.Cost
open Average hiding step
open Roster Surplus Labels Window Uniform Optimum

variable {s : State} {v : Point} {es : List Nat}
  {k i j b n m t q z P R Q H L N A B C D : Nat}

theorem predecessor (g : Best k q Q) (hq : 0<q) (hl : q<Q) :
    ∃ m z P, k=m+1 ∧ Best m z P ∧ z*Q<q*P := by
  cases k with
  | zero =>
    have he := Optimum.initial.equal g
    rw [Nat.zero_mul,Nat.mul_one] at he
    omega
  | succ k =>
    obtain ⟨z,P,h⟩ := exists_best k
    exact ⟨k,z,P,rfl,h,Growth.jump h g hq hl⟩

theorem endpoint (g : Best k q Q) (hq : 0<q) : Affine (All k) q Q := by
  by_cases hl : q<Q
  · obtain ⟨m,z,P,rfl,h,hh⟩ := predecessor g hq hl
    exact increased h g hh
  · have he : q=Q := Nat.le_antisymm (fits g) (by omega)
    refine ⟨0,?_⟩
    intro s b n es hs
    rw [he,Nat.add_zero]
    exact Nat.mul_le_mul_left Q hs.size

theorem finite_price (g : Best k q Q) (hq : 0<q) (B D : Nat) :
    Affine (All k) B D ↔ q*D≤B*Q :=
  ⟨fun ha => (g.iff_rate _ _).mp ha.rate,
    fun hl => tilt (endpoint g hq) g.denominator hl⟩

end LangtonsAnt.Bilateral.Active.Growth
