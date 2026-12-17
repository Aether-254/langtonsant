import ActiveStability
import ActiveThreshold

/-!
# All periods at a saturated optimum

A sample at price one really contains every index of its whole
period. Propagate the cap forward one period at a time.
-/
namespace LangtonsAnt.Bilateral.Active.Plateau
open Trim Debit Focus Compact Onset Onset.Cost Oblique.Clock
open Roster Surplus Labels Window Uniform Average Optimum Trigger Laurels Stability

variable {s r : State} {v w : Point} {es : List Nat} {rs : List State}
  {k b i j n m t q z P R Q H L N A B C D J K : Nat}

def Block (s : State) (k b n : Nat) :=
  ∀ i, b≤i → i<b+n → low s k i

def Forever (s : State) (k b : Nat) :=
  ∀ i, b≤i → low s k i

theorem sampled (h : Block s k b n) : Sampled (low s k) b n (List.range' b n) := by
  refine ⟨List.nodup_range' 1 (Nat.succ_pos 0),?_⟩
  intro i hi
  obtain ⟨ha,hb⟩ := List.mem_range'_1.mp hi
  exact ⟨ha,hb,h i ha hb⟩

theorem full (h : Sampled (low s k) b n es) (hl : es.length=n) : Block s k b n := by
  intro i hi hj
  by_cases hm : i ∈ es
  · exact (h.2 _ hm).2.2
  have hs : es ⊆ (List.range' b n).erase i := by
    intro j hg
    have hn : j≠i := fun he => hm (he ▸ hg)
    obtain ⟨h₀,h₁,_⟩ := h.2 _ hg
    exact (List.mem_erase_of_ne hn).mpr (List.mem_range'_1.mpr ⟨h₀,h₁⟩)
  have ha : i ∈ List.range' b n := List.mem_range'_1.mpr ⟨hi,hj⟩
  have hx := h.1.length_le_of_subset hs
  rw [List.length_erase_of_mem ha,List.length_range'] at hx
  omega

theorem holds (h : Wins s k Q Q) (hq : 0<Q) : Forever s k 0 := by
  obtain ⟨P,v,hp,hg,es,he,hu⟩ := h
  have hh := full he (Nat.eq_of_mul_eq_mul_left hq hu.symm)
  intro j _
  have hm := Nat.mod_lt j hp
  have hc := hh (j%P) (Nat.zero_le _) (by omega)
  have hs : HighwayFrom s (j%P) P v := fun i _ => hg i (Nat.zero_le _)
  have hr := Density.repeats hs hc (j/P)
  rwa [Nat.mul_comm (j/P) P,Nat.mod_add_div] at hr

theorem wins (h : Forever s k b) (ht : At s N b) (Q : Nat) :
    Wins (run s b) k Q Q := by
  obtain ⟨P,v,hp,_,_,hg⟩ := ht
  have hh : Block (run s b) k 0 P := by
    intro i _ _
    unfold low
    rw [← run_add]
    exact h _ (Nat.le_add_right _ _)
  exact ⟨P,v,hp,suffix hg (Nat.le_refl _),_,sampled hh,by rw [List.length_range']⟩

end LangtonsAnt.Bilateral.Active.Plateau

/-!
# Every all-low block beyond one common threshold locks its suffix

The period onset may initially be located at a sampled point.
Move forward to the same lag L for all sources.
-/
namespace LangtonsAnt.Bilateral.Active.Plateau
open Trim Debit Focus Compact Onset Onset.Cost Oblique.Clock
open Roster Surplus Labels Window Uniform Average Optimum Trigger Laurels Stability

variable {s r : State} {v w : Point} {es : List Nat} {rs : List State}
  {k b i j n m t q z P R Q H L N A B C D J K : Nat}

def horizon (L N C : Nat) := L+N*(2*C+1)+1

theorem persist (ht : At s N i) (hj : i≤j) : At s N j := by
  obtain ⟨P,v,hp,hn,hv,hg⟩ := ht
  exact ⟨P,v,hp,hn,hv,fun l hl => hg l (Nat.le_trans hj hl)⟩

theorem lock (h : Stable k Q Q N L D C) (hq : 0<Q)
    (he : Block s k b (horizon L N C)) : Forever s k b ∧ At s N (b+L) := by
  have hl : L+D*0+N*(0+2*C+1)≤horizon L N C := by
    rw [Nat.mul_zero,Nat.zero_add]
    unfold horizon
    omega
  have hm : L+D*0<horizon L N C := by
    rw [Nat.mul_zero]
    unfold horizon
    omega
  have hh : Q*horizon L N C≤Q*(List.range' b (horizon L N C)).length+0 := by
    rw [List.length_range',Nat.add_zero] <;> exact Nat.le_refl _
  obtain ⟨i,hi,hu,ha,hw⟩ := h s b _ _ 0 (sampled he) hh hl hm
  rw [Nat.mul_zero] at hu
  refine ⟨?_,persist ha (by omega)⟩
  intro j hj
  by_cases ht : j<i
  · exact he j hj (Nat.lt_trans ht (List.mem_range'_1.mp hi).2)
  · have hx := holds hw hq (j-i) (Nat.zero_le _)
    unfold low at hx
    rwa [← run_add,Nat.add_sub_of_le (by omega : i≤j)] at hx

theorem direction (hs : Model r k) (he : readColor s=readColor r) : Path (north s) r := by
  obtain ⟨_,hp,hd,_⟩ := hs
  intro n
  apply prefix_pose ((north_zero s).1.trans hp.symm)
    ((north_zero s).2.trans hd.symm) (N:=n) _ n (Nat.le_refl _)
  intro j _
  simp only [north,normalize_readColor,he]

end LangtonsAnt.Bilateral.Active.Plateau

/-!
# A finite menu of genuine normalized trajectories

Each listed state is a finite all-active model. Matching means
the complete pose path after normalization and the same read tape,
not equality of total boards.
-/
namespace LangtonsAnt.Bilateral.Active.Plateau
open Trim Debit Focus Compact Onset Onset.Cost Oblique.Clock
open Roster Surplus Labels Window Uniform Average Optimum Trigger Laurels Stability

variable {s r : State} {v w : Point} {es : List Nat} {rs : List State}
  {k b i j n m t q z P R Q H L N A B C D J K : Nat}

def Ready (k N : Nat) (r : State) :=
  Model r k ∧ Small r N ∧ Forever r k 0

def Menu (k N L H : Nat) (rs : List State) :=
  L<H ∧ rs.length+2≤2^(N+1) ∧ (∀ r ∈ rs, Ready k N r) ∧
    ∀ s b, (Block s k b H ↔ Forever s k b) ∧
      (Block s k b H → At s N (b+L) ∧ ∃ r ∈ rs,
        readColor (run s (b+L))=readColor r ∧ Path (north (run s (b+L))) r)

theorem located (hc : Chases k Q Q N L D) (hu : Stable k Q Q N L D C) (hq : 0<Q) :
    ∃ rs, Menu k N L (horizon L N C) rs := by
  obtain ⟨rs,hr,hl,hn⟩ := names hc
  refine ⟨rs,by unfold horizon;omega,hl,?_,?_⟩
  · intro r hm
    obtain ⟨hs,hw⟩ := hr _ hm
    exact ⟨hs,Wins.small hc hw,holds hw hq⟩
  intro s b
  refine ⟨⟨fun h => (lock hu hq h).1,fun h i hi _ => h i hi⟩,?_⟩
  intro he
  obtain ⟨hh,ht⟩ := lock hu hq he
  have hh' : Forever s k (b+L) := fun j hj => hh j (Nat.le_trans (Nat.le_add_right _ _) hj)
  have hm := (hn (run s (b+L))).mpr ⟨hh _ (Nat.le_add_right _ _),wins hh' ht Q⟩
  obtain ⟨r,ha,hg⟩ := List.mem_map.mp hm
  exact ⟨ht,r,ha,hg.symm,direction (hr _ ha).1 hg.symm⟩

end LangtonsAnt.Bilateral.Active.Plateau

/-!
# The first saturation has a strict jump and a finite seed
-/
namespace LangtonsAnt.Bilateral.Active.Plateau
open Trim Debit Focus Compact Onset Onset.Cost Oblique.Clock
open Roster Surplus Labels Window Uniform Average Optimum Trigger Laurels Stability

variable {s r : State} {v w : Point} {es : List Nat} {rs : List State}
  {k b i j n m t q z P R Q H L N A B C D J K : Nat}

theorem strict (f : Threshold.First K) :
    ∃ k z P Q, K=k+1 ∧ Best k z P ∧ Best (k+1) Q Q ∧ z*Q<Q*P := by
  obtain ⟨Q,g⟩ := f.1
  cases K with
  | zero =>
    have he := Optimum.initial.equal g
    rw [Nat.zero_mul,Nat.mul_one] at he
    exact False.elim ((Nat.ne_of_gt g.denominator) he.symm)
  | succ k =>
    obtain ⟨z,P,h⟩ := exists_best k
    have hn : z≠P := fun he => f.2 k (Nat.lt_succ_self _) ⟨P,by rwa [he] at h⟩
    have hf := Growth.fits h
    have hu := Nat.mul_lt_mul_of_pos_right (by omega : z<P) g.denominator
    rw [Nat.mul_comm P Q] at hu
    exact ⟨k,z,P,Q,rfl,h,g,hu⟩

theorem first_model (f : Threshold.First K) :
    ∃ s, Model s K ∧ Translates s 0 ∧ Forever s K 0 := by
  obtain ⟨Q,h⟩ := f.1
  have hq := h.denominator
  rcases h.2 with ⟨he,_,_⟩|⟨_,s,hs,hp,v,hg,es,he,hl⟩
  · omega
  have hw : Wins s K Q Q := ⟨Q,v,hp,hg,es,he,by rw [hl]⟩
  exact ⟨s,hs,⟨_,_,hp,hg.drift_ne_zero hp,hg⟩,holds hw hq⟩

end LangtonsAnt.Bilateral.Active.Plateau

/-!
# Uniform preperiod and period on any all-low block at saturation
-/
namespace LangtonsAnt.Bilateral.Active.Plateau
open Trim Debit Focus Compact Onset Onset.Cost Oblique.Clock
open Roster Surplus Labels Window Uniform Average Optimum Trigger Laurels Stability

variable {s r : State} {v w : Point} {es : List Nat} {rs : List State}
  {k b i j n m t q z P R Q H L N A B C D J K : Nat}

theorem uniform (f : Threshold.First K) : ∃ N L H rs, Menu K N L H rs := by
  obtain ⟨k,z,P,Q,rfl,h,g,hh⟩ := strict f
  obtain ⟨N,L,hc⟩ := chase h g hh
  obtain ⟨C,hC⟩ := increased h g hh
  obtain ⟨rs,hm⟩ := located hc (hit g.1 hc (C:=C) hC) g.denominator
  exact ⟨N,L,horizon L N C,rs,hm⟩

theorem Menu.detect (h : Menu K N L H rs) (he : Block s K b H) :
    ∃ t P v, Fundamental s t P v ∧ t≤b+L ∧ P≤N := by
  obtain ⟨P,v,hp,hn,_,hg⟩ := ((h.2.2.2 s b).2 he).1
  obtain ⟨t,R,w,hf⟩ := fundamental_of hg hp
  exact ⟨t,R,w,hf,hf.entry _ _ _ hp hg,Nat.le_trans (hf.least _ _ _ hp hg) hn⟩

theorem Menu.equivalent (h : Menu K N L H rs) (s : State) :
    (∃ b, Block s K b H) ↔ ∃ b, Forever s K b := by
  constructor
  · rintro ⟨b,hb⟩
    exact ⟨b,(h.2.2.2 s b).1.mp hb⟩
  · rintro ⟨b,hb⟩
    exact ⟨b,(h.2.2.2 s b).1.mpr hb⟩

theorem Menu.appears (h : Menu K N L H rs) (s : State) :
    (∃ b, Block s K b H) ↔ ∃ i, readColor (run s i) ∈ rs.map readColor := by
  constructor
  · rintro ⟨b,hb⟩
    obtain ⟨r,hr,ht,_⟩ := ((h.2.2.2 s b).2 hb).2
    exact ⟨b+L,List.mem_map.mpr ⟨r,hr,ht.symm⟩⟩
  · rintro ⟨i,hi⟩
    obtain ⟨r,hr,ht⟩ := List.mem_map.mp hi
    have hh := (h.2.2.1 r hr).2.2
    apply (h.equivalent s).mpr
    refine ⟨i,?_⟩
    intro j hj
    apply cap_tape (s:=run r (j-i)) _ (hh (j-i) (Nat.zero_le _))
    funext t
    rw [read_after,read_after,ht,read_after,← Nat.add_assoc,Nat.add_sub_of_le hj]

end LangtonsAnt.Bilateral.Active.Plateau

/-!
# Longer all-low blocks are impossible below the first saturation
-/
namespace LangtonsAnt.Bilateral.Active.Plateau
open Trim Debit Focus Compact Onset Onset.Cost Oblique.Clock
open Roster Surplus Labels Window Uniform Average Optimum Trigger Laurels Stability

variable {s r : State} {v w : Point} {es : List Nat} {rs : List State}
  {k b i j n m t q z P R Q H L N A B C D J K : Nat}

theorem below (f : Threshold.First K) (hk : k<K) :
    ∃ N, ∀ s b n, Block s k b n → n≤N := by
  obtain ⟨z,P,g⟩ := exists_best k
  have hx := Threshold.full_iff f g
  have hp := Growth.fits g
  obtain ⟨N,hN⟩ := g.1 2
  refine ⟨N,?_⟩
  intro s b n he
  apply Nat.le_of_not_gt
  intro hn
  have hh := hN s b n _ (Nat.le_of_lt hn) (sampled he)
  rw [List.length_range'] at hh
  have := Nat.le_of_mul_le_mul_right hh (by omega : 0<n)
  omega

theorem criterion (f : Threshold.First K) (k : Nat) :
    (∀ n, ∃ s b, Block s k b n) ↔ K≤k := by
  constructor
  · intro h
    apply Nat.le_of_not_gt
    intro hk
    obtain ⟨N,hN⟩ := below f hk
    obtain ⟨s,b,hb⟩ := h (N+1)
    exact Nat.not_succ_le_self N (hN s b _ hb)
  · intro hk n
    obtain ⟨s,_,_,hh⟩ := first_model f
    refine ⟨s,0,?_⟩
    intro i hi _
    obtain ⟨xs,hl,hm⟩ := hh i hi
    exact ⟨xs,Nat.le_trans hl hk,hm⟩

end LangtonsAnt.Bilateral.Active.Plateau
