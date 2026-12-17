import ActiveLaurels

/-!
# An exact upper price over one full period at any phase

The sample may start on a phase that is not itself a low time.
Use repetition, rather than a low initial-state hypothesis.
-/
namespace LangtonsAnt.Bilateral.Active.Stability
open Trim Debit Focus Compact Onset Onset.Cost Oblique.Clock
open Roster Surplus Labels Window Uniform Average Optimum Trigger Laurels

variable {s r : State} {v w : Point} {es : List Nat}
  {k b i n m t q z P R Q H L N A B C D : Nat}

theorem whole (h : Rate (All k) q Q) (hg : HighwayFrom s 0 P v) (hp : 0<P)
    (he : Sampled (low s k) 0 P es) : Q*es.length≤q*P := by
  obtain ⟨N,hN⟩ := h (P+1)
  obtain ⟨ys,hy,hl⟩ := repeat_sample hg he (N+1)
  have hn : N≤(N+1)*P := by
    have hx := Nat.mul_le_mul_left (N+1) hp
    rw [Nat.mul_one] at hx
    omega
  have hx := hN s 0 _ _ hn hy
  rw [hl] at hx
  exact squeeze (Nat.succ_pos _) hx

theorem shortfall (h : Rate (All k) q Q) (hg : HighwayFrom s 0 P v) (hp : 0<P)
    (hn : ¬Wins s k q Q) (he : Sampled (low s k) 0 P es) :
    Q*es.length+1≤q*P := by
  have hx := whole h hg hp he
  exact Nat.lt_of_le_of_ne hx (fun heq => hn ⟨P,v,hp,hg,es,he,heq.symm⟩)

theorem slide (hg : HighwayFrom s i P v) :
    readColor (run s (i+P))=readColor (run s i) := by
  funext j
  rw [read_after,read_after,show i+P+j=i+j+P by omega]
  exact hg.reads_periodic (by omega)

theorem pull_sample (he : Sampled (low s k) b n es) :
    ∃ ys, Sampled (low (run s b) k) 0 n ys ∧ ys.length=es.length := by
  apply Density.rebase he
  intro j _ hj
  unfold low
  rw [← run_add]
  exact hj

end LangtonsAnt.Bilateral.Active.Stability

/-!
# Each full copy of a nonmaximizing period loses at least one

Inheritance of nonmaximality uses full read tapes at block starts,
not any relation between colours off the subsequent path.
-/
namespace LangtonsAnt.Bilateral.Active.Stability
open Trim Debit Focus Compact Onset Onset.Cost Oblique.Clock
open Roster Surplus Labels Window Uniform Average Optimum Trigger Laurels

variable {s r : State} {v w : Point} {es : List Nat}
  {k b i n m t q z P R Q H L N A B C D : Nat}

theorem loss (h : Rate (All k) q Q) (hg : HighwayFrom s i P v) (hp : 0<P)
    (hn : ¬Wins (run s i) k q Q) (he : Sampled (low s k) i (m*P) es) :
    Q*es.length+m≤q*(m*P) := by
  induction m generalizing i es with
  | zero =>
    have hx := he.size
    rw [Nat.zero_mul] at hx
    rw [show es.length=0 by omega,Nat.mul_zero]
    exact Nat.zero_le _
  | succ m ih =>
    rw [Nat.succ_mul] at he ⊢
    obtain ⟨ys,zs,hy,hz,hl⟩ := split_sample he (by omega : P≤m*P+P)
    obtain ⟨xs,hx,hxl⟩ := pull_sample hy
    have ha := shortfall h (suffix hg (Nat.le_refl _)) hp hn hx
    rw [hxl] at ha
    have hn' : ¬ Wins (run s (i+P)) k q Q :=
      fun hw => hn (hw.give (slide hg))
    have hg' : HighwayFrom s (i+P) P v := fun j hj => hg j (Nat.le_trans (Nat.le_add_right _ _) hj)
    rw [Nat.add_sub_cancel] at hz
    have hb := ih hg' hn' hz
    rw [hl,Nat.mul_add,Nat.mul_add]
    omega

theorem short (h : Rate (All k) q Q) (hf : Fundamental s 0 R w)
    (hr : R≤N) (hg : HighwayFrom s 0 P v) (hn : ¬Wins s k q Q)
    (he : Sampled (low s k) 0 P es) (hx : q*P≤Q*es.length+A) : P≤N*A := by
  obtain ⟨m,hm,_⟩ := hf.div hg
  rw [hm,Nat.mul_comm R m] at he hx ⊢
  have ha := loss h hf.shift hf.pos (by simpa using hn) he
  have hl : m≤A := by omega
  rw [Nat.mul_comm m R]
  exact Nat.mul_le_mul hr hl

end LangtonsAnt.Bilateral.Active.Stability

/-!
# Excess over the lower price would force a short fundamental period

Repeat one actual whole-period sample to overcome the fixed cost L.
The number of repeats L+1 suffices even for a one-unit excess.
-/
namespace LangtonsAnt.Bilateral.Active.Stability
open Trim Debit Focus Compact Onset Onset.Cost Oblique.Clock
open Roster Surplus Labels Window Uniform Average Optimum Trigger Laurels

variable {s r : State} {v w : Point} {es : List Nat}
  {k b i n m t q z P R Q H L N A B C D : Nat}

theorem scale_deficit (hx : q*P≤Q*z+A) (m : Nat) :
    q*(m*P)≤Q*(m*z)+m*A := by
  have hh := Nat.mul_le_mul_left m hx
  rw [Nat.mul_left_comm m q,Nat.mul_add,Nat.mul_left_comm m Q] at hh
  exact hh

theorem long (h : Chases k q Q N L D) (hf : Fundamental s 0 R w)
    (hr : N<R) (hg : HighwayFrom s 0 P v) (he : Sampled (low s k) 0 P es)
    (hx : q*P≤Q*es.length+A) : P≤D*A := by
  apply Nat.le_of_not_gt
  intro hp
  have hh := Nat.mul_le_mul_left (L+1) hp
  rw [Nat.mul_succ (L+1)] at hh
  have hl : L+D*((L+1)*A)<(L+1)*P := by
    rw [Nat.mul_left_comm D]
    omega
  obtain ⟨ys,hy,hylen⟩ := repeat_sample hg he (L+1)
  have ha := scale_deficit hx (L+1)
  rw [← hylen] at ha
  obtain ⟨i,_,_,hi⟩ := h s 0 _ _ _ hy ha hl
  exact Nat.not_le_of_lt hr (reduced hi hf).2

end LangtonsAnt.Bilateral.Active.Stability

/-!
# A uniform gap below the maximizing rate for every other periodic tape

There is no assumption on the tested period, the source board
or the first timestamp meeting the cap.
-/
namespace LangtonsAnt.Bilateral.Active.Stability
open Trim Debit Focus Compact Onset Onset.Cost Oblique.Clock
open Roster Surplus Labels Window Uniform Average Optimum Trigger Laurels

variable {s r : State} {v w : Point} {es : List Nat}
  {k b i n m t q z P R Q H L N A B C D : Nat}

theorem gap_at (h : Rate (All k) q Q) (hc : Chases k q Q N L D)
    (hg : HighwayFrom s 0 P v) (hp : 0<P) (hn : ¬Wins s k q Q)
    (he : Sampled (low s k) 0 P es) (hx : q*P≤Q*es.length+A) :
    P≤max N D*A := by
  obtain ⟨t,R,w,hf⟩ := fundamental_of hg hp
  have hh := hf.entry _ _ _ hp hg
  have ht : t=0 := by omega
  subst t
  by_cases hr : R≤N
  · exact Nat.le_trans (short h hf hr hg hn he hx) (Nat.mul_le_mul_right _ (Nat.le_max_left _ _))
  · exact Nat.le_trans (long hc hf (Nat.lt_of_not_ge hr) hg he hx)
      (Nat.mul_le_mul_right _ (Nat.le_max_right _ _))

theorem gap (h : Rate (All k) q Q) (hc : Chases k q Q N L D)
    (hg : HighwayFrom s 0 P v) (hp : 0<P) (hn : ¬Wins s k q Q)
    (he : Sampled (low s k) 0 P es) :
    P+max N D*(Q*es.length)≤max N D*(q*P) := by
  have hh := whole h hg hp he
  have hx := gap_at h hc hg hp hn he (by omega : q*P≤Q*es.length+(q*P-Q*es.length))
  have heq : max N D*(q*P-Q*es.length)+max N D*(Q*es.length)=max N D*(q*P) := by
    rw [← Nat.mul_add,Nat.sub_add_cancel hh]
  omega

end LangtonsAnt.Bilateral.Active.Stability

/-!
# A low sampled maximizing timestamp inside every near-extremal window

Leave space for A+2C+1 complete short periods. Paying the original
affine price at the two ends leaves strictly less than one unit
per excluded period if the selected phase were not a maximizer.
-/
namespace LangtonsAnt.Bilateral.Active.Stability
open Trim Debit Focus Compact Onset Onset.Cost Oblique.Clock
open Roster Surplus Labels Window Uniform Average Optimum Trigger Laurels

variable {s r : State} {v w : Point} {es : List Nat}
  {k b i n m t q z P R Q H L N A B C D : Nat}

def Pays (k q Q C : Nat) :=
  ∀ s b n es, Sampled (low s k) b n es → Q*es.length≤q*n+C

theorem middle {u : Nat} (h : Pays k q Q C) (hr : u≤n)
    (hm : m*P≤n-u) (he : Sampled (low s k) b n es) (hx : q*n≤Q*es.length+A) :
    ∃ ys, Sampled (low s k) (b+u) (m*P) ys ∧ q*(m*P)≤Q*ys.length+(A+2*C) := by
  obtain ⟨left,rest,hl,ht,hz⟩ := split_sample he hr
  obtain ⟨mid,right,hi,hj,hy⟩ := split_sample ht hm
  have h₀ := h s _ _ _ hl
  have h₁ := h s _ _ _ hj
  have hu : q*(n-u-m*P)+q*(m*P)+q*u=q*n := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hm,← Nat.mul_add,Nat.sub_add_cancel hr]
  rw [hz,hy,Nat.mul_add,Nat.mul_add] at hx
  exact ⟨mid,hi,by omega⟩

def Stable (k q Q N L D C : Nat) :=
  ∀ s b n es A, Sampled (low s k) b n es → q*n≤Q*es.length+A →
    L+D*A+N*(A+2*C+1)≤n → L+D*A<n →
    ∃ i ∈ es, i≤b+L+D*A ∧ At s N i ∧ Wins (run s i) k q Q

theorem hit (h : Rate (All k) q Q) (hc : Chases k q Q N L D)
    (hp : Pays k q Q C) : Stable k q Q N L D C := by
  intro s b n es A he hx hn hl
  obtain ⟨i,hi,ht,ha⟩ := hc s b n es A he hx hl
  refine ⟨i,hi,ht,ha,?_⟩
  obtain ⟨P,v,hu,hv,_,hg⟩ := ha
  have hb := (he.2 i hi).1
  have hm : (A+2*C+1)*P≤n-(i-b) := by
    have hw := Nat.mul_le_mul_right (A+2*C+1) hv
    rw [Nat.mul_comm (A+2*C+1) P]
    omega
  obtain ⟨ys,hy,hy'⟩ := middle hp (by omega : i-b≤n) hm he hx
  rw [Nat.add_sub_of_le hb] at hy
  apply Classical.byContradiction
  intro hw
  have := loss h hg hu hw hy
  omega

end LangtonsAnt.Bilateral.Active.Stability

/-!
# Simultaneous stability, finite maximizing roster and periodic gap
-/
namespace LangtonsAnt.Bilateral.Active.Stability
open Trim Debit Focus Compact Onset Onset.Cost Oblique.Clock
open Roster Surplus Labels Window Uniform Average Optimum Trigger Laurels

variable {s r : State} {v w : Point} {es : List Nat}
  {k b i n m t q z P R Q H L N A B C D : Nat}

def Gap (k q Q W : Nat) :=
  ∀ s P v es, HighwayFrom s 0 P v → 0<P → ¬Wins s k q Q →
    Sampled (low s k) 0 P es → P+W*(Q*es.length)≤W*(q*P)

def Settles (k q Q N L D C : Nat) (rs : List State) :=
  ∀ s b n es A, Sampled (low s k) b n es → q*n≤Q*es.length+A →
    L+D*A+N*(A+2*C+1)<n →
    ∃ i ∈ es, i≤b+L+D*A ∧ At s N i ∧ readColor (run s i) ∈ rs.map readColor

theorem unified (h : Best k z P) (g : Best (k+1) q Q) (hl : z*Q<q*P) :
    ∃ N L C rs, Real (k+1) q Q rs ∧ rs.length+2≤2^(N+1) ∧
      (∀ s, readColor s ∈ rs.map readColor ↔ Cap s (k+1) ∧ Wins s (k+1) q Q) ∧
      Gap (k+1) q Q (max N ((Q+1)*P)) ∧
      Settles (k+1) q Q N L ((Q+1)*P) C rs := by
  obtain ⟨N,L,hc⟩ := chase h g hl
  obtain ⟨C,hC⟩ := increased h g hl
  obtain ⟨rs,hr,hs,hx⟩ := names hc
  refine ⟨N,L,C,rs,hr,hs,hx,fun _ _ _ _ => gap g.1 hc,?_⟩
  intro s b n es A he ha hn
  obtain ⟨i,hi,ht,hu,hw⟩ := hit g.1 hc (C:=C) hC s b n es A he ha (by omega) (by omega)
  exact ⟨i,hi,ht,hu,(hx _).mpr ⟨(he.2 _ hi).2.2,hw⟩⟩

theorem interior (g : Best k q Q) (hq : 0<q) (hl : q<Q) :
    ∃ N L D C rs, 0<D ∧ Real k q Q rs ∧ rs.length+2≤2^(N+1) ∧
      (∀ s, readColor s ∈ rs.map readColor ↔ Cap s k ∧ Wins s k q Q) ∧
      Gap k q Q (max N D) ∧ Settles k q Q N L D C rs := by
  obtain ⟨N,L,D,hd,hc,_⟩ := Trigger.interior g hq hl
  obtain ⟨C,hC⟩ := Growth.endpoint g hq
  obtain ⟨rs,hr,hs,hx⟩ := names hc
  refine ⟨N,L,D,C,rs,hd,hr,hs,hx,fun _ _ _ _ => gap g.1 hc,?_⟩
  intro s b n es A he ha hn
  obtain ⟨i,hi,ht,hu,hw⟩ := hit g.1 hc (C:=C) hC s b n es A he ha (by omega) (by omega)
  exact ⟨i,hi,ht,hu,(hx _).mpr ⟨(he.2 _ hi).2.2,hw⟩⟩

end LangtonsAnt.Bilateral.Active.Stability
