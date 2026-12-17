import ActiveGrowth
import CanonicalClock

/-!
# An excess above the previous cap forces a short period

The timestamp is one of the sampled hits on the actual source.
The excess bound and the period cutoff are uniform in the source.
-/
namespace LangtonsAnt.Bilateral.Active.Trigger
open Trim Debit Focus Compact Onset Onset.Cost Oblique.Clock
open Roster Surplus Labels Window Uniform Average Optimum

variable {s r : State} {v w : Point} {es : List Nat}
  {k i b n t u z q a P R Q H L N A B C D E X Y : Nat}

def At (s : State) (N i : Nat) :=
  ∃ P v, 0<P ∧ P≤N ∧ v≠(0,0) ∧ HighwayFrom s i P v

theorem at_iff : At s N i ↔ Small (run s i) N := by
  constructor
  · rintro ⟨P,v,hp,hn,hv,hg⟩
    exact ⟨P,v,hp,hn,hv,suffix hg (Nat.le_refl _)⟩
  · rintro ⟨P,v,hp,hn,hv,hg⟩
    refine ⟨P,v,hp,hn,hv,?_⟩
    intro j hj
    have hx := hg (j-i) (Nat.zero_le _)
    rw [← run_add,← run_add,← Nat.add_assoc,Nat.add_sub_of_le hj] at hx
    exact hx

theorem alarm (h : Rate (All k) B D) (hd : 0<D) (hl : B*Q<q*D) :
    ∃ N C, ∀ s b n es, Sampled (low s (k+1)) b n es → q*n+C<Q*es.length →
      ∃ i ∈ es, At s N i := by
  obtain ⟨N,hN⟩ := discounted h hd (Q+1) (Nat.succ_pos _)
  rw [Nat.mul_comm q D] at hl
  obtain ⟨C,hC⟩ := tilt hN (Nat.mul_pos (Nat.succ_pos _) hd) (margin hl)
  refine ⟨N,C,?_⟩
  intro s b n es he hh
  apply Classical.byContradiction
  intro hn
  apply Nat.not_le_of_lt hh
  apply hC s b n es
  refine ⟨he.1,?_⟩
  intro i hi
  obtain ⟨hb,hl,hx⟩ := he.2 i hi
  exact ⟨hb,hl,hx,fun hu => hn ⟨i,hi,at_iff.mpr hu⟩⟩

theorem multiple (hf : Fundamental s t P v) (hp : 0<R) (hg : HighwayFrom s i R w) :
    ∃ a, 0<a ∧ R=P*a ∧ w=times v a := by
  obtain ⟨a,ha,hv⟩ := hf.div hg
  refine ⟨a,?_,ha,hv⟩
  apply Nat.pos_of_ne_zero
  intro he
  rw [he,Nat.mul_zero] at ha
  omega

theorem reduced (h : At s N i) (hf : Fundamental s t P v) : t≤i ∧ P≤N := by
  obtain ⟨R,w,hp,hN,_,hg⟩ := h
  exact ⟨hf.entry _ _ _ hp hg,Nat.le_trans (hf.least _ _ _ hp hg) hN⟩

end LangtonsAnt.Bilateral.Active.Trigger

/-!
# The first sampled bounded-period phase, or the endpoint

Split the actual sample. The elements need not be ordered;
the left part keeps all and only those strictly before the cut.
-/
namespace LangtonsAnt.Bilateral.Active.Trigger
open Trim Debit Focus Compact Onset Onset.Cost Oblique.Clock
open Roster Surplus Labels Window Uniform Average Optimum

variable {s r : State} {v w : Point} {es : List Nat}
  {k i b n t u z q a P R Q H L N A B C D E X Y : Nat}

theorem earlier (N : Nat) (h : Sampled (low s k) b n es) :
    ∃ r xs ys, r≤n ∧ Sampled (BeforeSmall s k N) b r xs ∧
      Sampled (low s k) (b+r) (n-r) ys ∧ es.length=xs.length+ys.length ∧
      (r<n → b+r ∈ es ∧ At s N (b+r)) := by
  by_cases ha : ∃ i, i ∈ es ∧ At s N i
  · obtain ⟨i,⟨hi,hg⟩,hf⟩ := exists_first_nat (fun i => i ∈ es ∧ At s N i) ha
    obtain ⟨hb,hn,_⟩ := h.2 i hi
    let f := fun j => decide (j<i)
    refine ⟨i-b,es.filter f,es.filter (fun j => ¬ f j),by omega,
      ⟨h.1.filter _,?_⟩,⟨h.1.filter _,?_⟩,?_,?_⟩
    · intro j hj
      obtain ⟨hm,hf'⟩ := List.mem_filter.mp hj
      obtain ⟨hb',_,hc⟩ := h.2 j hm
      have hji : j<i := of_decide_eq_true hf'
      exact ⟨hb',by omega,hc,fun hs => hf j hji ⟨hm,at_iff.mpr hs⟩⟩
    · intro j hj
      obtain ⟨hm,hf'⟩ := List.mem_filter.mp hj
      obtain ⟨_,hn',hc⟩ := h.2 j hm
      have hji : ¬ j<i := by simpa [f] using hf'
      exact ⟨by omega,by omega,hc⟩
    · rw [← List.countP_eq_length_filter,← List.countP_eq_length_filter]
      exact List.length_eq_countP_add_countP f
    · intro _
      rw [Nat.add_sub_of_le hb]
      exact ⟨hi,hg⟩
  · refine ⟨n,es,[],Nat.le_refl _,⟨h.1,?_⟩,⟨List.nodup_nil,by simp⟩,by simp,by omega⟩
    intro i hi
    obtain ⟨hb,hn,hc⟩ := h.2 i hi
    exact ⟨hb,hn,hc,fun hs => ha ⟨i,hi,at_iff.mpr hs⟩⟩

end LangtonsAnt.Bilateral.Active.Trigger

/-!
# Charging a sampled prefix against a bounded deficit

The strict comparison buys at least one unit per pre-cut step
after clearing the two denominators.
-/
namespace LangtonsAnt.Bilateral.Active.Trigger
open Trim Debit Focus Compact Onset Onset.Cost Oblique.Clock
open Roster Surplus Labels Window Uniform Average Optimum

variable {s r : State} {v w : Point} {es : List Nat}
  {k i b n t u z q a P R Q H L N A B C D E X Y : Nat}

theorem slack (hl : z*Q<q*P) : Q*((Q+1)*z+1)<((Q+1)*P)*q := by
  have hh := Nat.mul_le_mul_left (Q+1) hl
  rw [Nat.mul_succ (Q+1)] at hh
  rw [Nat.mul_succ Q, Nat.mul_left_comm Q (Q+1) z,Nat.mul_comm Q z,
    Nat.mul_assoc (Q+1) P q, Nat.mul_comm P q]
  omega

theorem balance {r : Nat} (hl : Q*B<D*q) (hr : r≤n)
    (hx : D*X≤B*r+C) (hy : Q*Y≤q*(n-r)+E) (he : q*n≤Q*(X+Y)+A) :
    r≤Q*C+D*E+D*A := by
  have hx' := Nat.mul_le_mul_left Q hx
  have hy' := Nat.mul_le_mul_left D hy
  have he' := Nat.mul_le_mul_left D he
  have hr' := Nat.mul_le_mul_right r hl
  rw [Nat.mul_add Q,Nat.mul_left_comm Q D X,← Nat.mul_assoc Q B r] at hx'
  rw [Nat.mul_add D,← Nat.mul_assoc D q] at hy'
  rw [Nat.mul_add D,Nat.mul_add Q,Nat.mul_add D,← Nat.mul_assoc D q] at he'
  rw [Nat.succ_mul (Q*B) r] at hr'
  have hh : (D*q)*(n-r)+(D*q)*r=(D*q)*n := by
    rw [← Nat.mul_add,Nat.sub_add_cancel hr]
  omega

def Chases (k q Q N L D : Nat) :=
  ∀ s b n es A, Sampled (low s k) b n es → q*n≤Q*es.length+A →
    L+D*A<n → ∃ i ∈ es, i≤b+L+D*A ∧ At s N i

theorem paid (hl : Q*B<D*q)
    (hx : ∀ s b n es, Sampled (BeforeSmall s k N) b n es → D*es.length≤B*n+C)
    (hy : ∀ s b n es, Sampled (low s k) b n es → Q*es.length≤q*n+E) :
    Chases k q Q N (Q*C+D*E) D := by
  intro s b n es A he hq hn
  obtain ⟨r,xs,ys,hr,ha,hb,ht,hg⟩ := earlier N he
  rw [ht] at hq
  have hh := balance hl hr (hx s b r xs ha) (hy s _ _ ys hb) hq
  obtain ⟨hi,hj⟩ := hg (by omega)
  exact ⟨b+r,hi,by omega,hj⟩

end LangtonsAnt.Bilateral.Active.Trigger

/-!
# An onset bound for every near-extremal interval

No finiteness of the actual source, or a priori knowledge of its
eventual translation, is assumed.
-/
namespace LangtonsAnt.Bilateral.Active.Trigger
open Trim Debit Focus Compact Onset Onset.Cost Oblique.Clock
open Roster Surplus Labels Window Uniform Average Optimum

variable {s r : State} {v w : Point} {es : List Nat}
  {k i b n t u z q a P R Q H L N A B C D E X Y : Nat}

theorem chase (h : Best k z P) (g : Best (k+1) q Q) (hl : z*Q<q*P) :
    ∃ N L, Chases (k+1) q Q N L ((Q+1)*P) := by
  obtain ⟨N,C,hC⟩ := discounted h.1 h.denominator (Q+1) (Nat.succ_pos _)
  obtain ⟨E,hE⟩ := increased h g hl
  exact ⟨N,_,paid (slack hl) hC hE⟩

theorem Chases.onset (h : Chases k q Q N L D)
    (he : Sampled (low s k) b n es) (hq : q*n≤Q*es.length+A)
    (hn : L+D*A<n) :
    ∃ t P v, Fundamental s t P v ∧ t≤b+L+D*A ∧ P≤N := by
  obtain ⟨i,_,hi,ha⟩ := h s b n es A he hq hn
  obtain ⟨R,w,hp,hr,hw,hg⟩ := ha
  obtain ⟨t,P,v,hf⟩ := fundamental_of hg hp
  have hc := reduced (N:=N) (i:=i) ⟨R,w,hp,hr,hw,hg⟩ hf
  exact ⟨t,P,v,hf,by omega,hc.2⟩

end LangtonsAnt.Bilateral.Active.Trigger

/-!
# Uniform bound on every maximizing primitive period at a strict jump

The tested period R can be nonprimitive and arbitrarily long.
Repetition uses the actual source, so any resulting short period
is a period of that same orbit. Common primitive divisibility then
controls the fundamental period without bounding R itself.
-/
namespace LangtonsAnt.Bilateral.Active.Trigger
open Trim Debit Focus Compact Onset Onset.Cost Oblique.Clock
open Roster Surplus Labels Window Uniform Average Optimum

variable {s r : State} {v w : Point} {es : List Nat}
  {k i b n t u z q a P R Q H L N A B C D E X Y : Nat}

def Maximizes (s : State) (k q Q t P : Nat) (v : Point) :=
  0<P ∧ HighwayFrom s t P v ∧
    ∃ es, Sampled (low s k) t P es ∧ q*P=Q*es.length

theorem Chases.periodic (h : Chases k q Q N L D)
    (hm : Maximizes s k q Q t P v) : ∃ i, i≤L ∧ At s N (t+i) := by
  obtain ⟨hp,hg,es,he,hh⟩ := hm
  have hr : ∀ j, j<P → low s k (t+j) → low (run s t) k j := by
    intro j _ hj
    unfold low
    rw [← run_add]
    exact hj
  obtain ⟨ys,hy,hylen⟩ := Density.rebase he hr
  obtain ⟨zs,hz,hzlen⟩ := Average.repeat_sample (suffix hg (Nat.le_refl _)) hy (L+1)
  have hl : L+D*0<(L+1)*P := by
    have hx := Nat.mul_le_mul_left (L+1) hp
    rw [Nat.mul_one] at hx
    rw [Nat.mul_zero]
    omega
  have heq : q*((L+1)*P)≤Q*zs.length+0 := by
    rw [hzlen,hylen,Nat.add_zero,Nat.mul_left_comm q (L+1),hh,Nat.mul_left_comm (L+1) Q] <;>
      exact Nat.le_refl _
  obtain ⟨i,_,hi,ha⟩ := h (run s t) 0 ((L+1)*P) zs 0 hz heq hl
  rw [Nat.mul_zero] at hi
  refine ⟨i,by omega,?_⟩
  rw [at_iff,run_add,← at_iff]
  exact ha

theorem primitive (h : Best k z P) (g : Best (k+1) q Q) (hl : z*Q<q*P) :
    ∃ N, ∀ s t R w, Maximizes s (k+1) q Q t R w →
      ∀ u H v, Fundamental s u H v → H≤N ∧ ∃ a, 0<a ∧ R=H*a ∧ w=times v a := by
  obtain ⟨N,L,hc⟩ := chase h g hl
  refine ⟨N,?_⟩
  intro s t R w hm u H v hf
  obtain ⟨_,_,ha⟩ := hc.periodic hm
  exact ⟨(reduced ha hf).2,multiple hf hm.1 hm.2.1⟩

end LangtonsAnt.Bilateral.Active.Trigger

/-!
# Every intermediate optimal rate is a strict jump
-/
namespace LangtonsAnt.Bilateral.Active.Trigger
open Trim Debit Focus Compact Onset Onset.Cost Oblique.Clock
open Roster Surplus Labels Window Uniform Average Optimum

variable {s r : State} {v w : Point} {es : List Nat}
  {k i b n t u z q a P R Q H L N A B C D E X Y : Nat}

theorem interior (g : Best k q Q) (hq : 0<q) (hl : q<Q) :
    ∃ N L D, 0<D ∧ Chases k q Q N L D ∧
      ∀ s t R w, Maximizes s k q Q t R w →
        ∀ u H v, Fundamental s u H v → H≤N ∧ ∃ a, 0<a ∧ R=H*a ∧ w=times v a := by
  obtain ⟨m,z,P,rfl,h,hh⟩ := Growth.predecessor g hq hl
  obtain ⟨N,L,hc⟩ := chase h g hh
  refine ⟨N,L,_,Nat.mul_pos (Nat.succ_pos _) h.denominator,hc,?_⟩
  intro s t R w hm u H v hf
  obtain ⟨_,_,ha⟩ := hc.periodic hm
  exact ⟨(reduced ha hf).2,multiple hf hm.1 hm.2.1⟩

end LangtonsAnt.Bilateral.Active.Trigger
