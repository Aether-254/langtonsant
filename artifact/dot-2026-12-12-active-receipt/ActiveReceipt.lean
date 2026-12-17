import ActiveBilling

/-!
# A weak two-block condition on arbitrary samples

Either the last block pays for itself, or the last two blocks
pay for themselves jointly. No intercept is needed in this test.
-/
namespace LangtonsAnt.Bilateral.Active.Receipt
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Window Visible Deadline Uniform Optimum Billing

variable {s r : State} {E F : State → Nat → Prop} {A : Nat → Prop}
  {b i j k l m n q z B C D M P Q : Nat} {xs ys es : List Nat}

def Paired (E : State → Nat → Prop) (q Q B : Nat) :=
  0<B ∧ ∀ s b xs ys, Sampled (E s) b B xs → Sampled (E s) (b+B) B ys →
    Q*ys.length≤q*B ∨ Q*(xs.length+ys.length)≤q*(B+B)

theorem paired (h : Bill E q Q B C) : Paired E q Q B := by
  refine ⟨h.1,?_⟩
  intro s b xs ys hx hy
  by_cases hl : Q*ys.length≤q*B
  · exact Or.inl hl
  have hg := h.2.2 s b xs ys hx hy (by omega)
  exact Or.inr (by omega)

theorem transfer (h : Q*i≤q*j) (hQ : 0<Q) (hz : q*P≤z*Q) : P*i≤z*j := by
  rw [Nat.mul_comm Q] at h
  rw [Nat.mul_comm P]
  exact Optimum.chain hQ h hz

theorem Paired.up (h : Paired E q Q B) (hQ : 0<Q) (hz : q*P≤z*Q) :
    Paired E z P B := by
  refine ⟨h.1,?_⟩
  intro s b xs ys hx hy
  exact (h.2 s b xs ys hx hy).imp (fun ht => transfer ht hQ hz)
    (fun ht => transfer ht hQ hz)

theorem mapped (ht : ∀ s i, F s i → E s i) (he : Sampled (F s) b n es) :
    Sampled (E s) b n es := by
  refine ⟨he.1,?_⟩
  intro i hi
  obtain ⟨hl,hr,hf⟩ := he.2 i hi
  exact ⟨hl,hr,ht s i hf⟩

theorem Paired.weaken (h : Paired E q Q B) (ht : ∀ s i, F s i → E s i) :
    Paired F q Q B :=
  ⟨h.1,fun _ _ _ _ hx hy => h.2 _ _ _ _ (mapped ht hx) (mapped ht hy)⟩

theorem Paired.true_hits (h : Paired (Probe k M) q Q B) :
    Paired (All k) q Q B :=
  h.weaken (fun _ _ hc => Visible.of_cap hc M)

end LangtonsAnt.Bilateral.Active.Receipt

/-!
# Preserving exactly the sampled times in a half-open prefix

List order is immaterial. The left endpoint stays fixed, and no
sample in the retained prefix is thrown away.
-/
namespace LangtonsAnt.Bilateral.Active.Receipt
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Window Visible Deadline Uniform Optimum Billing

variable {s r : State} {E F : State → Nat → Prop} {A : Nat → Prop}
  {b i j k l m n q z B C D M P Q : Nat} {xs ys es : List Nat}

def Keeps (es ys : List Nat) (b m : Nat) :=
  ∀ i, i ∈ ys ↔ i ∈ es ∧ i<b+m

theorem Keeps.trans (hs : Keeps es xs b n) (hf : Keeps xs ys b m) (hl : m≤n) :
    Keeps es ys b m := by
  intro i
  rw [hf i,hs i]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,by omega⟩,h.2⟩⟩

theorem split_at (he : Sampled A b n es) (hl : l≤n) :
    ∃ left right, Sampled A b l left ∧ Sampled A (b+l) (n-l) right ∧
      es.length=left.length+right.length ∧ Keeps es left b l := by
  let f := fun i => decide (i<b+l)
  refine ⟨es.filter f,es.filter (fun i => ¬f i),⟨he.1.filter _,?_⟩,
    ⟨he.1.filter _,?_⟩,?_,?_⟩
  · intro i hi
    obtain ⟨hm,hf⟩ := List.mem_filter.mp hi
    obtain ⟨hb,_,hp⟩ := he.2 i hm
    exact ⟨hb,of_decide_eq_true hf,hp⟩
  · intro i hi
    obtain ⟨hm,hf⟩ := List.mem_filter.mp hi
    obtain ⟨_,hn,hp⟩ := he.2 i hm
    have hx : ¬i<b+l := by simpa [f] using hf
    exact ⟨by omega,by omega,hp⟩
  · rw [← List.countP_eq_length_filter,← List.countP_eq_length_filter]
    exact List.length_eq_countP_add_countP f
  · intro i
    simp only [List.mem_filter,f,decide_eq_true_eq]

end LangtonsAnt.Bilateral.Active.Receipt

/-!
# Deleting one or two terminal blocks

Both candidate lengths fit. The two-block case can leave the
empty interval. Excess comparisons use cross-addition throughout.
-/
namespace LangtonsAnt.Bilateral.Active.Receipt
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Window Visible Deadline Uniform Optimum Billing

variable {s r : State} {E F : State → Nat → Prop} {A : Nat → Prop}
  {b i j k l m n q z B C D M P Q : Nat} {xs ys es : List Nat}

theorem Paired.cut (h : Paired E q Q B) (he : Sampled (E s) b n es)
    (hn : B+B≤n) :
    ∃ m ys, (m+B=n ∨ m+(B+B)=n) ∧ Sampled (E s) b m ys ∧ Keeps es ys b m ∧
      Q*es.length+q*m≤Q*ys.length+q*n := by
  obtain ⟨rs,ss,hr,hs,ht,hk⟩ := split_at he (by omega : n-B≤n)
  obtain ⟨ps,ts,hp,hu,hv,hw⟩ := split_at hr (by omega : n-B-B≤n-B)
  rw [show n-(n-B)=B by omega] at hs
  rw [show n-B-(n-B-B)=B by omega] at hu
  have hy : Sampled (E s) (b+(n-B-B)+B) B ss := by
    rwa [show b+(n-B-B)+B=b+(n-B) by omega]
  rcases h.2 s (b+(n-B-B)) ts ss hu hy with h₁|h₂
  · refine ⟨n-B,rs,Or.inl (by omega),hr,hk,?_⟩
    have hg : q*(n-B)+q*B=q*n := by
      rw [← Nat.mul_add,show n-B+B=n by omega]
    rw [ht,Nat.mul_add]
    omega
  · refine ⟨n-B-B,ps,Or.inr (by omega),hp,hk.trans hw (by omega),?_⟩
    have hg : q*(n-B-B)+q*(B+B)=q*n := by
      rw [← Nat.mul_add,show n-B-B+(B+B)=n by omega]
    rw [ht,hv,Nat.add_assoc ps.length,Nat.mul_add]
    omega

end LangtonsAnt.Bilateral.Active.Receipt

/-!
# The last surviving prefix

The retained length m satisfies n=m+d·B for a natural d, m<2B.
Reduction preserves the left endpoint and the exact timestamp set
on that prefix, without assuming samples are sorted or maximal.
-/
namespace LangtonsAnt.Bilateral.Active.Receipt
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Window Visible Deadline Uniform Optimum Billing

variable {s r : State} {E F : State → Nat → Prop} {A : Nat → Prop}
  {b i j k l m n q z B C D M P Q : Nat} {xs ys es : List Nat}

theorem Paired.reduce (h : Paired E q Q B) (he : Sampled (E s) b n es) :
    ∃ m ys, m<B+B ∧ m≤n ∧ (∃ d, m+d*B=n) ∧ Sampled (E s) b m ys ∧
      Keeps es ys b m ∧ Q*es.length+q*m≤Q*ys.length+q*n := by
  induction n using Nat.strongRecOn generalizing es with
  | ind n ih =>
    by_cases hn : n<B+B
    · refine ⟨n,es,hn,Nat.le_refl _,⟨0,by simp⟩,he,?_,Nat.le_refl _⟩
      exact fun i => ⟨fun hi => ⟨hi,(he.2 i hi).2.1⟩,fun hi => hi.1⟩
    have hb := h.1
    obtain ⟨j,xs,ht,hx,hk,hl⟩ := h.cut he (by omega)
    have hj : j<n := by omega
    obtain ⟨m,ys,hm,hmj,⟨d,hd⟩,hy,hu,hv⟩ := ih j hj hx
    refine ⟨m,ys,hm,by omega,?_,hy,hk.trans hu hmj,by omega⟩
    rcases ht with ha|ha
    · exact ⟨d+1,by rw [Nat.add_mul,Nat.one_mul,← Nat.add_assoc,hd,ha]⟩
    · exact ⟨d+2,by rw [Nat.add_mul,Nat.two_mul,← Nat.add_assoc,hd,ha]⟩

end LangtonsAnt.Bilateral.Active.Receipt

/-!
# Uniform arbitrary-window bounds at the endpoint

The zero-length remainder is admitted, with no positive sample.
The affine intercept supplied here is not required to be optimal.
-/
namespace LangtonsAnt.Bilateral.Active.Receipt
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Window Visible Deadline Uniform Optimum Billing

variable {s r : State} {E F : State → Nat → Prop} {A : Nat → Prop}
  {b i j k l m n q z B C D M P Q : Nat} {xs ys es : List Nat}

def Bounds (E : State → Nat → Prop) (q Q D : Nat) :=
  ∀ s b n es, Sampled (E s) b n es → Q*es.length≤q*n+D

theorem Paired.local_iff (h : Paired E q Q B) (D : Nat) :
    Bounds E q Q D ↔
      ∀ s b n es, n<B+B → Sampled (E s) b n es → Q*es.length≤q*n+D := by
  constructor
  · exact fun hh s b n es _ => hh s b n es
  intro hh s b n es he
  obtain ⟨m,ys,hm,_,_,hy,_,hu⟩ := h.reduce he
  have := hh s b m ys hm hy
  omega

theorem Paired.affine (h : Paired E q Q B) : Affine E q Q := by
  refine ⟨Q*(B+B),(h.local_iff _).mpr ?_⟩
  intro s b n es hn he
  have := Nat.mul_le_mul_left Q (Nat.le_trans he.size (Nat.le_of_lt hn))
  omega

theorem Paired.rate (h : Paired E q Q B) : Rate E q Q := h.affine.rate

end LangtonsAnt.Bilateral.Active.Receipt

/-!
# Matching the attained lower witness with the weak upper test

The upper condition still quantifies over all states. It involves
only bounded observed samples, not complete future-use predicates.
-/
namespace LangtonsAnt.Bilateral.Active.Receipt
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Window Visible Deadline Uniform Optimum Billing

variable {s r : State} {E F : State → Nat → Prop} {A : Nat → Prop}
  {b i j k l m n q z B C D M P Q : Nat} {xs ys es : List Nat}

theorem best_iff (hq : 0<q) :
    Best k q Q ↔ Pair k q Q ∧ ∃ B M, Paired (Probe k M) q Q B := by
  constructor
  · intro h
    obtain ⟨B,_,M,_,_,hb⟩ := Billing.certificate h hq
    rcases h.2 with ⟨hz,_,_⟩|⟨_,hp⟩
    · omega
    exact ⟨hp,B,M,paired (hb M (Nat.le_refl _))⟩
  · rintro ⟨hp,B,M,hb⟩
    exact ⟨hb.true_hits.rate,Or.inr ⟨hq,hp⟩⟩

theorem probes (h : Best k q Q) (hq : 0<q) :
    ∃ B M, Common (B+B) M ∧ ∀ D, M≤D → ∀ z P, q*P≤z*Q →
      Paired (Probe k D) z P B ∧ Paired (All k) z P B := by
  obtain ⟨B,_,M,hm,_,hb⟩ := Billing.certificate h hq
  refine ⟨B,M,hm,?_⟩
  intro D hd z P hz
  have hp := (paired (hb D hd)).up h.denominator hz
  exact ⟨hp,hp.true_hits⟩

end LangtonsAnt.Bilateral.Active.Receipt
