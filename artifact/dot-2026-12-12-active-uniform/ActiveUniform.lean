import ActiveWindow

/-!
# Uniform interval estimates with all quantifiers in order

In Affine the additive constant is chosen before the orbit. In Rate
the same is true for each threshold, and the loss per unit interval
tends to zero as H increases.
-/
namespace LangtonsAnt.Bilateral.Active.Uniform
open Trim Debit Focus Compact Roster Surplus Labels Window Onset Onset.Cost

variable {s r : State} {xs : List Point} {E : State → Nat → Prop}
  {b d i j l n t k L N M W B C D H : Nat} {es : List Nat}

def Affine (E : State → Nat → Prop) (B D : Nat) :=
  ∃ C : Nat, ∀ s b n es, Sampled (E s) b n es → D*es.length≤B*n+C

def Rate (E : State → Nat → Prop) (B D : Nat) :=
  ∀ H : Nat, ∃ N : Nat, ∀ s b n es, N≤n → Sampled (E s) b n es →
    H*D*es.length≤(H*B+1)*n

def All (k : Nat) (s : State) := low s k
def Early (k : Nat) (s : State) := Pre s k

theorem Affine.rate (h : Affine E B D) : Rate E B D := by
  obtain ⟨C,hC⟩ := h
  intro H
  refine ⟨H*C,?_⟩
  intro s b n es hn he
  have hh := Nat.mul_le_mul_left H (hC s b n es he)
  rw [Nat.mul_add,← Nat.mul_assoc,← Nat.mul_assoc] at hh
  rw [Nat.succ_mul]
  omega

theorem absorb (h : ∀ H, Affine E (H*B+1) (H*D)) : Rate E B D := by
  intro H
  obtain ⟨C,hC⟩ := h (2*H)
  refine ⟨C,?_⟩
  intro s b n es hn he
  have hh := hC s b n es he
  rw [Nat.succ_mul (2*H*B) n,Nat.mul_assoc 2 H D,Nat.mul_assoc 2 (H*D) es.length,
    Nat.mul_assoc 2 H B,Nat.mul_assoc 2 (H*B) n] at hh
  rw [Nat.succ_mul]
  omega

theorem Rate.mono {F : State → Nat → Prop} (h : Rate E B D)
    (hf : ∀ s i, F s i → E s i) : Rate F B D := by
  intro H
  obtain ⟨N,hN⟩ := h H
  refine ⟨N,?_⟩
  intro s b n es hn he
  apply hN s b n es hn
  refine ⟨he.1,?_⟩
  intro i hi
  obtain ⟨hb,hl,hx⟩ := he.2 i hi
  exact ⟨hb,hl,hf _ _ hx⟩

end LangtonsAnt.Bilateral.Active.Uniform

/-!
# The finite-window tree transfers every uniform rate by one cap
-/
namespace LangtonsAnt.Bilateral.Active.Uniform
open Trim Debit Focus Compact Roster Surplus Labels Window Onset Onset.Cost

variable {s r : State} {xs : List Point} {E : State → Nat → Prop}
  {b d i j l n t k L N M W B C D H : Nat} {es : List Nat}

theorem block (hl : 0<L) (hw : Price k L W) (hp : D*W≤B*L) :
    Affine (Early (k+1)) B D := by
  obtain ⟨C,hC⟩ := envelope k hl
  refine ⟨D*C+B*(L-1),?_⟩
  intro s b n es he
  have hx := Nat.mul_le_mul_left D (hC W hw s b n es he)
  have hy := Nat.mul_le_mul_right (windows n L) hp
  have hz := Nat.mul_le_mul_left B (span n hl).2
  rw [Nat.mul_add,← Nat.mul_assoc] at hx
  rw [Nat.mul_assoc B L] at hy
  rw [Nat.mul_add] at hz
  omega

theorem inherit_rate (h : Rate (All k) B D) : Rate (Early (k+1)) B D := by
  apply absorb
  intro H
  by_cases he : H*D=0
  · exact ⟨0,fun _ _ _ _ _ => by rw [he,Nat.zero_mul];exact Nat.zero_le _⟩
  have hd := Nat.pos_of_ne_zero he
  obtain ⟨N,hN⟩ := h H
  let W := ((H*B+1)*(N+1))/(H*D)
  have hw : Price k (N+1) W := by
    intro r es hs
    apply (Nat.le_div_iff_mul_le hd).mpr
    rw [Nat.mul_comm es.length]
    exact hN r 0 (N+1) es (Nat.le_succ _) hs
  exact block (Nat.succ_pos N) hw (Nat.mul_div_le _ _)

theorem inherit_affine (h : Rate (All k) B D) (H : Nat) :
    Affine (Early (k+1)) (H*B+1) (H*D) := by
  obtain ⟨N,hN⟩ := inherit_rate h H
  refine ⟨H*D*N,?_⟩
  intro s b n es he
  by_cases hn : N≤n
  · exact Nat.le_trans (hN s b n es hn he) (Nat.le_add_right _ _)
  · have hh := Nat.mul_le_mul_left (H*D) (Nat.le_trans he.size (by omega : n≤N))
    omega

end LangtonsAnt.Bilateral.Active.Uniform

/-!
# An exact uniform criterion for vanishing upper density

If an orbit is already translating at a low timestamp, deleting
unused ink and normalizing gives a finite immediate example.
Before translation, even a cap-zero time can occur at most once.
-/
namespace LangtonsAnt.Bilateral.Active.Uniform
open Trim Debit Focus Compact Roster Surplus Labels Window Onset Onset.Cost

variable {s r : State} {xs : List Point} {E : State → Nat → Prop}
  {b d i j l n t k L N M W B C D H : Nat} {es : List Nat}

theorem earlier (h : ¬Density.Example k) {i : Nat} (hc : low s k i) :
    Before s i := by
  intro he
  have hh : low (run s i) k 0 := hc
  exact h (Density.realize ⟨0,he⟩ (Density.positive he hh))

theorem complete (h : Rate (Early k) B D) (hx : ¬Density.Example k) :
    Rate (All k) B D :=
  h.mono (fun _ _ hc => ⟨earlier hx hc,hc⟩)

theorem empty (hc : Cap s 0) : readColor s=readColor blank := by
  obtain ⟨xs,hx⟩ := hc.rotate.supply
  have hl := extent hc.rotate hx.clean (fun p => (hx.mem p).mp)
  have he : xs=[] := List.length_eq_zero_iff.mp (by omega)
  subst xs
  have hg : replace (north s) []=blank := by
    simp [replace,FiniteState.toState,blank,(north_zero s).1,(north_zero s).2]
  apply Labels.tape
  rw [← hg]
  exact hx.path

theorem initial : Affine (Early 0) 0 1 := by
  refine ⟨1,?_⟩
  intro s b n es he
  have hh : ∀ i ∈ es, Named s [blank] i := by
    intro i hi
    obtain ⟨_,_,hb,hc⟩ := he.2 _ hi
    exact ⟨hb,List.mem_map.mpr ⟨blank,List.mem_cons_self,(empty hc).symm⟩⟩
  simpa only [Nat.one_mul,Nat.zero_mul,Nat.zero_add,List.length_cons,List.length_nil]
    using named he.1 hh

def SparseAll (k : Nat) :=
  ∀ H : Nat, ∃ N : Nat, ∀ s b n es, N≤n → Sampled (low s k) b n es → H*es.length≤n

theorem scarce : Rate (All k) 0 1 ↔ SparseAll k := by
  simp only [Rate,All,SparseAll,Nat.mul_one,Nat.mul_zero,Nat.zero_add,Nat.one_mul]

theorem zero (h : ¬Density.Example k) : Rate (All k) 0 1 := by
  induction k with
  | zero => exact complete initial.rate h
  | succ k ih =>
    have hx : ¬Density.Example k := fun hh => h (hh.weaken (Nat.le_succ _))
    exact complete (inherit_rate (ih hx)) h

theorem exact_criterion (k : Nat) : SparseAll k ↔ ¬Density.Example k := by
  constructor
  · intro hs he
    obtain ⟨s,hn⟩ := (Density.exact_criterion k).mpr he
    apply hn
    intro H
    obtain ⟨N,hN⟩ := hs H
    exact ⟨N,hN s⟩
  · intro he
    exact scarce.mp (zero he)

theorem before (h : ¬Density.Example k) :
    ∀ H : Nat, ∃ N : Nat, ∀ s b n es,
      N≤n → Sampled (Pre s (k+1)) b n es → H*es.length≤n := by
  have hg := inherit_rate (zero h)
  simpa only [Rate,Early,Nat.mul_one,Nat.mul_zero,Nat.zero_add,Nat.one_mul] using hg

end LangtonsAnt.Bilateral.Active.Uniform

/-!
# Uniform pre-onset applications

Only a verified screen is used for the quantitative cap-two result.
The vanishing-rate criterion below still has an explicit
small-counterexample premise.
-/
namespace LangtonsAnt.Bilateral.Active.Uniform
open Trim Debit Focus Compact Roster Surplus Labels Window Onset Onset.Cost

variable {s r : State} {xs : List Point} {E : State → Nat → Prop}
  {b d i j l n t k L N M W B C D H : Nat} {es : List Nat}

theorem one (h : Cadence.Test k) : Affine (All 1) 1 (k+1) := by
  refine ⟨(k+1)*(k+1)+k,?_⟩
  intro s b n es he
  rw [Nat.one_mul]
  exact (Labels.bound h he).2

theorem two (h : Cadence.Test k) :
    ∀ H : Nat, ∃ N : Nat, ∀ s b n es, N≤n →
      Sampled (Pre s 2) b n es → H*(k+1)*es.length≤(H+1)*n := by
  have hh := inherit_rate (one h).rate
  simpa only [Rate,Early,Nat.mul_one] using hh

theorem floor (hk : k<11) (hf : Floor (k+1)) :
    ∀ H : Nat, ∃ N : Nat, ∀ s b n es,
      N≤n → Sampled (Pre s (k+1)) b n es → H*es.length≤n := by
  apply before
  rintro ⟨r,xs,_,_,hr,_,hx,hl,ht⟩
  have he : EventuallyStandard r :=
    Classical.byContradiction (fun hn => by have := hf r xs ⟨hr,hn⟩ hx;omega)
  have hc : Cap r k := ⟨xs,hl,fun p => (hx.mem p).mpr⟩
  exact Nat.not_le_of_lt hk (Singleton.standard_floor ht he hc)

end LangtonsAnt.Bilateral.Active.Uniform
