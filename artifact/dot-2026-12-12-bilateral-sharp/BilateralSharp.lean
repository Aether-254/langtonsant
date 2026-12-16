import BilateralTrim
import BilateralElbow

/-!
# Recovering two steps at each canonical endpoint

Here a and b are actual canonical times, possibly nonminimal.
On the forward side a whole two-move rewind is available when
a ≥ 2, with the same statement in the toggled reverse viewpoint.
-/
namespace LangtonsAnt.Bilateral.Trim.Sharp
open TimeReversal Onset Onset.Cost

variable {s r : State} {p : Point} {i j k n m a b t : Nat} {v w : Point}

def phase (a : Nat) := (104-min a 2)%104

theorem phase_small (a : Nat) : phase a<104 := Nat.mod_lt _ (by decide)

theorem back (h : StandardHighwayFrom s a v) :
    Cycle (run s (a-2)) (phase a) := by
  intro k
  rw [read_after,← (rewind_two h).reads_periodic (n:=a-2+k) (by omega),
    show a-2+k+104=a+(104-min a 2+k) by omega,h.2,standardColor_eq_certifiedColor]
  unfold certifiedColor phase
  rw [show ((104-min a 2)%104+k)%104=(104-min a 2+k)%104 by omega]

theorem marks (h : StandardHighwayFrom s a v)
    (g : StandardHighwayFrom (reverseC s) b w) :
    Marks s (a-2) (phase a) (b-2) (phase b) :=
  ⟨phase_small _,phase_small _,back h,back g⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem late_masks :
    (mask 102).length=14 ∧ (∀ p ∈ mask 102, Near (dial 102) p 5) ∧
    (mask 103).length=15 ∧ (∀ p ∈ mask 103, Near (dial 103) p 5) := by
  decide +kernel

theorem split_phase (a : Nat) :
    a=0 ∧ phase a=0 ∨ a=1 ∧ phase a=103 ∨ 2≤a ∧ phase a=102 := by
  unfold phase
  omega

theorem arm_count (s : State) (a : Nat) :
    (arm s (a-2) (phase a)).length + 2*min a 2 = a+16 := by
  rw [arm_length]
  rcases split_phase a with ⟨ha,e⟩|⟨ha,e⟩|⟨ha,e⟩
  · rw [e,base_mask.1]
    omega
  · rw [e,late_masks.2.2.1]
    omega
  · rw [e,late_masks.1]
    omega

theorem count (s : State) (a b : Nat) :
    (cover s (a-2) (phase a) (b-2) (phase b)).length +
      2*min a 2+2*min b 2 = a+b+32 := by
  rw [cover,List.length_append]
  have x := arm_count s a
  have y := arm_count (reverseC s) b
  omega

end LangtonsAnt.Bilateral.Trim.Sharp

/-!
# A common centered radius for all candidate locations
-/
namespace LangtonsAnt.Bilateral.Trim.Sharp
open TimeReversal Onset Onset.Cost

variable {s r : State} {p : Point} {i j k n m a b t : Nat} {v w : Point}

def reach (u : Nat) := max 6 ((u+1)/2+4)

theorem reach_mono (ha : a≤b) : reach a≤reach b := by
  unfold reach
  omega

theorem film_near (hp : p ∈ mandatory s i)
    (hm : ∀ q ∈ mask i, Near (dial i) q n) : Near s.pos p n := by
  obtain ⟨u,hu,he⟩ := List.mem_map.mp ((mandatory_mem s i p).mp hp)
  have hx := hm u hu
  unfold project at he
  generalize orient i s.dir=d at he
  cases d <;> simp only [Near,subPoint,rotatePoint,Prod.mk.injEq] at he hx ⊢ <;> omega

theorem arm_reach (hp : p ∈ arm s (a-2) (phase a)) : Near s.pos p (reach a) := by
  rcases List.mem_append.mp hp with h|h
  · obtain ⟨k,hk,rfl⟩ := visit_iff.mp h
    have ha := positions s k
    unfold Near at ha ⊢
    unfold reach
    omega
  · have hb := positions s (a-2)
    unfold Near at hb ⊢
    unfold reach
    rcases split_phase a with ⟨ha,e⟩|⟨ha,e⟩|⟨ha,e⟩
    · rw [e] at h
      have hx := film_near h base_mask.2
      unfold Near at hx
      omega
    · rw [e] at h
      have hx := film_near h late_masks.2.2.2
      unfold Near at hx
      omega
    · rw [e] at h
      have hx := film_near h late_masks.2.1
      unfold Near at hx
      omega

theorem cover_reach (hp : p ∈ cover s (a-2) (phase a) (b-2) (phase b)) :
    Near s.pos p (reach (max a b)) := by
  rcases List.mem_append.mp hp with h|h
  · have hx := arm_reach (a:=a) h
    have he := reach_mono (Nat.le_max_left a b)
    unfold Near at hx ⊢
    omega
  · have hx : Near s.pos p (reach b) := arm_reach (s:=reverseC s) (a:=b) h
    have he := reach_mono (Nat.le_max_right a b)
    unfold Near at hx ⊢
    omega

end LangtonsAnt.Bilateral.Trim.Sharp

/-!
# Both arms, with the reverse copy of the common head removed

When at least one canonical clock exceeds two, the rewound masks
alone usually save six slots. When one clock is zero, the reverse
arm contains the start, so its removal always saves another slot.
-/
namespace LangtonsAnt.Bilateral.Trim.Sharp
open TimeReversal Onset Onset.Cost

variable {s r : State} {p : Point} {i j k n m a b t : Nat} {v w : Point}

def reduced (s : State) (a b : Nat) :=
  arm s (a-2) (phase a) ++ (arm (reverseC s) (b-2) (phase b)).erase s.pos

theorem retained (h : StandardHighwayFrom s a v)
    (g : StandardHighwayFrom (reverseC s) b w) (hp : (least s).board p=true) :
    p ∈ reduced s a b := by
  apply List.mem_append.mpr
  rcases (marks h g).separate hp with hx|⟨he,hx⟩
  · exact Or.inl hx
  · exact Or.inr ((List.mem_erase_of_ne he).mpr hx)

theorem reduced_near (hp : p ∈ reduced s a b) : Near s.pos p (reach (max a b)) := by
  apply cover_reach (a:=a) (b:=b)
  apply List.mem_append.mpr
  exact (List.mem_append.mp hp).imp_right List.mem_of_mem_erase

theorem rear_contains (g : StandardHighwayFrom (reverseC s) b w)
    (hb : b=0 ∨ 2<b) : s.pos ∈ arm (reverseC s) (b-2) (phase b) := by
  rcases hb with rfl|he
  · apply arm_complete (phase_small 0) (back g) (current (reverseC s))
    have hx : readColor (reverseC s) 0=certifiedColor 0 := zero_cycle g 0
    exact hx.trans (by decide)
  · exact List.mem_append.mpr (Or.inl (visit_iff.mpr ⟨0,by omega,rfl⟩))

theorem reduced_length (s : State) (a b : Nat) {w : Point}
    (g : StandardHighwayFrom (reverseC s) b w) (ht : 2<max a b) :
    (reduced s a b).length≤a+b+27 := by
  rw [reduced,List.length_append]
  have x := arm_count s a
  have y := arm_count (reverseC s) b
  by_cases he : 3≤min a 2+min b 2
  · have hx := List.length_erase_le (l:=arm (reverseC s) (b-2) (phase b)) (a:=s.pos)
    omega
  · rw [List.length_erase_of_mem (rear_contains g (by omega))]
    omega

theorem long (h : StandardHighwayFrom s a v)
    (g : StandardHighwayFrom (reverseC s) b w) (ht : 2<max a b) :
    Fits (least s) (a+b+27) (reach (max a b)) :=
  ⟨reduced s a b,⟨reduced_length _ _ _ g ht,fun _ => reduced_near⟩,fun _ => retained h g⟩

end LangtonsAnt.Bilateral.Trim.Sharp

/-!
# The short corner is already in the bilateral catalogue

If both canonical times are at most two, both tails are already
active. Their common masks can be priced exactly at the given
pose; no new orbit enumeration is required.
-/
namespace LangtonsAnt.Bilateral.Trim.Sharp
open TimeReversal Onset Onset.Cost

variable {s r : State} {p : Point} {i j k n m a b t : Nat} {v w : Point}

open Plate

def lag (i : Nat) := (104-i)%104

theorem lag_phase (h : a≤2) : lag (phase a)=a := by
  unfold lag phase
  omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem corner : ∀ e ∈ rows, lag e.i≤2 → lag e.j≤2 →
    e.mass≤lag e.i+lag e.j+27 ∧ e.radius≤6 := by
  decide +kernel

theorem short (h : StandardHighwayFrom s a v)
    (g : StandardHighwayFrom (reverseC s) b w) (ht : max a b≤2) :
    Fits (least s) (a+b+27) (reach (max a b)) := by
  have hf : Cycle s (phase a) := by
    have hh := back h
    rwa [show a-2=0 by omega,run_zero] at hh
  have hr : Cycle (reverseC s) (phase b) := by
    have hh := back g
    rwa [show b-2=0 by omega,run_zero] at hh
  have hp : Twin (least s) (phase a) (phase b) :=
    ⟨((same s).1.cycle _).mp hf,((same s).2.cycle _).mp hr⟩
  have hi := phase_small a
  have hj := phase_small b
  obtain ⟨e,he,ei,ej⟩ := row_of hj ((table_safe hi hj).mp (allowed hi hj hp))
  have ea : lag e.i=a := by rw [ei,lag_phase (by omega : a≤2)]
  have eb : lag e.j=b := by rw [ej,lag_phase (by omega : b≤2)]
  have hc := corner e he (by omega) (by omega)
  refine bare_fit hi hj hp (bare s) ?_
  rw [← ei,← ej,limits he]
  unfold reach
  omega

theorem fit (h : StandardHighwayFrom s a v)
    (g : StandardHighwayFrom (reverseC s) b w) :
    Fits (least s) (a+b+27) (reach (max a b)) := by
  by_cases ht : max a b≤2
  · exact short h g ht
  · exact long h g (by omega)

end LangtonsAnt.Bilateral.Trim.Sharp

/-!
# Optimal simultaneous additive constants

The extremizer below uses **least** canonical times 0 and 1 at
the designated initial state, even though both physical clocks are
zero there. Its lower bounds apply to any replacement preserving
the two whole decorated paths from that same viewpoint.
-/
namespace LangtonsAnt.Bilateral.Trim.Sharp
open TimeReversal Onset Onset.Cost

variable {s r : State} {p : Point} {i j k n m a b t : Nat} {v w : Point}

open Plate

def first := (pairSeed 0 103).toState

theorem row : (⟨103,1,28,6⟩ : Row) ∈ rows := by decide

theorem twin : Twin first 0 103 := row_seed row

theorem exact_caps (h : Both first r) (hc : Fits r m n) : 28≤m ∧ 6≤n := by
  have hr : Twin r 0 103 := ⟨(h.1.cycle _).mp twin.1,(h.2.cycle _).mp twin.2⟩
  exact (limits row m n).mp (lower (by decide) (by decide) hr hc)

theorem least_times : Canonical first 0 ∧ Canonical (reverseC first) 1 := by
  have hf : StandardHighwayFrom first 0 (wind 0 first.dir) := by
    refine ⟨Bilateral.law (by decide) twin.1,?_⟩
    intro k
    rw [Nat.zero_add,twin.1 k,Nat.zero_add,standardColor_eq_certifiedColor]
  have hb : StandardHighwayFrom (reverseC first) 1 (wind 103 (reverseC first).dir) := by
    refine ⟨fun k _ => Bilateral.law (by decide) twin.2 k (Nat.zero_le _),?_⟩
    intro k
    rw [twin.2,standardColor_eq_certifiedColor]
    unfold certifiedColor
    rw [show (103+(1+k))%104=k%104 by omega]
  refine ⟨⟨⟨_,hf⟩,fun _ _ _ => Nat.zero_le _⟩,⟨_,hb⟩,?_⟩
  intro k v h
  by_cases e : k=0
  · subst k
    have he := h.2 0
    rw [twin.2,standardColor_eq_certifiedColor] at he
    exact False.elim ((by decide : certifiedColor (103+(0+0)) ≠ certifiedColor 0) he)
  · omega

theorem enlarge {m n M N : Nat} (h : Fits s m n) (hm : m≤M) (hn : n≤N) :
    Fits s M N := by
  obtain ⟨l,⟨hl,hr⟩,he⟩ := h
  refine ⟨l,⟨by omega,?_⟩,he⟩
  intro p hp
  have hx := hr p hp
  unfold Near at hx ⊢
  omega

def Allow (M R : Nat) :=
  ∀ (s : State) (a b : Nat) (v w : Point),
    StandardHighwayFrom s a v → StandardHighwayFrom (reverseC s) b w →
      ∃ r, Both s r ∧ Fits r (a+b+M) (max a b/2+R)

def LeastAllow (M R : Nat) :=
  ∀ (s : State) (a b : Nat), FiniteSupport s.board →
    Canonical s a → Canonical (reverseC s) b →
      ∃ r, Both s r ∧ Fits r (a+b+M) (max a b/2+R)

theorem sufficient (hm : 27≤m) (hn : 6≤n) : Allow m n := by
  intro s a b v w h g
  exact ⟨least s,same s,enlarge (fit h g) (by omega) (by unfold reach;omega)⟩

theorem specialize (h : Allow m n) : LeastAllow m n := by
  intro s a b _ h₁ h₂
  obtain ⟨v,hv⟩ := h₁.1
  obtain ⟨w,hw⟩ := h₂.1
  exact h s a b v w hv hw

theorem required (h : LeastAllow m n) : 27≤m ∧ 6≤n := by
  obtain ⟨r,hr,hc⟩ := h first 0 1 (pairSeed 0 103).finiteSupport least_times.1 least_times.2
  have hx := exact_caps hr hc
  omega

theorem uniform (M R : Nat) : Allow M R ↔ 27≤M ∧ 6≤R :=
  ⟨fun h => required (specialize h),fun h => sufficient h.1 h.2⟩

theorem least_uniform (M R : Nat) : LeastAllow M R ↔ 27≤M ∧ 6≤R :=
  ⟨required,fun h => specialize (sufficient h.1 h.2)⟩

end LangtonsAnt.Bilateral.Trim.Sharp
