import ActiveCrown

/-!
# The least cap realized on a translating phase

Begin with all normalized, saturated finite models. A low phase
on any translating path, even with infinite background, is subject
to the very same lower bound.
-/
namespace LangtonsAnt.Bilateral.Active.Threshold
open Trim Debit Focus Compact Onset Onset.Cost
open Average hiding step
open Roster Surplus Labels Window Uniform Optimum Growth

variable {s : State} {v p : Point} {xs : List Point} {es : List Nat}
  {k i j b n m t q z P R Q J K : Nat}

def Minimal (J : Nat) := Density.Example J ∧ ∀ k, k<J → ¬Density.Example k

theorem minimum : ∃ J, Minimal J ∧ 1≤J ∧ J≤11 := by
  have h₁ : Density.Example 11 :=
    Density.descend (Density.positive
      ⟨104,_,by omega,Crown.translates.drift_ne_zero (by omega),Crown.translates⟩
      ((Crown.tiny (by omega : 0<104)).mpr (Or.inl rfl)))
  obtain ⟨J,hJ,hl⟩ := exists_first_nat Density.Example ⟨11,h₁⟩
  have h₀ : ¬Density.Example 0 := by
    rintro ⟨s,xs,_,_,_,_,hx,hq,hh⟩
    exact Singleton.needed hh ⟨xs,hq,fun p => (hx.mem p).mpr⟩
  refine ⟨J,⟨hJ,hl⟩,?_,Nat.le_of_not_gt fun hh => hl 11 hh h₁⟩
  exact Nat.pos_of_ne_zero (fun he => h₀ (he ▸ hJ))

theorem Minimal.le (h : Minimal J) (ht : Translates s 0) (hc : Cap s k) : J≤k := by
  apply Nat.le_of_not_gt
  intro hk
  exact h.2 k hk (Density.descend (Density.positive ht hc))

theorem Minimal.bound (h : Minimal J) (ht : Translates s 0) (hx : Stock s xs) :
    J≤xs.length :=
  h.le ht ⟨xs,Nat.le_refl _,fun _ => (hx.mem _).mpr⟩

theorem run_translates (ht : Translates s 0) (i : Nat) : Translates (run s i) 0 := by
  obtain ⟨P,v,hp,hv,hg⟩ := ht
  exact ⟨P,v,hp,hv,suffix hg (Nat.zero_le i)⟩

theorem next_phase (ht : Translates s 0) : Translates (step s) 0 :=
  run_translates ht 1

end LangtonsAnt.Bilateral.Active.Threshold

/-!
# Minimum positions depart white and cannot immediately receive a credit

A recurring white departure charges a new active mark. Therefore
when its successor is at the absolute minimum, a recurring
departure must have been black.
-/
namespace LangtonsAnt.Bilateral.Active.Threshold
open Trim Debit Focus Compact Onset Onset.Cost
open Average hiding step
open Roster Surplus Labels Window Uniform Optimum Growth

variable {s : State} {v p : Point} {xs : List Point} {es : List Nat}
  {k i j b n m t q z P R Q J K : Nat}

def Light (s : State) := s.board s.pos=false

theorem pale (h : Minimal J) (ht : Translates s 0) (hc : Cap s J) : Light s := by
  obtain ⟨xs,hx⟩ := hc.supply
  have hl := extent hc hx.clean (fun p => (hx.mem p).mp)
  apply Bool.eq_false_iff.mpr
  intro he
  have hm := hx.head.mpr he
  have hp := List.length_pos_of_mem hm
  have hg := h.bound (next_phase ht) (hx.outflow he)
  rw [List.length_erase_of_mem hm] at hg
  omega

theorem dark (h : Minimal J) (ht : Translates s 0) (hc : Cap (step s) J)
    (hr : Scanned (step s) s.pos) : s.board s.pos=true := by
  cases he : s.board s.pos with
  | true => rfl
  | false =>
    obtain ⟨xs,hx⟩ := (Growth.backward hc).supply
    have hl := h.bound ht hx
    have hh := hx.inflow he hr
    have hm := extent hc hh.clean (fun p => (hh.mem p).mp)
    rw [List.length_cons] at hm
    omega

theorem turn_right (h : Light s) :
    (step s).pos=move s.pos s.dir.right ∧ (step s).dir=s.dir.right := by
  unfold Light at h
  simp [step,turn,h]

theorem retain (h : p≠s.pos) : (step s).board p=s.board p := flip_other _ h

end LangtonsAnt.Bilateral.Active.Threshold

/-!
# Three right turns after a move return to the departure site

Here d is the actual direction of the first move. Its colour need
not be specified. All intermediate sites differ from the origin.
-/
namespace LangtonsAnt.Bilateral.Active.Threshold
open Trim Debit Focus Compact Onset Onset.Cost
open Average hiding step
open Roster Surplus Labels Window Uniform Optimum Growth

variable {s : State} {v p : Point} {xs : List Point} {es : List Nat}
  {k i j b n m t q z P R Q J K : Nat}

theorem square (p : Point) (d : Direction) :
    p≠move p d ∧ p≠move (move p d) d.right ∧
    p≠move (move (move p d) d.right) d.right.right ∧
    move (move (move (move p d) d.right) d.right.right) d.right.right.right=p ∧
    d.right.right.right.right=d := by
  cases d <;> simp [move,Direction.right,Prod.ext_iff] <;> omega

theorem corner (a : Light (step s)) (b : Light (step (step s)))
    (c : Light (step (step (step s)))) :
    s.pos≠(step s).pos ∧ s.pos≠(step (step s)).pos ∧
    s.pos≠(step (step (step s))).pos ∧ (step (step (step (step s)))).pos=s.pos ∧
    (step (step (step (step s)))).dir.right=(step s).dir := by
  rw [(turn_right c).1,(turn_right c).2,
    (turn_right b).1,(turn_right b).2,(turn_right a).1,(turn_right a).2]
  exact square s.pos (step s).dir

theorem no_third_white (h : Minimal J) (ht : Translates s 0)
    (ha : Cap (step s) J) (hb : Cap (step (step s)) J)
    (hc' : Light (step (step (step s)))) : False := by
  have ha' := pale h (next_phase ht) ha
  have hb' := pale h (next_phase (next_phase ht)) hb
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := corner ha' hb' hc'
  have hd := dark h ht ha ⟨3,h₃⟩
  have he : Light (step (step (step (step s)))) := by
    unfold Light
    rw [h₃,retain h₂,retain h₁,retain h₀]
    change flip s.board s.pos s.pos=false
    rw [flip_same,hd] <;> rfl
  have hp : Scanned (step (step s)) (step s).pos := by
    refine ⟨3,?_⟩
    change (step (step (step (step (step s))))).pos=(step s).pos
    rw [(turn_right he).1,h₃,h₄] <;> rfl
  have hy := dark h (next_phase ht) hb hp
  exact Bool.noConfusion (hy.symm.trans ha')

theorem impossible (h : Minimal J) (ht : Translates s 0)
    (ha : Cap (step s) J) (hb : Cap (step (step s)) J)
    (hc : Cap (step (step (step s))) J) : False :=
  no_third_white h ht ha hb (pale h (next_phase (next_phase (next_phase ht))) hc)

end LangtonsAnt.Bilateral.Active.Threshold

/-!
# Excluding three consecutive minimum phases, including time zero

For a window starting at zero, transport its three low witnesses
forward by the same positive period, so there is always an actual
predecessor. No inverse extension of the initial state is assumed.
-/
namespace LangtonsAnt.Bilateral.Active.Threshold
open Trim Debit Focus Compact Onset Onset.Cost
open Average hiding step
open Roster Surplus Labels Window Uniform Optimum Growth

variable {s : State} {v p : Point} {xs : List Point} {es : List Nat}
  {k i j b n m t q z P R Q J K : Nat}

theorem raise (hg : HighwayFrom s 0 P v) (hc : low s J i) : low s J (i+P) := by
  unfold low
  rw [run_add]
  exact Density.after (suffix hg (Nat.zero_le i)) hc

theorem triple (h : Minimal J) (hg : HighwayFrom s 0 P v) (hp : 0<P)
    (ha : low s J b) (hb : low s J (b+1)) (hc : low s J (b+2)) : False := by
  let i := b+P-1
  have ht : Translates s 0 := ⟨P,v,hp,hg.drift_ne_zero hp,hg⟩
  have ha' : low s J (i+1) := by
    rw [show i+1=b+P by unfold i;omega]
    exact raise hg ha
  have hb' : low s J (i+2) := by
    rw [show i+2=b+1+P by unfold i;omega]
    exact raise hg hb
  have hc' : low s J (i+3) := by
    rw [show i+3=b+2+P by unfold i;omega]
    exact raise hg hc
  exact impossible h (run_translates ht i) ha' hb' hc'

theorem short (h : Minimal J) (hg : HighwayFrom s 0 P v) (hp : 0<P)
    (he : Sampled (low s J) b 3 es) : es.length≤2 := by
  have hx : ∃ i, b≤i ∧ i<b+3 ∧ i ∉ es := by
    apply Classical.byContradiction
    intro hn
    have hall (j : Nat) (hj : b≤j) (hl : j<b+3) : low s J j :=
      (he.2 j (Classical.byContradiction fun e => hn ⟨j,hj,hl,e⟩)).2.2
    exact triple h hg hp (hall b (by omega) (by omega))
      (hall (b+1) (by omega) (by omega)) (hall (b+2) (by omega) (by omega))
  obtain ⟨i,hb,hl,hn⟩ := hx
  have hs : es ⊆ (List.range' b 3).erase i := by
    intro j hj
    have hh : j≠i := fun he => hn (he ▸ hj)
    obtain ⟨h₀,h₁,_⟩ := he.2 _ hj
    exact (List.mem_erase_of_ne hh).mpr (List.mem_range'_1.mpr ⟨h₀,h₁⟩)
  have hi : i ∈ List.range' b 3 := List.mem_range'_1.mpr ⟨hb,hl⟩
  have hh := he.1.length_le_of_subset hs
  rw [List.length_erase_of_mem hi,List.length_range'] at hh
  exact hh

end LangtonsAnt.Bilateral.Active.Threshold

/-!
# A 2/3 upper price at the threshold

Take three copies of the proposed period sample before dividing
into blocks. This avoids imposing divisibility of the period by
three or carrying any end loss into the whole-period rate.
-/
namespace LangtonsAnt.Bilateral.Active.Threshold
open Trim Debit Focus Compact Onset Onset.Cost
open Average hiding step
open Roster Surplus Labels Window Uniform Optimum Growth

variable {s : State} {v p : Point} {xs : List Point} {es : List Nat}
  {k i j b n m t q z P R Q J K : Nat}

theorem blocks (h : Minimal J) (hg : HighwayFrom s 0 P v) (hp : 0<P)
    (he : Sampled (low s J) b (3*m) es) : es.length≤2*m := by
  induction m generalizing b es with
  | zero =>
    have hh := he.size
    omega
  | succ m ih =>
    rw [Nat.mul_succ] at he ⊢
    obtain ⟨ys,zs,hy,hz,hl⟩ := split_sample he (by omega : 3≤3*m+3)
    have hs := short h hg hp hy
    rw [Nat.add_sub_cancel] at hz
    have hx := ih hz
    omega

theorem rate (h : Minimal J) : Rate (All J) 2 3 := by
  apply Average.sufficient
  intro s _ P v hp hg es he
  obtain ⟨xs,hx,hl⟩ := repeat_sample hg he 3
  rw [← hl]
  exact blocks h hg hp hx

theorem positive_iff (h : Minimal J) (g : Best k z P) :
    0<z ↔ J≤k := by
  constructor
  · intro hz
    apply Nat.le_of_not_gt
    intro hk
    have hh := (Uniform.exact_criterion k).mpr (h.2 _ hk)
    have hr := Uniform.scarce.mpr hh
    have hx := (g.iff_rate 0 1).mp hr
    rw [Nat.mul_one,Nat.zero_mul] at hx
    omega
  · intro hk
    rcases g.2 with ⟨_,_,hn⟩|⟨hz,_⟩
    · exact False.elim (hn (h.1.weaken hk))
    · exact hz

theorem interior (h : Minimal J) (g : Best J z P) :
    0<z ∧ z<P ∧ 3*z≤2*P := by
  have hh := (g.iff_rate 2 3).mp (rate h)
  have hp := g.denominator
  exact ⟨(positive_iff h g).mpr (Nat.le_refl _),by omega,by omega⟩

end LangtonsAnt.Bilateral.Active.Threshold

/-!
# The first full-rate cap is strictly later

The standard seed only supplies upper bounds on the two thresholds.
-/
namespace LangtonsAnt.Bilateral.Active.Threshold
open Trim Debit Focus Compact Onset Onset.Cost
open Average hiding step
open Roster Surplus Labels Window Uniform Optimum Growth

variable {s : State} {v p : Point} {xs : List Point} {es : List Nat}
  {k i j b n m t q z P R Q J K : Nat}

def Full (k : Nat) := ∃ P, Best k P P

def First (K : Nat) := Full K ∧ ∀ k, k<K → ¬Full k

theorem first : ∃ K, First K ∧ K≤22 := by
  obtain ⟨z,P,h⟩ := exists_best 22
  have hh : Full 22 := ⟨P,by rwa [Crown.saturation h (Nat.le_refl _)] at h⟩
  obtain ⟨K,hK,hf⟩ := exists_first_nat Full ⟨22,hh⟩
  exact ⟨K,⟨hK,hf⟩,Nat.le_of_not_gt fun hn => hf 22 hn hh⟩

theorem full_iff (h : First K) (g : Best k z P) : z=P ↔ K≤k := by
  constructor
  · intro he
    exact Nat.le_of_not_gt (fun hl => h.2 k hl ⟨P,by rwa [he] at g⟩)
  · intro hk
    obtain ⟨R,hR⟩ := h.1
    have gg : Best (K+(k-K)) z P := by rwa [Nat.add_sub_of_le hk]
    exact saturated hR hR.denominator gg (by omega)

theorem ordered (h : Minimal J) (f : First K) : J<K := by
  obtain ⟨R,hR⟩ := f.1
  have hj := (positive_iff h hR).mp hR.denominator
  have hn : J≠K := by
    intro he
    subst K
    have := (interior h hR).2.1
    omega
  omega

end LangtonsAnt.Bilateral.Active.Threshold

/-!
# Simultaneous classification of the active-rate regimes
-/
namespace LangtonsAnt.Bilateral.Active.Threshold
open Trim Debit Focus Compact Onset Onset.Cost
open Average hiding step
open Roster Surplus Labels Window Uniform Optimum Growth

variable {s : State} {v p : Point} {xs : List Point} {es : List Nat}
  {k i j b n m t q z P R Q J K : Nat}

def Regimes (J K : Nat) :=
  1≤J ∧ J≤11 ∧ J<K ∧ K≤22 ∧ Minimal J ∧ First K ∧
  ∀ k z P, Best k z P →
    (z=0 ↔ k<J) ∧ (z=P ↔ K≤k) ∧
    (k=J → 3*z≤2*P) ∧
    (J≤k → Affine (All k) z P) ∧
    (J≤k → k<K → ∀ q Q, Best (k+1) q Q → z*Q<q*P)

theorem classify : ∃ J K, Regimes J K := by
  obtain ⟨J,h,hj,hl⟩ := Threshold.minimum
  obtain ⟨K,f,hk⟩ := Threshold.first
  refine ⟨J,K,hj,hl,ordered h f,hk,h,f,?_⟩
  intro k z P g
  have hp := positive_iff h g
  have hf := full_iff f g
  refine ⟨by omega,hf,?_,fun hu => endpoint g (hp.mpr hu),?_⟩
  · rintro rfl
    exact (interior h g).2.2
  · intro hu hv q Q hh
    have hb := fits g
    exact rise g hh (hp.mpr hu) (by omega)

end LangtonsAnt.Bilateral.Active.Threshold
