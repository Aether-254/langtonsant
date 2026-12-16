import ActiveCorridor

/-!
# The outbound wake at arbitrary aligned depths

All states here are in the common seed entrance frame. The phase-49
toggle is at 104(k+13)+49. Above z(k)=2−4k the outbound path has
already cleared the entire region before this toggle. The returning
reference avoids the remaining outbound strip there.
-/
namespace LangtonsAnt.Bilateral.Active.Align
open Trim Debit Focus Compact Sparse Onset Onset.Cost Mirror Corridor

variable {s r u : State} {p q v : Point} {d : Direction}
  {a b i j n k t m R N K P Q : Nat}

def z (k : Nat) : Int := 2-4*(k : Int)
def Above (k : Nat) (p : Point) := z k≤weight p
def epoch (k : Nat) := trailDelay+104*(k-2)
def sample (u : State) (k : Nat) := run (flip49 u k) (epoch k)

theorem shrink (h : k≤m) (hp : Above k p) : Above m p := by
  unfold Above z at hp ⊢
  omega

theorem outbound_weight (h : phase49Time k≤n) :
    weight (run highwaySeed.toState n).pos≤ -4*(k : Int) := by
  obtain ⟨m,i,hi,rfl⟩ : ∃ m i, i<104 ∧ n=104*m+i :=
    ⟨n/104,n%104,by omega,by omega⟩
  have hw := cycle_weight_check ⟨i,hi⟩
  rw [seed_pos_decomp m i hi]
  unfold phase49Time at h
  simp only [weight] at hw ⊢
  omega

theorem gone (hp : Above k p) (h : phase49Time k≤n) :
    (run highwaySeed.toState n).pos≠p := by
  intro he
  have hw := outbound_weight h
  rw [he] at hw
  unfold Above z at hp
  omega

theorem off (hp : Above k p) :
    (ref k).board p=(run highwaySeed.toState (phase49Time k)).board p := by
  unfold ref flip49
  exact flipCell_board_ne (s:=run highwaySeed.toState (phase49Time k))
    (gone hp (Nat.le_refl _)).symm

theorem frozen (hp : Above k p) (m : Nat) : (ref (k+m)).board p=(ref k).board p := by
  rw [off (shrink (by omega : k≤k+m) hp),off hp]
  have he : phase49Time (k+m)=phase49Time k+104*m := by
    unfold phase49Time
    omega
  rw [he,run_add _ (phase49Time k)]
  apply board_unchanged_of_avoids
  intro j _
  rw [← run_add]
  exact gone hp (by omega)

theorem avoid_wake (hp : Above k p) (ht : TrailStrip p) (hw : weight p≤0) (n : Nat) :
    (run (ref k) n).board p=(ref k).board p := by
  apply board_unchanged_of_avoids
  intro j _ he
  have hr := ref49_region k j
  rw [← ((reference k) j).1,he] at hr
  unfold region49 at hr
  rw [southwest_offset] at hr
  unfold Above z at hp
  simp only [weight] at hr hp hw
  rcases hr with hh|hh|hh
  · omega
  · exact hh ht
  · omega

theorem shifted (k m : Nat) :
    translate (offset (-2,-2) (k+m)) (tmpl49 m)=
      translate (offset (-2,-2) k) (tmpl49 0) := by
  rw [tmpl49_eq,tmpl49_eq,translate_add,translate_add,southwest_offset,southwest_offset]
  congr 1
  apply Prod.ext <;> simp only [addPoint] <;> omega

theorem guide (k m : Nat) :
    RegionAgree (Above k) (run (ref49 (k+m)) (trailDelay+104*m))
      (translate (offset (-2,-2) k) (tmpl49 0)) := by
  have hh := (trail_run_tmpl m).translate (offset (-2,-2) (k+m))
  rw [shifted,← translate_run] at hh
  apply hh.mono
  intro p hp
  rw [southwest_offset]
  simp only [Above,z,weight,subPoint] at hp ⊢
  omega

end LangtonsAnt.Bilateral.Active.Align

/-!
# Match the complete high side before old-side contact
-/
namespace LangtonsAnt.Bilateral.Active.Align
open Trim Debit Focus Compact Sparse Onset Onset.Cost Mirror Corridor

variable {s r u : State} {p q v : Point} {d : Direction}
  {a b i j n k t m R N K P Q : Nat}

theorem on_guide (hp : Above k p) (he : ¬TrailStrip p ∨ 0<weight p) (m : Nat) :
    (run (ref (k+m)) (trailDelay+104*m)).board p=
      (translate (offset (-2,-2) k) (tmpl49 0)).board p :=
  ((flip49_seed_ref_run (k+m) (trailDelay+104*m)).board p (Or.inr he)).trans
    ((guide k m).board p hp)

theorem guide_at (hp : Above k p) (he : ¬TrailStrip p ∨ 0<weight p) :
    (run (ref k) trailDelay).board p=
      (translate (offset (-2,-2) k) (tmpl49 0)).board p := by
  have zero (d n : Nat) (f : Nat → State) (r : Point) :
      (run (f (d+0)) (n+104*0)).board r=(run (f d) n).board r := rfl
  exact (zero k trailDelay ref p).symm.trans (on_guide hp he 0)

theorem wake (k m : Nat) : RegionAgree (Above k)
    (run (ref (k+m)) (trailDelay+104*m)) (run (ref k) trailDelay) := by
  have hh := aligned (Nat.le_refl trailDelay) k m
  refine ⟨hh.1,hh.2,?_⟩
  intro p hp
  by_cases he : ¬TrailStrip p ∨ 0<weight p
  · exact (on_guide hp he m).trans (guide_at hp he).symm
  · have ht : TrailStrip p := Classical.byContradiction (fun hn => he (Or.inl hn))
    have hw : weight p≤0 := Int.not_lt.mp (fun hn => he (Or.inr hn))
    have ho := avoid_wake (shrink (by omega : k≤k+m) hp) ht hw (trailDelay+104*m)
    exact ho.trans ((frozen hp m).trans (avoid_wake hp ht hw trailDelay).symm)

theorem front (k j : Nat) : Above k (run (run (ref k) trailDelay) j).pos := by
  have hw := seed_run_weight j
  rw [← run_add,location,trail_tail_pos,southwest_offset]
  simp only [Above,z,weight,addPoint] at hw ⊢
  omega

theorem phased (hk : 26≤k) (m : Nat) : RegionAgree (Above k)
    (run (ref (k+m)) (epoch (k+m))) (run (ref k) (epoch k)) := by
  have hh := (wake k m).run (104*(k-2)) (fun j _ => front k j)
  have he : epoch (k+m)=trailDelay+104*m+104*(k-2) := by unfold epoch;omega
  rw [← run_add,← run_add,← he] at hh
  exact hh

theorem sampled (ha : AgreesBelow 0 u highwaySeed.toState) (hk : 26≤k) :
    sample u k=perturb (old u) (run (ref k) (epoch k)) := by
  rw [sample,loaded ha k]
  exact run_perturb_avoids _ _ _ (fun _ hj => cold _ (Corridor.safe hk hj))

theorem compare (ha : AgreesBelow 0 u highwaySeed.toState) (hk : 26≤k) (hm : k≤m) :
    RegionAgree (Above k) (sample u m) (sample u k) := by
  rw [sampled ha (Nat.le_trans hk hm),sampled ha hk]
  obtain ⟨j,rfl⟩ : ∃ j, m=k+j := ⟨m-k,by omega⟩
  exact (phased hk j).perturb (old u)

theorem pose (ha : AgreesBelow 0 u highwaySeed.toState) (hk : 26≤k) :
    (sample u k).pos=(35,-41) ∧ (sample u k).dir=.south := by
  have ht := trail_run_tmpl (k-2)
  rw [sampled ha hk]
  change (run (ref k) (epoch k)).pos=(35,-41) ∧ (run (ref k) (epoch k)).dir=.south
  rw [epoch,location,direction,ht.pos,ht.dir,tmpl49_eq,southwest_offset]
  change addPoint (-2*(k:Int),-2*(k:Int))
    (addPoint (2*((k-2:Nat):Int)+39,2*((k-2:Nat):Int)-37) (0,0))=(35,-41) ∧
      Direction.south=Direction.south
  refine ⟨?_,rfl⟩
  apply Prod.ext <;> simp only [addPoint] <;> omega

end LangtonsAnt.Bilateral.Active.Align

/-!
# An aligned limit, one finite window at a time

The limit below is a total board, not asserted to have finite
support. No inference to equality for the whole future is made
without an additional hypothesis in the transfer results.
-/
namespace LangtonsAnt.Bilateral.Active.Align
open Trim Debit Focus Compact Sparse Onset Onset.Cost Mirror Corridor

variable {s r u : State} {p q v : Point} {d : Direction}
  {a b i j n k t m R N K P Q : Nat}

def depth (p : Point) := 26+(2-weight p).toNat

def limit (u : State) : State :=
  ⟨fun p => (sample u (depth p)).board p,(35,-41),.south⟩

theorem agrees (ha : AgreesBelow 0 u highwaySeed.toState) (hk : 26≤k) :
    RegionAgree (Above k) (sample u k) (limit u) := by
  refine ⟨(pose ha hk).1,(pose ha hk).2,?_⟩
  intro p hp
  change (sample u k).board p=(sample u (depth p)).board p
  by_cases he : k≤depth p
  · exact ((compare ha hk he).board p hp).symm
  · have hh : Above (depth p) p := by unfold Above z depth;omega
    exact (compare ha (by unfold depth;omega) (by omega : depth p≤k)).board p hh

theorem windows (ha : AgreesBelow 0 u highwaySeed.toState) (xs : List Point) :
    ∃ K, ∀ k, K≤k → ∀ p ∈ xs, (sample u k).board p=(limit u).board p := by
  induction xs with
  | nil => exact ⟨26,by simp⟩
  | cons p l ih =>
    obtain ⟨K,hh⟩ := ih
    refine ⟨K+depth p,?_⟩
    intro k hk q hq
    rcases List.mem_cons.mp hq with rfl|he
    · unfold depth at hk
      exact (agrees ha (by omega : 26≤k)).board _ (by unfold Above z;omega)
    · exact hh k (by omega) q he

theorem walk (r : State) (n : Nat) :
    weight r.pos-(n : Int)≤weight (run r n).pos := by
  induction n with
  | zero => simp
  | succ n ih =>
    change weight r.pos-((n+1 : Nat) : Int)≤
      weight (move (run r n).pos (step (run r n)).dir)
    cases (step (run r n)).dir <;> simp only [weight,move] at ih ⊢ <;> omega

theorem within (u : State) (hj : j+8≤4*k) : Above k (run (limit u) j).pos := by
  have hh := walk (limit u) j
  change (-6 : Int)-(j : Int)≤weight (run (limit u) j).pos at hh
  unfold Above z
  omega

theorem local_run (ha : AgreesBelow 0 u highwaySeed.toState) (hk : 26≤k)
    (hj : j+8≤4*k) :
    RegionAgree (Above k) (run (sample u k) j) (run (limit u) j) :=
  (agrees ha hk).run j (fun _ hi => within _ (by omega))

theorem local_read (ha : AgreesBelow 0 u highwaySeed.toState) (hk : 26≤k)
    (hj : j+8≤4*k) : readColor (sample u k) j=readColor (limit u) j := by
  have hh := local_run ha hk hj
  rw [readColor,readColor,hh.pos]
  exact hh.board _ (within _ hj)

theorem close (ha : AgreesBelow 0 u highwaySeed.toState) (N : Nat) :
    ∃ K, ∀ k, K≤k → ∀ j, j≤N →
      (run (sample u k) j).pos=(run (limit u) j).pos ∧
      (run (sample u k) j).dir=(run (limit u) j).dir ∧
      readColor (sample u k) j=readColor (limit u) j := by
  refine ⟨N+26,?_⟩
  intro k hk j hj
  have hh := local_run ha (by omega : 26≤k) (by omega : j+8≤4*k)
  exact ⟨hh.pos,hh.dir,local_read ha (by omega) (by omega)⟩

end LangtonsAnt.Bilateral.Active.Align

/-!
# Which future conclusions transfer?

A lower bound on x+y along the limit's *entire* future suffices.
It follows, for example, from a physical translation of nonnegative
weight. The converse, taking a limit of a fixed clock that works at
cofinal depths, requires only finite-window convergence.
-/
namespace LangtonsAnt.Bilateral.Active.Align
open Trim Debit Focus Compact Sparse Onset Onset.Cost Mirror Corridor

variable {s r u : State} {p q v : Point} {d : Direction}
  {a b i j n k t m R N K P Q : Nat}

def Held (r : State) := ∃ Z : Int, ∀ n, Z≤weight (run r n).pos

theorem confined (h : HighwayFrom r t P v) (hp : 0<P) (hv : 0≤weight v) : Held r := by
  refine ⟨weight r.pos-((t+P : Nat) : Int),?_⟩
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases he : n<t+P
    · have := walk r n
      omega
    have hs := ih (n-P) (by omega)
    have hh : (run r n).pos=addPoint (run r (n-P)).pos v := by
      have hg := (h (n-P) (by omega)).1
      rw [Nat.sub_add_cancel (by omega : P≤n)] at hg
      exact hg
    rw [hh,weight_addPoint]
    omega

theorem transfer (ha : AgreesBelow 0 u highwaySeed.toState) (hh : Held (limit u)) :
    ∃ K, ∀ k, K≤k → Path (sample u k) (limit u) := by
  obtain ⟨Z,hz⟩ := hh
  refine ⟨26+(2-Z).toNat,?_⟩
  intro k hk j
  have hj := (agrees ha (by omega : 26≤k)).run j
    (fun i _ => show Above k (run (limit u) i).pos by
      have := hz i
      unfold Above z
      omega)
  exact ⟨hj.pos,hj.dir⟩

theorem held_iff (ha : AgreesBelow 0 u highwaySeed.toState) :
    Held (limit u) ↔ ∃ Z : Int, ∀ B : Nat, ∃ k, B≤k ∧
      ∀ n, Z≤weight (run (sample u k) n).pos := by
  constructor
  · intro he
    obtain ⟨K,hK⟩ := transfer ha he
    obtain ⟨Z,hz⟩ := he
    exact ⟨Z,fun B => ⟨B+K,by omega,fun n =>
      by rw [(hK (B+K) (by omega) n).1];exact hz _⟩⟩
  · rintro ⟨Z,hz⟩
    refine ⟨Z,?_⟩
    intro n
    obtain ⟨K,hK⟩ := close ha n
    obtain ⟨k,hk,hh⟩ := hz K
    rw [← (hK k hk n (Nat.le_refl _)).1]
    exact hh n

theorem from_depths (ha : AgreesBelow 0 u highwaySeed.toState)
    (h : ∀ B, ∃ k, B≤k ∧ StandardHighwayFrom (sample u k) t v) :
    StandardHighwayFrom (limit u) t v := by
  constructor
  · intro j hj
    obtain ⟨K,hK⟩ := close ha (j+104)
    obtain ⟨k,hk,hh⟩ := h K
    obtain ⟨p₀,d₀,_⟩ := hK k hk j (by omega)
    obtain ⟨p₁,d₁,_⟩ := hK k hk (j+104) (Nat.le_refl _)
    rw [← p₀,← d₀,← p₁,← d₁]
    exact hh.1 j hj
  · intro j
    obtain ⟨K,hK⟩ := close ha (t+j)
    obtain ⟨k,hk,hh⟩ := h K
    exact (hK k hk _ (Nat.le_refl _)).2.2.symm.trans (hh.2 j)

theorem cofinal_iff (ha : AgreesBelow 0 u highwaySeed.toState) (hv : 0≤weight v) :
    StandardHighwayFrom (limit u) t v ↔
      ∀ B, ∃ k, B≤k ∧ StandardHighwayFrom (sample u k) t v := by
  constructor
  · intro hh B
    obtain ⟨K,hK⟩ := transfer ha (confined hh.1 (by decide) hv)
    exact ⟨B+K,by omega,((hK (B+K) (by omega)).standard _ _).mpr hh⟩
  · exact from_depths ha

theorem to_flips (ha : AgreesBelow 0 u highwaySeed.toState) (hv : 0≤weight v)
    (hs : StandardHighwayFrom (limit u) t v) :
    ∃ K, ∀ k, K≤k → StandardHighwayFrom (flip49 u k) (epoch k+t) v := by
  obtain ⟨K,hK⟩ := transfer ha (confined hs.1 (by decide) hv)
  refine ⟨K,?_⟩
  intro k hk
  have hh := ((hK k hk).standard _ _).mpr hs
  unfold sample at hh
  exact hh.of_run

theorem must_return (ha : AgreesBelow 0 u highwaySeed.toState)
    (h : ∀ B, ∃ k, B≤k ∧ ¬EventuallyStandard (flip49 u k))
    (hd : DiagonalDrift v) (hs : StandardHighwayFrom (limit u) t v) : weight v<0 := by
  apply Int.lt_of_not_ge
  intro hv
  obtain ⟨K,hK⟩ := to_flips ha hv hs
  obtain ⟨k,hk,hh⟩ := h K
  exact hh ⟨_,_,hd,hK _ hk⟩

end LangtonsAnt.Bilateral.Active.Align
