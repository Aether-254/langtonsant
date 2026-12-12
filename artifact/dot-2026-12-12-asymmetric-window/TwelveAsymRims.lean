import TwelveAsymWindow
import SpanTwelveInk
import TenRectangle

/-!
# Unequal trim widths in a nonstandard strip of span fourteen

In any sufficiently fresh passage the lower rim is forced in a block
of 24 columns, and the upper rim in only 18. Arrival and the next
inked board are distinguished. For translated tails the two bounds
give separate inequalities on one period, without primitivity.
-/
namespace LangtonsAnt.Twelve.Energy.Certified
open DiagonalStrip

/-- This implication is finite and uses neither a support hypothesis
nor prior or future global strip confinement. -/
theorem asymmetric_obstruction {s : State} {X B : Int} {N : Nat}
    (hw : s.pos.1 < X-5)
    (hf : ∀ p : Point, X-5 ≤ p.1 → s.board p=false)
    (hs : ∀ i, i≤N → X-6 ≤ (run s i).pos.1 → (run s i).pos.1 ≤ X+17 →
      B ≤ weight (run s i).pos ∧ (X ≤ (run s i).pos.1 → weight (run s i).pos ≤ B+14))
    (hr : X+17 ≤ (run s N).pos.1)
    (hn : ¬ EventuallyStandard s) :
    ∃ i j, i ≤ N ∧ j ≤ N ∧
      X-6 ≤ (run s i).pos.1 ∧ (run s i).pos.1 ≤ X+17 ∧
      X ≤ (run s j).pos.1 ∧ (run s j).pos.1 ≤ X+17 ∧
      weight (run s i).pos=B ∧ weight (run s j).pos=B+14 := by
  have no (C : Int)
      (lo : ∀ i, i≤N → X-6 ≤ (run s i).pos.1 → (run s i).pos.1 ≤ X+17 →
        C ≤ weight (run s i).pos)
      (hi : ∀ i, i≤N → X ≤ (run s i).pos.1 → (run s i).pos.1 ≤ X+17 →
        weight (run s i).pos ≤ C+13) : False := by
    obtain ⟨T,hT⟩ := standard_thirteen hw hf lo hi hr
    exact hn ⟨T,(2,-2),by simp [DiagonalDrift],hT⟩
  have lower : ∃ i, i≤N ∧ X-6 ≤ (run s i).pos.1 ∧ (run s i).pos.1 ≤ X+17 ∧
      weight (run s i).pos=B := by
    apply Classical.byContradiction
    intro h
    apply no (B+1)
    · intro i hi hl hu
      have hne : weight (run s i).pos ≠ B := fun he => h ⟨i,hi,hl,hu,he⟩
      have := hs i hi hl hu
      omega
    · intro i hi hl hu
      have := hs i hi (by omega) hu
      omega
  have upper : ∃ i, i≤N ∧ X ≤ (run s i).pos.1 ∧ (run s i).pos.1 ≤ X+17 ∧
      weight (run s i).pos=B+14 := by
    apply Classical.byContradiction
    intro h
    apply no B (fun i hi hl hu => (hs i hi hl hu).1)
    intro i hi hl hu
    have hne : weight (run s i).pos ≠ B+14 := fun he => h ⟨i,hi,hl,hu,he⟩
    have := hs i hi (by omega) hu
    omega
  obtain ⟨i,hi,hl,hu,hb⟩ := lower
  obtain ⟨j,hj,hl',hu',ht⟩ := upper
  exact ⟨i,j,hi,hj,hl,hu,hl',hu',hb,ht⟩

theorem asymmetric_rims {s : State} (hf : FiniteSupport s.board) (B : Int) (S : Nat)
    (hs : ∀ n≥S, B ≤ weight (run s n).pos ∧ weight (run s n).pos ≤ B+14)
    (hn : ¬EventuallyStandard s) :
    ∃ A : Int, ∀ X≥A, ∀ N : Nat, X+17 ≤ (run s (S+N)).pos.1 →
      ∃ i j, S≤i ∧ i≤S+N ∧ S≤j ∧ j≤S+N ∧
        X-6≤(run s i).pos.1 ∧ (run s i).pos.1≤X+17 ∧
        X≤(run s j).pos.1 ∧ (run s j).pos.1≤X+17 ∧
        weight (run s i).pos=B ∧ weight (run s j).pos=B+14 := by
  let t := run s S
  obtain ⟨A,hA,hclear⟩ := fresh_east_cut (finiteSupport_run s hf S)
  refine ⟨A+5,fun X hX N hN => ?_⟩
  have hr (n : Nat) : run t n = run s (S+n) := (run_add s S n).symm
  have hwn : ¬EventuallyStandard t := by
    rintro ⟨T,v,hv,hT⟩
    exact hn ⟨S+T,v,hv,WidthTen.standard_of_suffix hT⟩
  have hx : t.pos.1 < X-5 := by dsimp [t];omega
  obtain ⟨i,j,hi,hj,hix,hix',hjx,hjx',hiw,hjw⟩ :=
    asymmetric_obstruction (B:=B) (N:=N) hx (fun p hp => hclear _ (by omega))
      (fun n _ _ _ => by rw [hr];have := hs (S+n) (by omega);omega) (by rwa [hr]) hwn
  rw [hr] at hix hix' hiw hjx hjx' hjw
  exact ⟨S+i,S+j,by omega,by omega,by omega,by omega,hix,hix',hjx,hjx',hiw,hjw⟩

/-- Exact ink one tick after the observed hit. No independent alignment
theorem is required: the forced fresh lower visit itself certifies it. -/
theorem asymmetric_ink_before {s : State} {X B : Int} {N : Nat}
    (hw : s.pos.1 < X-6)
    (hf : ∀ p : Point, X-6 ≤ p.1 → s.board p=false)
    (hs : ∀ i, i≤N+1 → B ≤ weight (run s i).pos ∧ weight (run s i).pos ≤ B+14)
    (hr : X+17 ≤ (run s N).pos.1)
    (hn : ¬ EventuallyStandard s) :
    (B+1)%2=axisParity s ∧ ∃ p q : Point,
      X-6≤p.1 ∧ p.1≤X+17 ∧ X≤q.1 ∧ q.1≤X+17 ∧ weight p=B ∧ weight q=B+14 ∧
      (run s (N+1)).board p=true ∧ (run s (N+1)).board q=true := by
  obtain ⟨i,j,hi,hj,hix,hix',hjx,hjx',hiw,hjw⟩ :=
    asymmetric_obstruction (X:=X) (B:=B) (by omega) (fun p hp => hf _ (by omega))
      (fun n h _ _ => by have := hs n (by omega);omega) hr hn
  have hnpar := WidthTen.no_fresh_vertical_rim (B:=B) (H:=B+14) (N:=N+1) hw
    (fun p hx _ _ => hf p hx) (fun n h _ => hs n h) (by omega : i<N+1) hix (.inl hiw)
  have hpar : 0 ≤ axisParity s ∧ axisParity s ≤ 1 := by unfold axisParity;omega
  have ha : (B+1)%2=axisParity s := by omega
  have ink (u : Nat) (hu : u ≤ N) (hx : X-6 ≤ (run s u).pos.1)
      (hwt : weight (run s u).pos = B ∨ weight (run s u).pos = B+14) :
      (run s (N+1)).board (run s u).pos=true := by
    have hne : s.pos ≠ (run s u).pos := by
      intro h
      have := congrArg Prod.fst h
      omega
    exact (WidthTen.Certified.fresh_even_rim_ink (by decide : (14:Int)%2=0)
      ha (hf _ hx) hne hs hwt).2 ⟨u,by omega,rfl⟩
  exact ⟨ha,_,_,hix,hix',hjx,hjx',hiw,hjw,ink i hi hix (.inl hiw),
    ink j hj (by omega) (.inr hjw)⟩

theorem asymmetric_ink {s : State} (hf : FiniteSupport s.board) (B : Int) (S : Nat)
    (hs : ∀ n≥S, B ≤ weight (run s n).pos ∧ weight (run s n).pos ≤ B+14)
    (hn : ¬EventuallyStandard s) :
    ∃ A : Int, ∀ X≥A, ∀ N : Nat, X+17 ≤ (run s (S+N)).pos.1 →
      ∃ p q : Point, X-6≤p.1 ∧ p.1≤X+17 ∧ X≤q.1 ∧ q.1≤X+17 ∧
        weight p=B ∧ weight q=B+14 ∧
        (run s (S+N+1)).board p=true ∧ (run s (S+N+1)).board q=true := by
  let t := run s S
  obtain ⟨A,hA,hclear⟩ := fresh_east_cut (finiteSupport_run s hf S)
  refine ⟨A+6,fun X hX N hN => ?_⟩
  have hr (n : Nat) : run t n = run s (S+n) := (run_add s S n).symm
  have hwn : ¬EventuallyStandard t := by
    rintro ⟨T,v,hv,hT⟩
    exact hn ⟨S+T,v,hv,WidthTen.standard_of_suffix hT⟩
  have hx : t.pos.1 < X-6 := by dsimp [t];omega
  have h := (asymmetric_ink_before (B:=B) (N:=N) hx (fun p hp => hclear _ (by omega))
    (fun n _ => by rw [hr];exact hs _ (by omega)) (by rwa [hr]) hwn).2
  rwa [hr,←Nat.add_assoc] at h


/-- The two one-period residue covers. -/
theorem asymmetric_residues {s : State} {B m : Int} {S T P : Nat}
    (hf : FiniteSupport s.board) (hm : 0 < m) (hp : 0 < P)
    (hh : HighwayFrom s T P (m,-m))
    (hs : ∀ n ≥ S, B ≤ weight (run s n).pos ∧ weight (run s n).pos ≤ B+14)
    (hn : ¬ EventuallyStandard s) :
    ∀ c : Int, ∃ i < P, ∃ j < P, ∃ a b : Int,
      -6 ≤ a ∧ a ≤ 17 ∧ 0 ≤ b ∧ b ≤ 17 ∧
      ((run s (S+T+i)).pos.1)%m = (c+a)%m ∧
      ((run s (S+T+j)).pos.1)%m = (c+b)%m ∧
      weight (run s (S+T+i)).pos = B ∧ weight (run s (S+T+j)).pos = B+14 := by
  let U := S+T
  have hs' (n : Nat) (h : U ≤ n) := hs n (by dsimp [U] at h; omega)
  obtain ⟨A,hA⟩ := asymmetric_rims hf B U hs' hn
  intro c
  let X := A + ((c-A)%m)
  have hX : A ≤ X := by have := Int.emod_nonneg (c-A) (by omega : m ≠ 0); dsimp [X]; omega
  have hmod : X%m = c%m := by
    dsimp [X]
    rw [Int.add_emod,Int.emod_emod,←Int.add_emod,show A+(c-A)=c by omega]
  have hx (n : Nat) (ht : U ≤ n) :
      (run s (n+P)).pos.1 = (run s n).pos.1 + m :=
    congrArg Prod.fst (hh n (by dsimp [U] at ht; omega)).1
  have grow (k : Nat) :
      (run s (U+P*k)).pos.1 = (run s U).pos.1 + (k:Int)*m := by
    simpa only [Nat.add_zero] using x_period_blocks hx k 0
  let rounds := (X+(17:Nat)-(run s U).pos.1).toNat
  have hK : X+(17:Nat) ≤ (run s (U+P*rounds)).pos.1 := by
    rw [grow]
    have hm' := Int.mul_le_mul_of_nonneg_left (show 1 ≤ m by omega)
      (show 0 ≤ (rounds:Int) by omega)
    dsimp [rounds] at *
    rw [Int.mul_one] at hm'
    omega
  obtain ⟨u,v,hu,hu',hv,hv',hux,hux',hvx,hvx',huw,hvw⟩ := hA X hX (P*rounds) hK
  let i := (u-U)%P
  let j := (v-U)%P
  let a := (run s u).pos.1 - X
  let b := (run s v).pos.1 - X
  have hi : i<P := Nat.mod_lt _ hp
  have hj : j<P := Nat.mod_lt _ hp
  have sample (t : Nat) (ht : U ≤ t) :
      ((run s (U+(t-U)%P)).pos.1)%m = ((run s t).pos.1)%m ∧
      weight (run s (U+(t-U)%P)).pos = weight (run s t).pos := by
    let k := (t-U)/P
    let l := (t-U)%P
    have ht' : U+P*k+l=t := by
      have h := Nat.div_add_mod (t-U) P
      dsimp [k,l]
      omega
    have hx' := x_period_blocks hx k l
    rw [ht'] at hx'
    have hy (n : Nat) (hn : U ≤ n) :
        (run s (n+P)).pos.2 = (run s n).pos.2 + -m :=
      congrArg Prod.snd (hh n (by dsimp [U] at hn; omega)).1
    have hy' (K L : Nat) :
        (run s (U+P*K+L)).pos.2 = (run s (U+L)).pos.2 + (K:Int)*(-m) := by
      induction K with
      | zero => simp
      | succ K ih =>
        rw [show U+P*(K+1)+L=U+P*K+L+P by rw [Nat.mul_succ]; omega,hy _ (by omega),ih,
          Int.natCast_succ,Int.add_mul,Int.one_mul]
        omega
    have hys := hy' k l
    rw [ht'] at hys
    change ((run s (U+l)).pos.1)%m = ((run s t).pos.1)%m ∧
      weight (run s (U+l)).pos = weight (run s t).pos
    constructor
    · rw [hx']
      simp [Int.add_emod]
    · unfold weight
      rw [hx',hys,Int.mul_neg]
      omega
  obtain ⟨ha,hwa⟩ := sample u hu
  obtain ⟨hb,hwb⟩ := sample v hv
  refine ⟨i,hi,j,hj,a,b,by dsimp [a]; omega,by dsimp [a]; omega,
    by dsimp [b]; omega,by dsimp [b]; omega,?_,?_,hwa.trans huw,hwb.trans hvw⟩
  · change ((run s (U+i)).pos.1)%m=(c+a)%m
    rw [ha,show (run s u).pos.1=X+a by dsimp [a]; omega,Int.add_emod X a,hmod,←Int.add_emod]
  · change ((run s (U+j)).pos.1)%m=(c+b)%m
    rw [hb,show (run s v).pos.1=X+b by dsimp [b]; omega,Int.add_emod X b,hmod,←Int.add_emod]

private theorem block_cover_count {L : Nat} {m : Int} (hm : 0 < m) {P : Nat}
    (x : Nat → Int) (keep : Nat → Bool)
    (h : ∀ c : Int, ∃ i<P, ∃ a : Int, -(L:Int) ≤ a ∧ a ≤ 17 ∧
      x i % m = (c+a)%m ∧ keep i = true) :
    m.toNat ≤ (L+18)*((List.range P).filter keep).length := by
  let phases := (List.range P).filter keep
  let offsets := List.range (L+18)
  let code := fun i d : Nat => ((x i-((d:Int)-L))%m).toNat
  let pool := phases.flatMap (fun i => offsets.map (code i))
  have hsub : List.range m.toNat ⊆ pool := by
    intro c hc
    have hc' := List.mem_range.mp hc
    obtain ⟨i,hi,a,ha,ha',he,hkeep⟩ := h (c:Int)
    let d := (a+L).toNat
    have hd : d < L+18 := by dsimp [d]; omega
    have hda : (d:Int)-L = a := by dsimp [d]; omega
    have hcv : (c:Int)%m = c := Int.emod_eq_of_lt (by omega) (by omega)
    have hcode : code i d = c := by
      dsimp [code]
      rw [hda,Int.sub_emod,he,←Int.sub_emod,show (c:Int)+a-a=c by omega,hcv]
      rfl
    exact List.mem_flatMap.mpr ⟨i,List.mem_filter.mpr ⟨List.mem_range.mpr hi,hkeep⟩,
      List.mem_map.mpr ⟨d,List.mem_range.mpr hd,hcode⟩⟩
  have hlen (ls : List Nat) :
      (ls.flatMap (fun i => offsets.map (code i))).length = (L+18)*ls.length := by
    induction ls with
    | nil => rfl
    | cons a ls ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_map,offsets,List.length_range,
        List.length_cons,ih,Nat.mul_succ,Nat.add_comm]
  have h' := List.nodup_range.length_le_of_subset hsub
  simpa only [List.length_range,pool,hlen] using h'

/-- Distinct lower and upper phase counts. -/
theorem asymmetric_periodic_counts {s : State} {B m : Int} {S T P : Nat}
    (hf : FiniteSupport s.board) (hm : 0 < m) (hp : 0 < P)
    (hh : HighwayFrom s T P (m,-m))
    (hs : ∀ n ≥ S, B ≤ weight (run s n).pos ∧ weight (run s n).pos ≤ B+14)
    (hn : ¬ EventuallyStandard s) :
    m.toNat ≤ 24*((List.range P).filter
        (fun i => decide (weight (run s (S+T+i)).pos=B))).length ∧
    m.toNat ≤ 18*((List.range P).filter
        (fun i => decide (weight (run s (S+T+i)).pos=B+14))).length := by
  have h := asymmetric_residues hf hm hp hh hs hn
  constructor
  · apply block_cover_count (L:=6) hm (fun i => (run s (S+T+i)).pos.1)
    intro c
    obtain ⟨i,hi,j,hj,a,b,h₁,h₂,h₃,h₄,ha,hb,hwa,hwb⟩ := h c
    exact ⟨i,hi,a,h₁,h₂,ha,decide_eq_true hwa⟩
  · apply block_cover_count (L:=0) hm (fun i => (run s (S+T+i)).pos.1)
    intro c
    obtain ⟨i,hi,j,hj,a,b,h₁,h₂,h₃,h₄,ha,hb,hwa,hwb⟩ := h c
    exact ⟨j,hj,b,h₃,h₄,hb,decide_eq_true hwb⟩

#print axioms asymmetric_obstruction
#print axioms asymmetric_rims
#print axioms asymmetric_ink_before
#print axioms asymmetric_ink
#print axioms asymmetric_residues
#print axioms asymmetric_periodic_counts

end LangtonsAnt.Twelve.Energy.Certified

