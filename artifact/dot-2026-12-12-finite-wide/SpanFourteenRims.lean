import WideWindowBridge
import SpanTwelveInk

namespace LangtonsAnt.WideWindow
open DiagonalStrip

/-- A nonstandard span-fourteen orbit must display both extreme levels
inside every sufficiently far fresh interval large enough for the
span-thirteen detector. Neither witness is required at the endpoint. -/
theorem fresh_span_fourteen_rims {K : Nat} (sound : AlignedSound K)
    {s : State} (hf : FiniteSupport s.board) (B : Int) (S : Nat)
    (hs : ∀ n≥S, B ≤ weight (run s n).pos ∧ weight (run s n).pos ≤ B+14)
    (hn : ¬EventuallyStandard s) :
    ∃ A : Int, ∀ X≥A, ∀ N : Nat, X+(K+1:Nat) ≤ (run s (S+N)).pos.1 →
      ∃ i j, S≤i ∧ i≤S+N ∧ S≤j ∧ j≤S+N ∧
        X-6≤(run s i).pos.1 ∧ (run s i).pos.1≤X+(K+1:Nat) ∧
        X-6≤(run s j).pos.1 ∧ (run s j).pos.1≤X+(K+1:Nat) ∧
        weight (run s i).pos=B ∧ weight (run s j).pos=B+14 := by
  let t := run s S
  obtain ⟨A,hA,hclear⟩ := fresh_east_cut (finiteSupport_run s hf S)
  refine ⟨A+6,fun X hX N hN => ?_⟩
  have hr (n : Nat) : run t n=run s (S+n) := (run_add s S n).symm
  have hx : t.pos.1<X-6 := by dsimp [t]; omega
  have hwhite : ∀ p : Point, X-6≤p.1 → t.board p=false := fun p hp => hclear p (by omega)
  have reach : X+(K+1:Nat)≤(run t N).pos.1 := by rwa [hr]
  have no (C : Int) (hg : Guard t (X-6) (X+(K+1:Nat)) C (C+13) N) : False := by
    obtain ⟨U,hU⟩ := rectangle_thirteen sound hx hwhite hg reach
    exact hn ⟨S+U,(2,-2),by simp [DiagonalDrift],WidthTen.standard_of_suffix hU⟩
  have lb : ∃ i, i≤N ∧ X-6≤(run t i).pos.1 ∧ (run t i).pos.1≤X+(K+1:Nat) ∧
      weight (run t i).pos=B := by
    apply Classical.byContradiction
    intro h
    apply no (B+1)
    intro i hi hl hu
    have hne : weight (run t i).pos≠B := fun he => h ⟨i,hi,hl,hu,he⟩
    have hband := hs (S+i) (by omega)
    rw [←hr] at hband
    omega
  have ub : ∃ j, j≤N ∧ X-6≤(run t j).pos.1 ∧ (run t j).pos.1≤X+(K+1:Nat) ∧
      weight (run t j).pos=B+14 := by
    apply Classical.byContradiction
    intro h
    apply no B
    intro j hj hl hu
    have hne : weight (run t j).pos≠B+14 := fun he => h ⟨j,hj,hl,hu,he⟩
    have hband := hs (S+j) (by omega)
    rw [←hr] at hband
    omega
  obtain ⟨i,hi,hix,hiy,hiw⟩ := lb
  obtain ⟨j,hj,hjx,hjy,hjw⟩ := ub
  rw [hr] at hix hiy hiw hjx hjy hjw
  exact ⟨S+i,S+j,by omega,by omega,by omega,by omega,hix,hiy,hjx,hjy,hiw,hjw⟩

/-- If the orbit is also a positively translating diagonal tail, every
block of K+8 horizontal residues meets each rim. The two
rim witnesses need not occur simultaneously or at the same column. -/
theorem span_fourteen_periodic_covers_residues {K : Nat} (sound : AlignedSound K) {s : State} {B m : Int} {S T P : Nat}
    (hf : FiniteSupport s.board) (hm : 0 < m) (hp : 0 < P)
    (hh : HighwayFrom s T P (m,-m))
    (hs : ∀ n ≥ S, B ≤ weight (run s n).pos ∧ weight (run s n).pos ≤ B+14)
    (hn : ¬ EventuallyStandard s) :
    ∀ c : Int, ∃ i < P, ∃ j < P, ∃ a b : Int,
      -6 ≤ a ∧ a ≤ K+1 ∧ -6 ≤ b ∧ b ≤ K+1 ∧
      ((run s (S+T+i)).pos.1)%m = (c+a)%m ∧
      ((run s (S+T+j)).pos.1)%m = (c+b)%m ∧
      weight (run s (S+T+i)).pos = B ∧ weight (run s (S+T+j)).pos = B+14 := by
  let U := S+T
  have hs' (n : Nat) (h : U ≤ n) := hs n (by dsimp [U] at h; omega)
  obtain ⟨A,hA⟩ := fresh_span_fourteen_rims sound hf B U hs' hn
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
  let rounds := (X+(K+1:Nat)-(run s U).pos.1).toNat
  have hK : X+(K+1:Nat) ≤ (run s (U+P*rounds)).pos.1 := by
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

private theorem block_cover_count {K : Nat} {m : Int} (hm : 0 < m) {P : Nat}
    (x : Nat → Int) (keep : Nat → Bool)
    (h : ∀ c : Int, ∃ i<P, ∃ a : Int, -6 ≤ a ∧ a ≤ K+1 ∧
      x i % m = (c+a)%m ∧ keep i = true) :
    m.toNat ≤ (K+8)*((List.range P).filter keep).length := by
  let phases := (List.range P).filter keep
  let offsets := List.range (K+8)
  let code := fun i d : Nat => ((x i-((d:Int)-6))%m).toNat
  let pool := phases.flatMap (fun i => offsets.map (code i))
  have hsub : List.range m.toNat ⊆ pool := by
    intro c hc
    have hc' := List.mem_range.mp hc
    obtain ⟨i,hi,a,ha,ha',he,hkeep⟩ := h (c:Int)
    let d := (a+6).toNat
    have hd : d < K+8 := by dsimp [d]; omega
    have hda : (d:Int)-6 = a := by dsimp [d]; omega
    have hcv : (c:Int)%m = c := Int.emod_eq_of_lt (by omega) (by omega)
    have hcode : code i d = c := by
      dsimp [code]
      rw [hda,Int.sub_emod,he,←Int.sub_emod,show (c:Int)+a-a=c by omega,hcv]
      rfl
    exact List.mem_flatMap.mpr ⟨i,List.mem_filter.mpr ⟨List.mem_range.mpr hi,hkeep⟩,
      List.mem_map.mpr ⟨d,List.mem_range.mpr hd,hcode⟩⟩
  have hlen (ls : List Nat) :
      (ls.flatMap (fun i => offsets.map (code i))).length = (K+8)*ls.length := by
    induction ls with
    | nil => rfl
    | cons a ls ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_map,offsets,List.length_range,
        List.length_cons,ih,Nat.mul_succ,Nat.add_comm]
  have h' := List.nodup_range.length_le_of_subset hsub
  simpa only [List.length_range,pool,hlen] using h'

theorem span_fourteen_periodic_rim_count {K : Nat} (sound : AlignedSound K) {s : State} {B m : Int} {S T P : Nat}
    (hf : FiniteSupport s.board) (hm : 0 < m) (hp : 0 < P)
    (hh : HighwayFrom s T P (m,-m))
    (hs : ∀ n ≥ S, B ≤ weight (run s n).pos ∧ weight (run s n).pos ≤ B+14)
    (hn : ¬ EventuallyStandard s) :
    m.toNat ≤ (K+8)*((List.range P).filter
        (fun i => decide (weight (run s (S+T+i)).pos=B))).length ∧
    m.toNat ≤ (K+8)*((List.range P).filter
        (fun i => decide (weight (run s (S+T+i)).pos=B+14))).length := by
  have h := span_fourteen_periodic_covers_residues sound hf hm hp hh hs hn
  constructor
  · apply block_cover_count (K:=K) hm (fun i => (run s (S+T+i)).pos.1)
    intro c
    obtain ⟨i,hi,j,hj,a,b,h₁,h₂,h₃,h₄,ha,hb,hwa,hwb⟩ := h c
    exact ⟨i,hi,a,h₁,h₂,ha,decide_eq_true hwa⟩
  · apply block_cover_count (K:=K) hm (fun i => (run s (S+T+i)).pos.1)
    intro c
    obtain ⟨i,hi,j,hj,a,b,h₁,h₂,h₃,h₄,ha,hb,hwa,hwb⟩ := h c
    exact ⟨j,hj,b,h₃,h₄,hb,decide_eq_true hwb⟩



/-- When both span-fourteen rims have vertical arrival parity, eventual
trimming reduces the orbit to width twelve. A nonstandard case therefore
has horizontal arrivals at both original rims. -/
theorem nonstandard_span_fourteen_aligned
    (close : ∀ {q : State}, FiniteSupport q.board → ∀ C : Int, ∀ V : Nat,
      (∀ n≥V, C ≤ weight (run q n).pos ∧ weight (run q n).pos ≤ C+12) →
      EventuallyStandard q)
    {s : State} (hf : FiniteSupport s.board) (B : Int) (S : Nat)
    (hs : ∀ n≥S, B ≤ weight (run s n).pos ∧ weight (run s n).pos ≤ B+14)
    (hn : ¬EventuallyStandard s) : (B+1)%2=axisParity s := by
  apply Classical.byContradiction
  intro h
  have ha : 0 ≤ axisParity s ∧ axisParity s ≤ 1 := by unfold axisParity; omega
  have hb : B%2=axisParity s := by omega
  have hc : (B+14)%2=axisParity s := by omega
  obtain ⟨U,_,hU⟩ := WidthTen.trim_strip hf B (B+14) S hs
  apply hn
  apply close hf (B+1) U
  intro n hn
  have hs := hU n hn
  simp only [WidthTen.axisPenalty,ite_eq_left hb,ite_eq_left hc] at hs
  omega

/-- Exact ink at the two rim witnesses, one tick after observation. -/
theorem nonstandard_span_fourteen_ink {K : Nat} (sound : AlignedSound K)
    (close : ∀ {q : State}, FiniteSupport q.board → ∀ C : Int, ∀ V : Nat,
      (∀ n≥V, C ≤ weight (run q n).pos ∧ weight (run q n).pos ≤ C+12) →
      EventuallyStandard q)
    {s : State} (hf : FiniteSupport s.board) (B : Int) (S : Nat)
    (hs : ∀ n≥S, B ≤ weight (run s n).pos ∧ weight (run s n).pos ≤ B+14)
    (hn : ¬EventuallyStandard s) :
    ∃ A : Int, ∀ X≥A, ∀ N : Nat, X+(K+1:Nat)≤(run s (S+N)).pos.1 →
      ∃ p q : Point, X-6≤p.1 ∧ p.1≤X+(K+1:Nat) ∧ X-6≤q.1 ∧ q.1≤X+(K+1:Nat) ∧
        weight p=B ∧ weight q=B+14 ∧
        (run s (S+N+1)).board p=true ∧ (run s (S+N+1)).board q=true := by
  obtain ⟨A,hA⟩ := fresh_span_fourteen_rims sound hf B S hs hn
  let t := run s S
  obtain ⟨C,hC,hwhite⟩ := fresh_east_cut (finiteSupport_run s hf S)
  have ha := (nonstandard_span_fourteen_aligned close hf B S hs hn).trans (axisParity_run s S).symm
  refine ⟨max A (C+6),fun X hX N hN => ?_⟩
  obtain ⟨i,j,his,hin,hjs,hjn,hix,hix',hjx,hjx',hiw,hjw⟩ := hA X (by omega) N hN
  let p := (run s i).pos
  let q := (run s j).pos
  have hp0 := hwhite p (by dsimp [p]; omega)
  have hq0 := hwhite q (by dsimp [q]; omega)
  have hposp : t.pos≠p := by
    intro e
    have he := congrArg Prod.fst e
    dsimp [p,t] at he
    omega
  have hposq : t.pos≠q := by
    intro e
    have he := congrArg Prod.fst e
    dsimp [q,t] at he
    omega
  have hr (n : Nat) : run t n=run s (S+n) := (run_add s S n).symm
  have hguard (n : Nat) (_ : n≤N+1) :
      B ≤ weight (run t n).pos ∧ weight (run t n).pos ≤ B+14 := by
    rw [hr]
    exact hs _ (by omega)
  have hi := (WidthTen.Certified.fresh_even_rim_ink (by decide : (14:Int)%2=0) ha hp0 hposp hguard
    (Or.inl hiw)).2 ⟨i-S,by omega,by rw [hr,show S+(i-S)=i by omega]⟩
  have hj := (WidthTen.Certified.fresh_even_rim_ink (by decide : (14:Int)%2=0) ha hq0 hposq hguard
    (Or.inr hjw)).2 ⟨j-S,by omega,by rw [hr,show S+(j-S)=j by omega]⟩
  rw [hr,←Nat.add_assoc] at hi hj
  exact ⟨p,q,hix,hix',hjx,hjx',hiw,hjw,hi,hj⟩

#print axioms nonstandard_span_fourteen_aligned
#print axioms nonstandard_span_fourteen_ink
#print axioms fresh_span_fourteen_rims
#print axioms span_fourteen_periodic_covers_residues
#print axioms span_fourteen_periodic_rim_count

end LangtonsAnt.WideWindow
