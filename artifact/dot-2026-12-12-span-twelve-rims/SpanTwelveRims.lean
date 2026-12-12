import ShortWindowCertified
import DiagonalColumnPeriodBound

namespace LangtonsAnt.WidthTen.Certified

open DiagonalStrip

/-- New width-twelve constraint: every sufficiently far fresh advance of
thirteen columns in a nonstandard orbit has observed both exact rim
levels, in its local window, after the stated confinement time. -/
theorem fresh_span_twelve_rims {s : State} (hf : FiniteSupport s.board) (B : Int) (S : Nat)
    (hs : ∀ n ≥ S, B ≤ weight (run s n).pos ∧ weight (run s n).pos ≤ B+12)
    (hn : ¬ EventuallyStandard s) :
    ∃ A : Int, ∀ X ≥ A, ∀ N : Nat, X+13 ≤ (run s (S+N)).pos.1 →
      ∃ i j, S ≤ i ∧ i ≤ S+N ∧ S ≤ j ∧ j ≤ S+N ∧
        X-1 ≤ (run s i).pos.1 ∧ (run s i).pos.1 ≤ X+13 ∧
        X-1 ≤ (run s j).pos.1 ∧ (run s j).pos.1 ≤ X+13 ∧
        weight (run s i).pos = B ∧ weight (run s j).pos = B+12 := by
  let t := run s S
  obtain ⟨A,hA,hwhite⟩ := fresh_east_cut (finiteSupport_run s hf S)
  have hn' : ¬ ∃ T, StandardHighwayFrom t T (2,-2) := by
    rintro ⟨T,h⟩
    apply hn
    exact EventuallyStandard.of_run ⟨T,(2,-2),by simp [DiagonalDrift],h⟩
  refine ⟨A,fun X hX N hN => ?_⟩
  have hr (n : Nat) : run t n = run s (S+n) := (run_add s S n).symm
  obtain ⟨i,j,hi,hj,hgap⟩ := nonstandard_thirteen_column_gap (s := t)
    (show t.pos.1 < X by dsimp [t]; omega) (fun p hp => hwhite p (by omega))
    (by rwa [hr]) hn'
  simp only [Seen,hr] at hi hj
  rw [hr,hr] at hgap
  have hlo := hs (S+i) (by omega)
  have hhi := hs (S+j) (by omega)
  exact ⟨S+i,S+j,by omega,by omega,by omega,by omega,hi.2.1,hi.2.2,hj.2.1,hj.2.2,by omega,by omega⟩

/-- If the orbit is also a positively translating diagonal tail, every
cyclic block of fifteen horizontal residues meets each rim. The two
rim witnesses need not occur simultaneously or at the same column. -/
theorem span_twelve_periodic_covers_residues {s : State} {B m : Int} {S T P : Nat}
    (hf : FiniteSupport s.board) (hm : 0 < m) (hp : 0 < P)
    (hh : HighwayFrom s T P (m,-m))
    (hs : ∀ n ≥ S, B ≤ weight (run s n).pos ∧ weight (run s n).pos ≤ B+12)
    (hn : ¬ EventuallyStandard s) :
    ∀ c : Int, ∃ i < P, ∃ j < P, ∃ a b : Int,
      -1 ≤ a ∧ a ≤ 13 ∧ -1 ≤ b ∧ b ≤ 13 ∧
      ((run s (S+T+i)).pos.1)%m = (c+a)%m ∧
      ((run s (S+T+j)).pos.1)%m = (c+b)%m ∧
      weight (run s (S+T+i)).pos = B ∧ weight (run s (S+T+j)).pos = B+12 := by
  let U := S+T
  have hs' (n : Nat) (h : U ≤ n) := hs n (by dsimp [U] at h; omega)
  obtain ⟨A,hA⟩ := fresh_span_twelve_rims hf B U hs' hn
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
  let K := (X+13-(run s U).pos.1).toNat
  have hK : X+13 ≤ (run s (U+P*K)).pos.1 := by
    rw [grow]
    have hm' := Int.mul_le_mul_of_nonneg_left (show 1 ≤ m by omega)
      (show 0 ≤ (K:Int) by omega)
    dsimp [K] at *
    rw [Int.mul_one] at hm'
    omega
  obtain ⟨u,v,hu,hu',hv,hv',hux,hux',hvx,hvx',huw,hvw⟩ := hA X hX (P*K) hK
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

private theorem block_cover_count {m : Int} (hm : 0 < m) {P : Nat}
    (x : Nat → Int) (keep : Nat → Bool)
    (h : ∀ c : Int, ∃ i<P, ∃ a : Int, -1 ≤ a ∧ a ≤ 13 ∧
      x i % m = (c+a)%m ∧ keep i = true) :
    m.toNat ≤ 15*((List.range P).filter keep).length := by
  let phases := (List.range P).filter keep
  let offsets := List.range 15
  let code := fun i d : Nat => ((x i-((d:Int)-1))%m).toNat
  let pool := phases.flatMap (fun i => offsets.map (code i))
  have hsub : List.range m.toNat ⊆ pool := by
    intro c hc
    have hc' := List.mem_range.mp hc
    obtain ⟨i,hi,a,ha,ha',he,hkeep⟩ := h (c:Int)
    let d := (a+1).toNat
    have hd : d < 15 := by dsimp [d]; omega
    have hda : (d:Int)-1 = a := by dsimp [d]; omega
    have hcv : (c:Int)%m = c := Int.emod_eq_of_lt (by omega) (by omega)
    have hcode : code i d = c := by
      dsimp [code]
      rw [hda,Int.sub_emod,he,←Int.sub_emod,show (c:Int)+a-a=c by omega,hcv]
      rfl
    exact List.mem_flatMap.mpr ⟨i,List.mem_filter.mpr ⟨List.mem_range.mpr hi,hkeep⟩,
      List.mem_map.mpr ⟨d,List.mem_range.mpr hd,hcode⟩⟩
  have hlen (ls : List Nat) :
      (ls.flatMap (fun i => offsets.map (code i))).length = 15*ls.length := by
    induction ls with
    | nil => rfl
    | cons a ls ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_map,offsets,List.length_range,
        List.length_cons,ih,Nat.mul_succ,Nat.add_comm]
  have h' := List.nodup_range.length_le_of_subset hsub
  simpa only [List.length_range,pool,hlen] using h'

theorem span_twelve_periodic_rim_count {s : State} {B m : Int} {S T P : Nat}
    (hf : FiniteSupport s.board) (hm : 0 < m) (hp : 0 < P)
    (hh : HighwayFrom s T P (m,-m))
    (hs : ∀ n ≥ S, B ≤ weight (run s n).pos ∧ weight (run s n).pos ≤ B+12)
    (hn : ¬ EventuallyStandard s) :
    m.toNat ≤ 15*((List.range P).filter
        (fun i => decide (weight (run s (S+T+i)).pos=B))).length ∧
    m.toNat ≤ 15*((List.range P).filter
        (fun i => decide (weight (run s (S+T+i)).pos=B+12))).length := by
  have h := span_twelve_periodic_covers_residues hf hm hp hh hs hn
  constructor
  · apply block_cover_count hm (fun i => (run s (S+T+i)).pos.1)
    intro c
    obtain ⟨i,hi,j,hj,a,b,h₁,h₂,h₃,h₄,ha,hb,hwa,hwb⟩ := h c
    exact ⟨i,hi,a,h₁,h₂,ha,decide_eq_true hwa⟩
  · apply block_cover_count hm (fun i => (run s (S+T+i)).pos.1)
    intro c
    obtain ⟨i,hi,j,hj,a,b,h₁,h₂,h₃,h₄,ha,hb,hwa,hwb⟩ := h c
    exact ⟨j,hj,b,h₃,h₄,hb,decide_eq_true hwb⟩

#print axioms fresh_span_twelve_rims
#print axioms span_twelve_periodic_covers_residues
#print axioms span_twelve_periodic_rim_count

end LangtonsAnt.WidthTen.Certified
