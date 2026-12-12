import NonetCapture
import Profile126
import Clock42Verified
import WakeTransport

namespace LangtonsAnt.FreshPieces
open DiagonalStrip EastExcursionReplay

private theorem phase_data {s : State} {P : Nat} {y : Int}
    (h : HighwayFrom s 0 P (3,y)) (hp : 0<P) (hf : FiniteSupport s.board)
    (hn : ¬EventuallyStandard s) (c : Int) :
    let q := fun z => (cutPhases s P z true).length
    10≤q c ∧ (11≤q c ∨ 22≤q c+q (c+2)) := by
  let q := fun z => (cutPhases s P z true).length
  obtain ⟨B,hB,hw⟩ := fresh_east_cut hf
  let M := max B (s.pos.1+(P:Int)+2)
  let X := M+(c-M)%3
  have hBX : B≤X := by dsimp [X,M];omega
  have hx : s.pos.1+(P:Int)+2≤X := by dsimp [X,M];omega
  have hres : X%3=c%3 := by dsimp [X];omega
  have hcut (Y : Int) (hY : X≤Y) :
      ∃ U : Nat, ∀ N≥U, (eastEntries Y s N).length=q Y := by
    obtain ⟨U,hU⟩ := cut_histogram (d:=true) (X:=Y) h hp (by
      intro i hi
      have hb := x_le_xstart_add_time s (i+1)
      change (run s (i+1)).pos.1≤Y
      omega)
    exact ⟨U,fun N hN => by rw [east_is_times]; exact hU N hN⟩
  have hrank : 0<linearForm 1 0 (3,y) := by simp [linearForm]
  obtain ⟨K,_,hK⟩ := Wake.forward_escape h hp hrank (X+27)
  obtain ⟨U₀,hU₀⟩ := hcut X (by omega)
  obtain ⟨U₂,hU₂⟩ := hcut (X+2) (by omega)
  obtain ⟨U₅,hU₅⟩ := hcut (X+5) (by omega)
  let N := K+U₀+U₂+U₅
  have hreach : X+27≤(run s N).pos.1 := by
    have hh := hK N (by dsimp [N];omega)
    simp only [linearForm,Int.one_mul,Int.zero_mul,Int.add_zero] at hh
    omega
  have Hfresh : ∀ p : Point, X≤p.1 → s.board p=false :=
    fun p hpx=>hw p (by omega)
  have he := Nonet.tenth_entry (s:=s) (X:=X) (N:=N) (by omega) Hfresh hreach hn
  have ht := Tenth.transfer (s:=s) (X:=X) (N:=N) (by omega) Hfresh (by omega)
  rw [hU₀ N (by dsimp [N];omega)] at he ht
  rw [hU₂ N (by dsimp [N];omega),hU₅ N (by dsimp [N];omega)] at ht
  have hq₀ : q X=q c := by simp only [q,cutPhases,hres]
  have hq₂ : q (X+2)=q (c+2) := by simp only [q,cutPhases,show (X+2)%3=(c+2)%3 by omega]
  have hq₅ : q (X+5)=q (c+2) := by simp only [q,cutPhases,show (X+5)%3=(c+2)%3 by omega]
  rw [hq₀] at he ht
  rw [hq₂,hq₅] at ht
  have hd := Tenth.disjoint_credit (q (c+2))
  change 10≤q c ∧ (11≤q c ∨ 22≤q c+q (c+2))
  exact ⟨he,by omega⟩

/-- Every east residue in a nonstandard, finite translating drift
(3,y) requires at least ten launches. At most one of the three
counts can be ten; its predecessor costs at least twelve. -/
theorem phase_ten {s : State} {P : Nat} {y : Int}
    (h : HighwayFrom s 0 P (3,y)) (hp : 0<P) (hf : FiniteSupport s.board)
    (hn : ¬EventuallyStandard s) (c : Int) :
    let a := (cutPhases s P c true).length
    let b := (cutPhases s P (c+1) true).length
    let d := (cutPhases s P (c+2) true).length
    10≤a ∧ 10≤b ∧ 10≤d ∧
      (a=10 → 12≤d ∧ 11≤b) ∧ (b=10 → 12≤a ∧ 11≤d) ∧ (d=10 → 12≤b ∧ 11≤a) := by
  obtain ⟨ha,ha'⟩ := phase_data h hp hf hn c
  obtain ⟨hb,hb'⟩ := phase_data h hp hf hn (c+1)
  obtain ⟨hc,hc'⟩ := phase_data h hp hf hn (c+2)
  have hb'' : 11≤(cutPhases s P (c+1) true).length ∨
      22≤(cutPhases s P (c+1) true).length+(cutPhases s P c true).length := by
    simpa only [cutPhases,show (c+1+2)%3=c%3 by omega] using hb'
  have hc'' : 11≤(cutPhases s P (c+2) true).length ∨
      22≤(cutPhases s P (c+2) true).length+(cutPhases s P (c+1) true).length := by
    simpa only [cutPhases,show (c+2+2)%3=(c+1)%3 by omega] using hc'
  dsimp only at ha ha' hb hc ⊢
  omega

def cyclic (abc : Nat × Nat × Nat) (a b c : Nat) : Prop :=
  abc=(a,b,c) ∨ abc=(b,c,a) ∨ abc=(c,a,b)

def profiles (P : Nat) : List (Nat × Nat × Nat) :=
  if P=126 then [(11,11,11),(10,11,12)]
  else if P=130 then [(11,11,12),(10,11,13),(10,12,12)]
  else [(11,11,13),(11,12,12),(10,11,14),(10,12,13),(10,13,12)]

private theorem rotate_cycle {x : Nat × Nat × Nat} {a b c : Nat} :
    cyclic x b c a → cyclic x a b c :=
  fun h => h.elim (fun hx=>.inr (.inl hx)) (fun h' => h'.elim (fun hx=>.inr (.inr hx)) Or.inl)

private theorem arithmetic {a b c P : Nat} (hp : P=126 ∨ P=130 ∨ P=134)
    (hcount : 4*(a+b+c)=P+6)
    (ha : 10≤a) (hb : 10≤b) (hc : 10≤c)
    (had : a=10 → 12≤c ∧ 11≤b) (hbd : b=10 → 12≤a ∧ 11≤c)
    (hcd : c=10 → 12≤b ∧ 11≤a) :
    ∃ x∈profiles P, cyclic x a b c := by
  have deficit (u v w : Nat) (hu : u=10) (hv : 11≤v) (hw : 12≤w)
      (hm : 4*(u+v+w)=P+6) : ∃ x∈profiles P, cyclic x u v w := by
    refine ⟨(u,v,w),?_,.inl rfl⟩
    rcases hp with rfl|rfl|rfl <;> simp [profiles] <;> omega
  have regular (u v w : Nat) (hu : u=11) (hv : 11≤v) (hw : 11≤w)
      (hm : 4*(u+v+w)=P+6) : ∃ x∈profiles P, cyclic x u v w := by
    by_cases horder : v≤w
    · refine ⟨(u,v,w),?_,.inl rfl⟩
      rcases hp with rfl|rfl|rfl <;> simp [profiles] <;> omega
    · refine ⟨(w,u,v),?_,.inr (.inr rfl)⟩
      have hw' : w=11 := by omega
      rcases hp with rfl|rfl|rfl <;> simp [profiles] <;> omega
  by_cases h₁ : a=10
  · exact deficit a b c h₁ (had h₁).2 (had h₁).1 hcount
  by_cases h₂ : b=10
  · obtain ⟨x,hx,hp⟩ := deficit b c a h₂ (hbd h₂).2 (hbd h₂).1 (by omega)
    exact ⟨x,hx,rotate_cycle hp⟩
  by_cases h₃ : c=10
  · obtain ⟨x,hx,hp⟩ := deficit c a b h₃ (hcd h₃).2 (hcd h₃).1 (by omega)
    exact ⟨x,hx,rotate_cycle (rotate_cycle hp)⟩
  by_cases h₄ : a=11
  · exact regular a b c h₄ (by omega) (by omega) hcount
  by_cases h₅ : b=11
  · obtain ⟨x,hx,hp⟩ := regular b c a h₅ (by omega) (by omega) (by omega)
    exact ⟨x,hx,rotate_cycle hp⟩
  · have h₆ : c=11 := by omega
    obtain ⟨x,hx,hp⟩ := regular c a b h₆ (by omega) (by omega) (by omega)
    exact ⟨x,hx,rotate_cycle (rotate_cycle hp)⟩

/-- Exact resulting traffic roster through period 134. Each listed
triple is allowed only as a necessary arithmetic condition. -/
theorem short_phase_profiles {s : State} {P : Nat} {y : Int}
    (h : HighwayFrom s 0 P (3,y)) (hp : 0<P) (hP : P≤134)
    (hf : FiniteSupport s.board) (c : Int) :
    (P=126 ∨ P=130 ∨ P=134) ∧
    ∃ x∈profiles P,
      cyclic x (cutPhases s P c true).length (cutPhases s P (c+1) true).length
        (cutPhases s P (c+2) true).length := by
  have hlo := h.forty_two_mul_linf hf
  have hx : 126≤P := by
    have hm := Nat.le_max_left (3:Int).natAbs y.natAbs
    have ht := Nat.mul_le_mul_left 42 hm
    omega
  have hclock := h.x_clock
  have hperiod : P=126 ∨ P=130 ∨ P=134 := by omega
  have hn : ¬EventuallyStandard s := by
    rintro ⟨U,w,hw,hU⟩
    have hd := hU.1.period_dvd_of_diagonal104 hw h
    omega
  have hmass := four_mul_phase_mass h c
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := phase_ten h hp hf hn c
  exact ⟨hperiod,arithmetic hperiod hmass h₁ h₂ h₃ h₄ h₅ h₆⟩

#print axioms phase_ten
#print axioms short_phase_profiles

end LangtonsAnt.FreshPieces
