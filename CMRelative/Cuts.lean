import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Connected.Clopen
import Mathlib.MeasureTheory.Measure.Real

/-!
# One-dimensional fiber lengths via a bounded number of cuts

The predicate below uses only ordered-field operations and real quantifiers.
It deliberately ignores endpoints carrying zero Lebesgue measure.
-/

noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace ChowlaMilnor.Fibers

def Step (S : Set ℝ) (t s a : ℝ) : Prop :=
  t < s ∧ (∀ x, x < t → x ∉ S) ∧
   (((∀ x, t < x → x < s → x ∈ S) ∧ a = s-t) ∨
    ((∀ x, t < x → x < s → x ∉ S) ∧ a = 0))

def Length : ℕ → Set ℝ → ℝ → Prop
  | 0, S, y => (∀ x, x ∉ S) ∧ y=0
  | n+1, S, y =>
      ((∃ t : ℝ, ∀ x ∈ S, x=t) ∧ y=0) ∨
      ∃ t s a : ℝ, Step S t s a ∧ Length n (S ∩ Ici s) (y-a)

variable {S : Set ℝ} {t s a y : ℝ} {n : ℕ}

lemma Step.measure (h : Step S t s a) (hf : volume (S ∩ Ici s) ≠ ∞) :
    volume S ≠ ∞ ∧ volume.real S = a + volume.real (S ∩ Ici s) := by
  obtain ⟨ht,hl,⟨hi,rfl⟩|⟨hi,rfl⟩⟩ := h
  · have he : S =ᵐ[volume] Ioo t s ∪ (S ∩ Ici s) := by
      filter_upwards [volume.ae_ne t] with x hx
      apply propext
      simp only [mem_union,mem_Ioo,mem_inter_iff,mem_Ici]
      refine ⟨fun hS => ?_,fun h => h.elim (fun h => hi x h.1 h.2) And.left⟩
      rcases lt_or_ge x s with h|h
      · exact Or.inl ⟨lt_of_le_of_ne (le_of_not_gt (fun e => hl x e hS)) (Ne.symm hx),h⟩
      exact Or.inr ⟨hS,h⟩
    have hd : Disjoint (Ioo t s) (S ∩ Ici s) :=
      Set.disjoint_left.mpr (fun _ h h' => h.2.not_ge h'.2)
    have hi' : volume (Ioo t s) ≠ ∞ := by rw [Real.volume_Ioo];finiteness
    rw [measure_congr he,measureReal_congr he,measureReal_union' hd measurableSet_Ioo hi' hf,
      Real.volume_real_Ioo_of_le ht.le]
    exact ⟨(measure_union_lt_top hi'.lt_top hf.lt_top).ne,rfl⟩
  · have he : S =ᵐ[volume] S ∩ Ici s := by
      filter_upwards [volume.ae_ne t] with x hx
      apply propext
      refine ⟨fun hS => ⟨hS,show s ≤ x from le_of_not_gt ?_⟩,And.left⟩
      intro he
      exact hi x (lt_of_le_of_ne (le_of_not_gt (fun e => hl x e hS)) (Ne.symm hx)) he hS
    rw [measure_congr he,measureReal_congr he,zero_add]
    exact ⟨hf,rfl⟩

lemma singleton_measure (h : ∀ x ∈ S, x=t) : volume S ≠ ∞ ∧ volume.real S = 0 := by
  have hz : volume S = 0 := measure_mono_null
    (show S ⊆ {t} from fun x hx => h x hx) (measure_singleton _)
  simp [Measure.real,hz]

lemma Length.sound (h : Length n S y) : volume S ≠ ∞ ∧ volume.real S = y := by
  induction n generalizing S y with
  | zero =>
    obtain ⟨he,rfl⟩ := h
    exact singleton_measure (t:=0) (fun x hx => False.elim (he x hx))
  | succ n ih =>
    rw [Length] at h
    rcases h with ⟨⟨t,ht⟩,rfl⟩|⟨t,s,a,hs,hr⟩
    · exact singleton_measure ht
    obtain ⟨hf,he⟩ := ih hr
    obtain ⟨hf',he'⟩ := hs.measure hf
    exact ⟨hf',by rw [he',he,add_sub_cancel]⟩

lemma constant_gap {J : Set ℝ} (hc : IsPreconnected J)
    (h : ∀ x ∈ J, x ∉ frontier S) : J ⊆ S ∨ J ⊆ Sᶜ := by
  have he : J ⊆ interior S ∪ (closure S)ᶜ := by
    intro x hx
    by_cases hi : x ∈ interior S
    · exact Or.inl hi
    exact Or.inr (fun e => h x hx ⟨e,hi⟩)
  have hd : Disjoint (interior S) (closure S)ᶜ :=
    disjoint_left.mpr fun _ hx hn => hn (subset_closure (interior_subset hx))
  rcases hc.subset_or_subset isOpen_interior isClosed_closure.isOpen_compl hd he with hl|hr
  · exact Or.inl (hl.trans interior_subset)
  exact Or.inr (hr.trans (compl_subset_compl.mpr subset_closure))

lemma left_empty (hf : volume S ≠ ∞) (h : ∀ x ∈ frontier S, t ≤ x) :
    ∀ x, x < t → x ∉ S := by
  rcases constant_gap (S:=S) (isPreconnected_Iio (a:=t))
    (fun x hx hx' => (h x hx').not_gt hx) with he|he
  · exact False.elim (hf (top_unique (Real.volume_Iio.symm.le.trans (measure_mono he))))
  exact fun _ hx => he hx

lemma right_empty (hf : volume S ≠ ∞) (h : ∀ x ∈ frontier S, x ≤ t) :
    ∀ x, t < x → x ∉ S := by
  rcases constant_gap (S:=S) (isPreconnected_Ioi (a:=t))
    (fun x hx hx' => (h x hx').not_gt hx) with he|he
  · exact False.elim (hf (top_unique (Real.volume_Ioi.symm.le.trans (measure_mono he))))
  exact fun _ hx => he hx

lemma empty_cover (hf : volume S ≠ ∞) (h : frontier S = ∅) : S = ∅ := by
  rcases frontier_eq_empty_iff.mp h with e|e
  · exact e
  exfalso
  apply hf
  rw [e]
  exact top_unique ((Real.volume_Ioi (a:=0)).symm.le.trans (measure_mono (subset_univ _)))

theorem complete (hf : volume S ≠ ∞) (F : Finset ℝ) (hs : frontier S ⊆ (F:Set ℝ))
    (hc : F.card ≤ n) : Length n S (volume.real S) := by
  classical
  induction n generalizing F S with
  | zero =>
    have he : F = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hc)
    have hx : frontier S = ∅ := Set.eq_empty_of_subset_empty (by simpa only [he,Finset.coe_empty] using hs)
    rw [empty_cover hf hx,Length]
    simp
  | succ n ih =>
    rw [Length]
    rcases F.eq_empty_or_nonempty with he|hne
    · have hx : frontier S = ∅ := Set.eq_empty_of_subset_empty (by simpa only [he,Finset.coe_empty] using hs)
      rw [empty_cover hf hx]
      exact Or.inl ⟨⟨0,by simp⟩,by simp⟩
    let t := F.min' hne
    have ht : t ∈ F := F.min'_mem hne
    have hl : ∀ x ∈ frontier S, t ≤ x := fun x hx => F.min'_le x (hs hx)
    have l := left_empty hf hl
    rcases (F.erase t).eq_empty_or_nonempty with he|he
    · have hr : ∀ x ∈ frontier S, x ≤ t := by
        intro x hx
        by_contra! e
        have h := Finset.mem_erase.mpr ⟨e.ne',show x ∈ F from hs hx⟩
        rw [he] at h
        exact Finset.notMem_empty _ h
      have ht' : ∀ x ∈ S, x=t := by
        intro x hx
        exact le_antisymm (le_of_not_gt fun e => right_empty hf hr x e hx)
          (le_of_not_gt fun e => l x e hx)
      exact Or.inl ⟨⟨t,ht'⟩,(singleton_measure ht').2⟩
    let s := (F.erase t).min' he
    have hse : s ∈ F.erase t := (F.erase t).min'_mem he
    have ht' : t < s := lt_of_le_of_ne (F.min'_le s (Finset.mem_of_mem_erase hse))
      (Ne.symm (Finset.mem_erase.mp hse).1)
    have hgap : ∀ x ∈ Ioo t s, x ∉ frontier S := by
      intro x hx h
      exact hx.2.not_ge ((F.erase t).min'_le x (Finset.mem_erase.mpr ⟨hx.1.ne',hs h⟩))
    have hs' : frontier (S ∩ Ici s) ⊆ (↑(F.erase t) : Set ℝ) := by
      intro x hx
      rcases frontier_inter_subset S (Ici s) hx with ⟨h,h'⟩|⟨_,h'⟩
      · rw [isClosed_Ici.closure_eq] at h'
        exact Finset.mem_erase.mpr ⟨(ht'.trans_le h').ne',hs h⟩
      rw [frontier_Ici,mem_singleton_iff] at h'
      exact h'.symm ▸ hse
    have hc' : (F.erase t).card ≤ n := by rw [Finset.card_erase_of_mem ht];omega
    have hf' : volume (S ∩ Ici s) ≠ ∞ :=
      (lt_of_le_of_lt (measure_mono inter_subset_left) hf.lt_top).ne
    have step : ∃ a, Step S t s a := by
      rcases constant_gap isPreconnected_Ioo hgap with h|h
      · exact ⟨s-t,ht',l,Or.inl ⟨fun x a b => h ⟨a,b⟩,rfl⟩⟩
      exact ⟨0,ht',l,Or.inr ⟨fun x a b => h ⟨a,b⟩,rfl⟩⟩
    obtain ⟨a,ha⟩ := step
    refine Or.inr ⟨t,s,a,ha,?_⟩
    rw [(ha.measure hf').2,add_sub_cancel_left]
    exact ih hf' (F.erase t) hs' hc'

end ChowlaMilnor.Fibers
