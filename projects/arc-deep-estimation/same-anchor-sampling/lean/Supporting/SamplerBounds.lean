import Supporting.NetworkBase
import Supporting.NetworkError
import Supporting.SamplerCost

namespace AnchorSampling
open MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory
noncomputable section

def levelConstant : ℝ := 2730 + 10944 / angConst^2

theorem levelConstant_pos : 0 < levelConstant := by unfold levelConstant; positivity

theorem terminal_bound_simplify (n d j : ℕ) (hn : 16 ≤ n) (hd : 0 < d)
    (hD : 2*d ≤ n) (hJ : d+j=n) :
    10880 / ((n:ℝ)*(d:ℝ)*angConst^2) + 4 * (2 / ((j : ℝ) * angConst))^2 +
      2 * (d:ℝ) * (1/2:ℝ)^(n-1) ≤ levelConstant/((n:ℝ)*(d:ℝ)) := by
  have hnp : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hdp : 0 < (d:ℝ) := by exact_mod_cast hd
  have hjp : 0 < (j:ℝ) := by exact_mod_cast (by omega : 0 < j)
  have hdn : (d:ℝ) ≤ n := by exact_mod_cast (by omega : d ≤ n)
  have hjh : (n:ℝ) ≤ 2*(j:ℝ) := by exact_mod_cast (by omega : n ≤ 2*j)
  have hc := angConst_pos
  have hbase : (n:ℝ)^3 ≤ (2:ℝ)^(n-1) := by exact_mod_cast cube_le_doubling_tail n hn
  have hexp : (1/2:ℝ)^(n-1) ≤ 1/(n:ℝ)^3 := by
    rw [div_pow,one_pow]
    exact one_div_le_one_div_of_le (by positivity) hbase
  have h_ang : 4*(2/((j:ℝ)*angConst))^2 ≤ 64/((n:ℝ)*(d:ℝ)*angConst^2) := by
    have hns : (n:ℝ)^2 ≤ (2*(j:ℝ))^2 := pow_le_pow_left₀ hnp.le hjh 2
    have hnd : (n:ℝ)*(d:ℝ) ≤ (2*(j:ℝ))^2 := by
      exact (mul_le_mul_of_nonneg_left hdn hnp.le).trans_eq (by ring) |>.trans hns
    rw [show 4*(2/((j:ℝ)*angConst))^2 = 64/((2*(j:ℝ))^2*angConst^2) by ring]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (mul_le_mul_of_nonneg_right hnd (sq_nonneg _))
  have h_dead : 2*(d:ℝ)*(1/2:ℝ)^(n-1) ≤ 2/((n:ℝ)*(d:ℝ)) := by
    apply (mul_le_mul_of_nonneg_left hexp (by positivity)).trans
    apply (le_div_iff₀ (show 0 < (n:ℝ)*(d:ℝ) by positivity)).2
    have hsq := pow_le_pow_left₀ hdp.le hdn 2
    field_simp
    exact hsq
  calc
    _ ≤ 10880/((n:ℝ)*(d:ℝ)*angConst^2)+64/((n:ℝ)*(d:ℝ)*angConst^2)+2/((n:ℝ)*(d:ℝ)) :=
      add_le_add (add_le_add_right h_ang _) h_dead
    _ ≤ _ := by
      unfold levelConstant
      apply (le_div_iff₀ (show 0 < (n:ℝ)*(d:ℝ) by positivity)).2
      rw [add_mul, add_mul]
      have E (a : ℝ) : a / ((n:ℝ)*(d:ℝ)*angConst^2) * ((n:ℝ)*(d:ℝ)) = a/angConst^2 := by
        field_simp
      rw [E,E,div_mul_cancel₀ _ (by positivity : (n:ℝ)*(d:ℝ) ≠ 0)]
      linarith only [show (10880:ℝ)/angConst^2+64/angConst^2=10944/angConst^2 by ring]

theorem level_base_bound {n : ℕ} (hn : 2 ≤ n) (y : Vec n) :
    let ν := stdInputLaw n
    let V (w : Paths n n × (Fin n → ℝ)) := variance (fun x => cachedProxy w y x 1) ν
    Integrable V (networkLaw n n) ∧ (∫ w, V w ∂networkLaw n n) ≤ levelConstant/(n:ℝ) := by
  have h (L : ℕ) (e : L = 1+(n-1)) :
      let V (w : Paths n L × (Fin n → ℝ)) := variance (fun x => cachedProxy w y x 1) (stdInputLaw n)
      Integrable V (networkLaw n L) ∧ (∫ w, V w ∂networkLaw n L) ≤ 2728/(n:ℝ) := by
    subst L
    exact actual_base_variance hn y (n-1)
  obtain ⟨hi,hb⟩ := h n (by omega)
  have hC : (2728:ℝ) ≤ levelConstant := by
    unfold levelConstant
    have h : 0 ≤ (10944:ℝ)/angConst^2 := by positivity
    linarith
  exact ⟨hi,hb.trans (div_le_div_of_nonneg_right hC (by positivity))⟩

theorem level_mid_bound {n : ℕ} (hn : 2 ≤ n) (y : Vec n) (hy : y ≠ 0)
    (hyN : ‖y‖^2 ≤ n) (d : ℕ) (hd : 0 < d) (hD : 2*d ≤ n) :
    let ν := stdInputLaw n
    let V (w : Paths n n × (Fin n → ℝ)) :=
      variance (fun x => cachedProxy w y x (2*d)-cachedProxy w y x d) ν
    Integrable V (networkLaw n n) ∧ (∫ w,V w ∂networkLaw n n) ≤ levelConstant/((n:ℝ)*(d:ℝ)) := by
  let j := n-2*d
  have h (L : ℕ) (e : L = d+d+j) :
      let V (w : Paths n L × (Fin n → ℝ)) :=
        variance (fun x => cachedProxy w y x (d+d)-cachedProxy w y x d) (stdInputLaw n)
      Integrable V (networkLaw n L) ∧ (∫ w, V w ∂networkLaw n L) ≤
        10880/((n:ℝ)*(d:ℝ)*angConst^2) := by
    subst L
    exact actual_middle_variance hn y hy hyN d d j hd
  obtain ⟨hi,hb⟩ := h n (by dsimp [j]; omega)
  have e : 2*d = d+d := by omega
  dsimp only
  rw [e]
  refine ⟨hi,hb.trans ?_⟩
  have hnd : 0 < (n:ℝ)*(d:ℝ) := by positivity
  apply (le_div_iff₀ hnd).2
  rw [show 10880/((n:ℝ)*(d:ℝ)*angConst^2) * ((n:ℝ)*(d:ℝ)) = 10880/angConst^2 by field_simp]
  unfold levelConstant
  linarith [div_nonneg (by norm_num : (0:ℝ) ≤ 64) (sq_nonneg angConst),
    show (10880:ℝ)/angConst^2+64/angConst^2=10944/angConst^2 by ring]

theorem level_terminal_bound {n : ℕ} (hn : 16 ≤ n) (y : Vec n) (hy : y ≠ 0)
    (hyN : ‖y‖^2 ≤ n) (d : ℕ) (hd : 0 < d) (hD : 2*d ≤ n) :
    let V (w : Paths n n × (Fin n → ℝ)) :=
      variance (fun x => pathOutput w.1 w.2 x-cachedProxy w y x d) (stdInputLaw n)
    Integrable V (networkLaw n n) ∧ (∫ w,V w ∂networkLaw n n) ≤ levelConstant/((n:ℝ)*(d:ℝ)) := by
  let j := n-d
  have hJ : d+j=n := by dsimp [j]; omega
  have hJp : 0 < j := by dsimp [j]; omega
  have h (L : ℕ) (e : L = d+j) :
      let V (w : Paths n L × (Fin n → ℝ)) :=
        variance (fun x => pathOutput w.1 w.2 x-cachedProxy w y x d) (stdInputLaw n)
      Integrable V (networkLaw n L) ∧ (∫ w, V w ∂networkLaw n L) ≤
        10880/((n:ℝ)*(d:ℝ)*angConst^2) + 4*(2/((j:ℝ)*angConst))^2 + 2*(d:ℝ)*(1/2:ℝ)^(n-1) := by
    subst L
    exact actual_terminal_variance (by omega) y hy hyN d j hd hJp
  obtain ⟨hi,hb⟩ := h n hJ.symm
  exact ⟨hi,hb.trans (terminal_bound_simplify n d j hn hd hD hJ)⟩

#print axioms terminal_bound_simplify
#print axioms level_terminal_bound
end
end AnchorSampling
