import NonlinearChoiWeyl

/-!
# Axiom Audit for `NonlinearChoiWeyl`
Verifies every one of the 30 exported theorems relies exclusively on
standard Lean 4 core axioms `[propext, Classical.choice, Quot.sound]`.
-/

#print axioms NonlinearChoiWeyl.binom_succ_succ
#print axioms NonlinearChoiWeyl.binom_zero_right
#print axioms NonlinearChoiWeyl.binom_eq_zero_of_lt
#print axioms NonlinearChoiWeyl.binom_self
#print axioms NonlinearChoiWeyl.binom_symm
#print axioms NonlinearChoiWeyl.succ_mul_binom_succ
#print axioms NonlinearChoiWeyl.half_central_binom_recurrence
#print axioms NonlinearChoiWeyl.half_central_binom_exponential_lb
#print axioms NonlinearChoiWeyl.binom_sym_n2
#print axioms NonlinearChoiWeyl.pieri_adjoint_n2
#print axioms NonlinearChoiWeyl.pieri_adjoint_n3
#print axioms NonlinearChoiWeyl.pieri_adjoint_n4
#print axioms NonlinearChoiWeyl.box_duality_n2_d4
#print axioms NonlinearChoiWeyl.adjoint_threshold_strict_mono
#print axioms NonlinearChoiWeyl.adjoint_breaks_quadratic_threshold
#print axioms NonlinearChoiWeyl.hw_gram_min_eig_iff
#print axioms NonlinearChoiWeyl.int_sq_nonneg
#print axioms NonlinearChoiWeyl.sum_sq_le_len_mul_sum_sq
#print axioms NonlinearChoiWeyl.curvature_norm_master_bound
#print axioms NonlinearChoiWeyl.curvature_isotropic_attainment
#print axioms NonlinearChoiWeyl.curvature_n2_d4_breaks_2n
#print axioms NonlinearChoiWeyl.a4_all_norm_four
#print axioms NonlinearChoiWeyl.a4_proj_2design_exact
#print axioms NonlinearChoiWeyl.a4_saturates_n2_d4
#print axioms NonlinearChoiWeyl.a4_character_design_sharp
#print axioms NonlinearChoiWeyl.s4_proj_3design_sharp
#print axioms NonlinearChoiWeyl.a5_proj_5design_sharp
#print axioms NonlinearChoiWeyl.hw_n2_exact_saturation
#print axioms NonlinearChoiWeyl.hw_n3_exact_saturation
#print axioms NonlinearChoiWeyl.indefinite_schur_n3_witness
